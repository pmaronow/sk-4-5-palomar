module
public import SX.Lower.Statements.Off
public import HeatCubicSlotSum
public import HeatCubicSlotCharge
public import HeatCubicRunActual
public import PlacementMask
public import HeatTwoPanelResidualPoint
public import Separation
public import ShortThermalMatrix

namespace SKSharp.Lower.Proofs
open SKSharp SKSharp.Low
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank
open MeasureTheory Set Filter SKSharp.Moving SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

private theorem isub (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F G : Times → ℝ) (hF : Regular F) (hG : Regular G) (σ : Times) :
    integrateSlots ν (fun σ => F σ - G σ) l σ =
      integrateSlots ν F l σ - integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    simp only [integrateSlots]
    simp_rw [ih]
    exact integral_sub ((hF.integrateSlots ν l).integrable σ u)
      ((hG.integrateSlots ν l).integrable σ u)

private theorem masked2 {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {ν : Measure Level} [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    {F : Z × Times → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ z, ‖F z‖ ≤ C)
    {lo hi : Z → Level} (hl : Measurable lo) (hr : Measurable hi) (o : Option Level)
    {e : ℝ} (he : 0 ≤ e) (hν : ∀ᵐ z ∂χ, ν.real (Icc (lo z) (hi z)) ≤ e)
    {L : List Level} (hd : L.Nodup) (ho : ∀ v ∈ o, v ∈ L) (q₁ q₂ : Level) {A : ℝ} (hA : 0 ≤ A)
    {J₁ J₂ : Level → ℝ} (hJ₁ : Integrable J₁ ν) (hJ₂ : Integrable J₂ ν)
    (h0₁ : ∀ r, 0 ≤ J₁ r) (h0₂ : ∀ r, 0 ≤ J₂ r) (σ : Times)
    (h : ∀ τ : Times, ∃ g : Z → ℝ, Integrable g χ ∧
      (∫ z, g z ∂χ) ≤ A + (if q₁ ∈ L ∧ q₁ ∉ o then J₁ (τ q₁) else 0) +
        (if q₂ ∈ L ∧ q₂ ∉ o then J₂ (τ q₂) else 0) ∧
      ∀ᵐ z ∂χ, 0 ≤ g z ∧ ∀ r, maskHit o (lo z) (hi z) (maskTimes o τ r) →
        |F (z, maskTimes o τ r)| ≤ g z) :
    (∫ z, |integrateSlots ν (gateSlot o (lo z) (hi z) (fun τ => F (z,τ))) L σ| ∂χ) ≤
      maskCost o e * (A + (∫ r, J₁ r ∂ν) + ∫ r, J₂ r ∂ν) := by
  have hE := maskCost_nonneg o he
  have hI₁ : 0 ≤ ∫ r, J₁ r ∂ν := integral_nonneg (fun r => h0₁ r)
  have hI₂ : 0 ≤ ∫ r, J₂ r ∂ν := integral_nonneg (fun r => h0₂ r)
  by_cases a₁ : q₁ ∈ L ∧ q₁ ∉ o
  · by_cases a₂ : q₂ ∈ L ∧ q₂ ∉ o
    · by_cases hq : q₁ = q₂
      · subst hq
        have := integrateSlots_masked_price (χ := χ) hm hF hC hB hl hr o he hν hd ho q₁ hA
          (fun r => J₁ r + J₂ r) (hJ₁.add hJ₂) (fun r => add_nonneg (h0₁ r) (h0₂ r)) σ
          (fun τ => by
            obtain ⟨g, hg, hi, hb⟩ := h τ
            refine ⟨g, hg, ?_, hb⟩
            simp only [ite_eq_left a₁] at hi ⊢
            linarith)
        rw [integral_add hJ₁ hJ₂] at this
        linarith
      ·
        let G (z : Z × Times) := gateSlot o (lo z.1) (hi z.1) (fun τ => F (z.1,τ)) z.2
        have hG : Measurable G := hF.indicator (maskHit_measurable o hl hr)
        have hg (z : Z × Times) : ‖G z‖ ≤ C := gateSlot_bound o hC (fun τ => hB (z.1,τ)) _
        have hS : o.toList.Nodup := by cases o <;> simp
        have hL : o.toList ⊆ L := by intro v hv; exact ho v (by simpa using hv)
        have hnd : (q₁ :: q₂ :: o.toList).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simpa using a₂.2, hS⟩⟩
          simp only [List.mem_cons, Option.mem_toList, not_or]
          exact ⟨hq, by simpa using a₁.2⟩
        have hsub : q₁ :: q₂ :: o.toList ⊆ L :=
          List.cons_subset.mpr ⟨a₁.1, List.cons_subset.mpr ⟨a₂.1, hL⟩⟩
        refine integrateSlots_inner_price hm hG hC hg hd hnd hsub σ (fun τ => ?_)
        have H2 (r₁ r₂ : Level) : Majorant χ (fun z =>
            |integrateSlots ν (fun π => G (z,π)) o.toList
              (Function.update (Function.update τ q₁ r₁) q₂ r₂)|)
            (maskCost o e * (A + J₁ r₁ + J₂ r₂)) := by
          obtain ⟨g, hg', hi', hb'⟩ := h (Function.update (Function.update τ q₁ r₁) q₂ r₂)
          rw [ite_eq_left a₁, ite_eq_left a₂, Function.update_self, Function.update_of_ne hq,
            Function.update_self] at hi'
          exact gateSlot_majorant (F := F) o he hν hg' hi' _ hb'
        have H1 (r₁ : Level) : Majorant χ (fun z =>
            |integrateSlots ν (fun π => G (z,π)) (q₂ :: o.toList) (Function.update τ q₁ r₁)|)
            (maskCost o e * (A + J₁ r₁ + ∫ r, J₂ r ∂ν)) := by
          refine (inner_single_price hG hC hg _ q₂ (Function.update τ q₁ r₁)
            (fun r₂ => maskCost o e * (A + J₁ r₁ + J₂ r₂))
            (((integrable_const _).add hJ₂).const_mul _) (H2 r₁)).enlarge ?_
          rw [integral_const_mul, integral_add (integrable_const _) hJ₂, integral_const,
            smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ hE
          have := mul_le_of_le_one_left (add_nonneg hA (h0₁ r₁)) hm
          linarith
        refine (inner_single_price hG hC hg _ q₁ τ
          (fun r₁ => maskCost o e * (A + J₁ r₁ + ∫ r, J₂ r ∂ν))
          ((((integrable_const _).add hJ₁).add (integrable_const _)).const_mul _) H1).enlarge ?_
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hE
        have e1 : ∫ a, (A + J₁ a + ∫ r, J₂ r ∂ν) ∂ν =
            (∫ a, (A + ∫ r, J₂ r ∂ν) ∂ν) + ∫ a, J₁ a ∂ν := by
          rw [← integral_add (integrable_const _) hJ₁]
          congr 1; funext a; ring
        rw [e1, integral_const, smul_eq_mul]
        have := mul_le_of_le_one_left hA hm
        have := mul_le_of_le_one_left hI₂ hm
        linarith
    · have := integrateSlots_masked_price (χ := χ) hm hF hC hB hl hr o he hν hd ho q₁ hA
        J₁ hJ₁ h0₁ σ (fun τ => by
          obtain ⟨g, hg, hi, hb⟩ := h τ
          refine ⟨g, hg, ?_, hb⟩
          rw [ite_eq_right a₂] at hi
          linarith)
      have := mul_le_mul_of_nonneg_left hI₂ hE
      nlinarith
  · have := integrateSlots_masked_price (χ := χ) hm hF hC hB hl hr o he hν hd ho q₂ hA
      J₂ hJ₂ h0₂ σ (fun τ => by
        obtain ⟨g, hg, hi, hb⟩ := h τ
        refine ⟨g, hg, ?_, hb⟩
        rw [ite_eq_right a₁] at hi
        linarith)
    have := mul_le_mul_of_nonneg_left hI₁ hE
    nlinarith

section geometry
variable {P : Parameters} (X : Sample P)

private theorem offset_row (s : History.Word) (e : Bool) :
    X.offset (row s) e = if e then 2*shift X.r s.length else shift X.r s.length := by
  cases s <;> simp [row, Sample.offset]

private theorem r_pos : 0 < X.r := radius_pos (by have := X.hn; omega)
private theorem r_le : X.r ≤ 1 := radius_le (by have := X.hn; omega)

private theorem shift_mono {r : ℝ} (hr : 0 ≤ r) {j k : ℕ} (h : j ≤ k) : shift r j ≤ shift r k := by
  unfold shift
  have : (2:ℝ)^(32*(j+1)^2) ≤ 2^(32*(k+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have h0 : 0 ≤ 1024*r := by positivity
  exact mul_le_mul_of_nonneg_left this h0

private theorem shift_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ shift r j := by
  unfold shift; positivity

variable {X}
variable {g : ℕ} (hG : X.Geo g) {s : History.Word} (hs : s.length < X.d) {x : ℝ}
  (hx : x ∈ X.region)
include hG hs hx

private theorem supp_near {z : ℝ} (hz : z ∈ Icc x (x + 2*shift X.r s.length)) :
    z ∈ Ioo P.J.a P.J.c ∧ Path.level z ∈ freeSupport X.D :=
  let h := hG.supp x hx z ⟨hz.1, hz.2.trans (by
    have := shift_mono (r_pos X).le hs.le
    linarith)⟩
  ⟨h.1, h.2.1⟩

private theorem end_val (e : Bool) :
    (X.offEnd s e x : ℝ) = x + (if e then 2*shift X.r s.length else shift X.r s.length) := by
  have h0 := shift_nonneg (r_pos X).le s.length
  have hz := supp_near hG hs hx (z := x + (if e then 2*shift X.r s.length else shift X.r s.length))
    ⟨by split_ifs <;> linarith, by split_ifs <;> linarith⟩
  have ha := P.J.start
  have hc := P.J.interior
  have hq := P.J.top.2
  change (translatedMark (X.offset (row s) e) x : ℝ) = _
  rw [offset_row, translatedMark_val]
  exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩

private theorem end_lo : (X.offEnd s false x : ℝ) = x + shift X.r s.length := by
  simpa using end_val hG hs hx false

private theorem end_hi : (X.offEnd s true x : ℝ) = x + 2*shift X.r s.length := by
  simpa using end_val hG hs hx true

private theorem end_le : X.offEnd s false x ≤ X.offEnd s true x := by
  have h1 := end_lo hG hs hx
  have h2 := end_hi hG hs hx
  have h0 := shift_nonneg (r_pos X).le s.length
  change (X.offEnd s false x : ℝ) ≤ X.offEnd s true x
  linarith

private theorem x_pos : 0 < x := by
  have h := supp_near hG hs hx (z := x) ⟨le_rfl, by
    have := shift_nonneg (r_pos X).le s.length; linarith⟩
  linarith [P.J.start, h.1.1]

private theorem old_lt (hC : X.Charts) (a : Fin (row s).length) :
    (X.offOld s x a : ℝ) < x + shift X.r s.length := by
  have hd : depth (row s) ≤ X.d := by simp [depth, row]; omega
  have hgap := (hC.gap (row s) hd).2 a
  rw [offset_row] at hgap
  simp only [Bool.false_eq_true, ↓reduceIte] at hgap
  have hr := r_pos X
  have h0 := x_pos hG hs hx
  have hsh := shift_nonneg hr.le s.length
  change ((Set.projIcc (0:ℝ) 1 zero_le_one (x + X.offsets (row s) a)) : ℝ) < _
  rw [Set.coe_projIcc]
  apply max_lt (by linarith)
  exact (min_le_right _ _).trans_lt (by linarith)

private theorem strip_measure (hat : ∀ q : Level, freeMeasure X.D {q} = 0) :
    (freeMeasure X.D).real (Icc (X.offEnd s false x) (X.offEnd s true x)) ≤
      2^g * shift X.r s.length := by
  have h1 : (freeMeasure X.D).real (Icc (X.offEnd s false x) (X.offEnd s true x)) ≤
      cdf X.D (X.offEnd s true x) - cdf X.D (X.offEnd s false x) := by
    have : IsFiniteMeasure (freeMeasure X.D) := ⟨freeMeasure_univ_lt_top X.D⟩
    have hsub : Icc (X.offEnd s false x) (X.offEnd s true x) ⊆
        {X.offEnd s false x} ∪ (Ioi (X.offEnd s false x) \ Ioi (X.offEnd s true x)) := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, not_lt.mpr hz.2⟩
    have e1 := measureReal_mono hsub (μ := freeMeasure X.D)
    have e2 := measureReal_union_le (μ := freeMeasure X.D) {X.offEnd s false x}
      (Ioi (X.offEnd s false x) \ Ioi (X.offEnd s true x))
    have e3 : (freeMeasure X.D).real {X.offEnd s false x} = 0 := by
      simp [Measure.real, hat]
    have e4 := measureReal_sdiff (μ := freeMeasure X.D)
      (Ioi_subset_Ioi (end_le hG hs hx)) measurableSet_Ioi
    rw [Thermal.freeMeasure_tailMass, Thermal.freeMeasure_tailMass] at e4
    linarith
  have hlo := end_lo hG hs hx
  have hhi := end_hi hG hs hx
  have hsh := shift_nonneg (r_pos X).le s.length
  have ha := supp_near hG hs hx (z := x + shift X.r s.length) ⟨by linarith, by linarith⟩
  have hb := supp_near hG hs hx (z := x + 2*shift X.r s.length) ⟨by linarith, by linarith⟩
  have hd := hG.density (X.offEnd s false x) (X.offEnd s true x) (by rw [hlo]; exact ha.1.1.le)
    (by rw [hlo, hhi]; linarith) (by rw [hhi]; exact hb.1.2.le)
  rw [hlo, hhi] at hd h1
  refine h1.trans (hd.trans (le_of_eq ?_))
  ring

private theorem vmap_change
    (hcl : ∀ p ∈ freeSupport X.D, (varianceMap X.D p : ℝ) = clock X.D X.D.profile p) :
    |(varianceMap X.D (X.offEnd s true x) : ℝ) - varianceMap X.D (X.offEnd s false x)| ≤
      shift X.r s.length + 200 * LowerFork.width X.r s.length := by
  have hsh := shift_nonneg (r_pos X).le s.length
  have hlo : X.offEnd s false x = Path.level (x + shift X.r s.length) := by
    change translatedMark (X.offset (row s) false) x = _
    rw [offset_row]; rfl
  have hhi : X.offEnd s true x = Path.level (x + 2*shift X.r s.length) := by
    change translatedMark (X.offset (row s) true) x = _
    rw [offset_row]; rfl
  have ha := supp_near hG hs hx (z := x + shift X.r s.length) ⟨by linarith, by linarith⟩
  have hb := supp_near hG hs hx (z := x + 2*shift X.r s.length) ⟨by linarith, by linarith⟩
  have vlo := end_lo hG hs hx
  have vhi := end_hi hG hs hx
  rw [hcl (X.offEnd s true x) (by rw [hhi]; exact hb.2),
    hcl (X.offEnd s false x) (by rw [hlo]; exact ha.2), vlo, vhi]
  have hx' := hx
  simp only [Sample.region, retainedRegion, mem_iUnion] at hx'
  obtain ⟨i, hi, hxi⟩ := hx'
  have hf : 2*shift X.r X.d ≤ P.η := X.fit
  have hfit : 2*shift X.r s.length ≤ P.η :=
    le_trans (by have := shift_mono (r_pos X).le hs.le; linarith) hf
  have hsep := retained_separation hG.tiling X.ht.1 (r_pos X) (r_le X) hG.buf hi
    ⟨hxi.1.le, hxi.2⟩ s.length hfit
  have hm := hsep.2.2
  have hbl := blendRange X.D X.ht.1
  have hc (z : ℝ) (hz : z ∈ Icc x (x + 2*shift X.r s.length)) :
      |clock X.D X.D.profile z - z| ≤ 100 * LowerFork.width X.r s.length := by
    rw [clock, add_sub_cancel_left, abs_mul, abs_of_nonneg hbl.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hbl.2.le).trans (hm z hz)
  have h1 := abs_le.mp (hc (x + shift X.r s.length) ⟨by linarith, by linarith⟩)
  have h2 := abs_le.mp (hc (x + 2*shift X.r s.length) ⟨by linarith, le_rfl⟩)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end geometry

private theorem weight_left (ν : Measure Level) [IsFiniteMeasure ν] (c : ℝ) {lo hi : Level}
    (h : lo ≤ hi) :
    |(CompactWeights.ofFree c ν).left hi - (CompactWeights.ofFree c ν).left lo| ≤
      ν.real (Icc lo hi) := by
  change |(c + ν.real (Iio hi)) - (c + ν.real (Iio lo))| ≤ _
  have m1 : ν.real (Iio lo) ≤ ν.real (Iio hi) := measureReal_mono (Iio_subset_Iio h)
  have m2 : ν.real (Iio hi) ≤ ν.real (Iio lo ∪ Icc lo hi) := measureReal_mono (by
    intro z hz
    by_cases hzl : z < lo
    · exact Or.inl hzl
    · exact Or.inr ⟨not_lt.mp hzl, (le_of_lt hz)⟩)
  have m3 := measureReal_union_le (μ := ν) (Iio lo) (Icc lo hi)
  rw [abs_le]; constructor <;> linarith

private theorem weight_right (ν : Measure Level) [IsFiniteMeasure ν] (c : ℝ) {lo hi : Level}
    (h : lo ≤ hi) :
    |(CompactWeights.ofFree c ν).right hi - (CompactWeights.ofFree c ν).right lo| ≤
      ν.real (Icc lo hi) := by
  change |(c + ν.real (Iic hi)) - (c + ν.real (Iic lo))| ≤ _
  have m1 : ν.real (Iic lo) ≤ ν.real (Iic hi) := measureReal_mono (Iic_subset_Iic.mpr h)
  have m2 : ν.real (Iic hi) ≤ ν.real (Iic lo ∪ Icc lo hi) := measureReal_mono (by
    intro z hz
    by_cases hzl : z ≤ lo
    · exact Or.inl hzl
    · exact Or.inr ⟨(lt_of_not_ge hzl).le, hz⟩)
  have m3 := measureReal_union_le (μ := ν) (Iic lo) (Icc lo hi)
  rw [abs_le]; constructor <;> linarith

section panel
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} (B : OffPanel X s i j)

private theorem list_routes {R : OffRoute s} (hR : R ∈ B.list) :
    R ∈ routes B.q B.names B.base := (List.mem_filter.mp hR).1

private theorem free_out {R : OffRoute s} (hR : R ∈ B.list) {u : Level} (hu : u ∈ R.freeSlots) :
    u ∉ insert B.q B.base.forkNodes ∧ u ≠ 1 :=
  ⟨freeSlots_disjoint B.comb.fresh (list_routes B hR) hu,
    fun e => B.comb.route_top (list_routes B hR) (e ▸ hu)⟩

private theorem base_forks {t : Level} (ht : t ∈ B.base.forkNodes) :
    t = B.p ∨ ∃ a, t = B.oldTime a := by
  have h := (comb_forks (x := (Sum.inl (offL s) : OffName s)) (y := Sum.inl (offR s))
    (p := B.p) (b := jointPast B.oldTime) t).mp ht
  rcases h with h | h
  · right
    simp only [jointPast, List.map_ofFn, List.mem_ofFn] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.symm⟩
  · exact Or.inl h

private theorem pivot_fork : B.p ∈ B.base.forkNodes := history_pivot

private theorem q_out : B.q ∉ B.base.forkNodes := B.comb.root

private theorem q_ne_p : B.q ≠ B.p := fun e => q_out B (e ▸ pivot_fork B)

private theorem rp_q (γ τ : Times) : rootPanelAt B.q B.base γ τ B.q = 0 :=
  (panelAt_at_free _ _ _ (q_out B) B.comb.root_top).trans (Function.update_self ..)

private theorem rp_fork (γ τ : Times) {t : Level} (ht : t ∈ B.base.forkNodes) :
    rootPanelAt B.q B.base γ τ t = γ t := panelAt_of_mem _ _ _ ht

private theorem rp_free (γ τ : Times) {u : Level} (hu : u ∉ insert B.q B.base.forkNodes)
    (h1 : u ≠ 1) : rootPanelAt B.q B.base γ τ u = τ u := by
  obtain ⟨hna, hnt⟩ : u ≠ B.q ∧ u ∉ B.base.forkNodes := by
    simpa only [Finset.mem_insert, not_or] using hu
  exact (panelAt_at_free _ _ _ hnt h1).trans (Function.update_of_ne hna ..)

private theorem gamma_q (x : ℝ) : B.γ x B.q = 0 := by
  rw [B.root x]; exact rp_q B _ _

private theorem aligned_rp (x : ℝ) (τ : Times) :
    B.aligned x (rootPanelAt B.q B.base (B.γ x) τ) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rw [rp_q, gamma_q]
  · exact rp_fork B _ _ hu

private theorem atEnd_q (e : Bool) (x : ℝ) (σ : Times) : B.atEnd e x σ B.q = σ B.q :=
  Function.update_of_ne (q_ne_p B) _ _

variable {g : ℕ} (hG : X.Geo g) (hC : X.Charts) (hs : s.length < X.d) {x : ℝ}
  (hx : x ∈ X.region)
include hG hC hs hx

private theorem below_lo (τ : Times) {t : Level} (ht : t ∈ insert B.q B.base.forkNodes)
    (hp : t ≠ B.p) : rootPanelAt B.q B.base (B.γ x) τ t < X.offEnd s false x := by
  have hlo := end_lo hG hs hx
  have h0 := x_pos hG hs hx
  have hsh := shift_nonneg (r_pos X).le s.length
  change (rootPanelAt B.q B.base (B.γ x) τ t : ℝ) < X.offEnd s false x
  rw [hlo]
  rcases Finset.mem_insert.mp ht with rfl | ht
  · rw [rp_q]; change (0:ℝ) < _; linarith
  · rw [rp_fork B _ _ ht]
    rcases base_forks B ht with h | ⟨a, rfl⟩
    · exact absurd h hp
    · rw [B.past x hx a]
      exact old_lt hG hs hx hC a

private theorem order_same {R : OffRoute s} (hR : R ∈ B.list) (τ : Times)
    (hno : ∀ v ∈ R.freeSlots, τ v ∉ Icc (X.offEnd s false x) (X.offEnd s true x)) :
    B.ordered R false x (rootPanelAt B.q B.base (B.γ x) τ) ↔
      B.ordered R true x (rootPanelAt B.q B.base (B.γ x) τ) := by
  set σ := rootPanelAt B.q B.base (B.γ x) τ with hσ
  have hle := end_le hG hs hx
  have key : ∀ {t : Level}, t ∈ insert B.q B.base.forkNodes → t ≠ B.p →
      σ t < X.offEnd s false x := fun ht hp => below_lo B hG hC hs hx τ ht hp
  have e1 (e : Bool) (t : Level) (ht : t ≠ B.p) : B.atEnd e x σ t = σ t :=
    Function.update_of_ne ht _ _
  have e2 (e : Bool) : B.atEnd e x σ B.p = X.offEnd s e x := Function.update_self ..
  have ho : SameOrder (B.atEnd false x σ) (B.atEnd true x σ) (insert B.q B.base.forkNodes) := by
    intro t₁ h₁ t₂ h₂
    by_cases p₁ : t₁ = B.p <;> by_cases p₂ : t₂ = B.p
    · subst p₁; subst p₂; simp
    · subst p₁
      rw [e2, e2, e1 _ _ p₂, e1 _ _ p₂]
      have := key h₂ p₂
      exact iff_of_false (fun h => absurd (h.trans this) (lt_irrefl _))
        (fun h => absurd (h.trans (this.trans_le hle)) (lt_irrefl _))
    · subst p₂
      rw [e2, e2, e1 _ _ p₁, e1 _ _ p₁]
      have := key h₁ p₁
      exact iff_of_true this (this.trans_le hle)
    · rw [e1 _ _ p₁, e1 _ _ p₁, e1 _ _ p₂, e1 _ _ p₂]
  have hout : ∀ u ∈ R.freeSlots,
      Outside (insert B.q B.base.forkNodes) (B.atEnd false x σ) (B.atEnd true x σ) u := by
    intro u hu
    have hf := free_out B hR hu
    have hup : u ≠ B.p := fun e => hf.1 (Finset.mem_insert_of_mem (e ▸ pivot_fork B))
    have hσu : σ u = τ u := rp_free B _ _ hf.1 hf.2
    refine ⟨by rw [e1 _ _ hup, e1 _ _ hup], fun t ht => ?_⟩
    by_cases hp : t = B.p
    · subst hp
      right
      rw [e2, e2, e1 _ _ hup, e1 _ _ hup, hσu]
      have hn := hno u hu
      simp only [mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h
      · exact Or.inl ⟨h, h.trans_le hle⟩
      · exact Or.inr ⟨hle.trans_lt h, h⟩
    · left; rw [e1 _ _ hp, e1 _ _ hp]
  have hm := order_mask (list_routes B hR) ho hout
  rw [atEnd_q, atEnd_q, hσ, rp_q] at hm
  exact hm

end panel

private lemma scal_le_aux (β B : ℝ) (m N : ℕ) (hB : β ^ 2 ≤ B)
    (hm : Real.exp B ≤ (2:ℝ) ^ m) :
    scalarMovingSlopeCap β N N ≤ B / 2 * (N:ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * N + 2)) := by
  have hE0 : 0 ≤ Real.exp (β ^ 2) := (Real.exp_pos _).le
  have hE : Real.exp (β ^ 2) ≤ (2:ℝ) ^ m := (Real.exp_le_exp.mpr hB).trans hm
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.exp (β ^ 2) ^ N ≤ ((2:ℝ) ^ m) ^ N := pow_le_pow_left₀ hE0 hE N
  have h2 : (N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)
      ≤ (N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hN0) hE hE0 (by positivity)
  have h3 : ((N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)) ^ 2
      ≤ ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (N:ℝ) ^ 2 * ((N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)) ^ 2
      ≤ (N:ℝ) ^ 2 * ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : β ^ 2 / 2 * ((N:ℝ) ^ 2 * ((N:ℝ) * Real.exp (β ^ 2) ^ N * Real.exp (β ^ 2)) ^ 2)
      ≤ B / 2 * ((N:ℝ) ^ 2 * ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2) :=
    mul_le_mul (by linarith) h4 (by positivity) (by nlinarith [sq_nonneg β])
  have h6 : (N:ℝ) ^ 2 * ((N:ℝ) * ((2:ℝ) ^ m) ^ N * (2:ℝ) ^ m) ^ 2
      = (N:ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * N + 2)) := by
    rw [pow_mul (2:ℝ) m (2 * N + 2)]
    ring
  unfold scalarMovingSlopeCap scalarTreeSlopeCap
  calc _ ≤ _ := h5
    _ = B / 2 * (N:ℝ) ^ 4 * (2:ℝ) ^ (m * (2 * N + 2)) := by rw [h6]; ring

private noncomputable def coeffCap (g m : ℕ) (β2 : ℝ) (len : ℕ) : ℝ :=
  let K : ℝ := ((3*len+15 : ℕ) : ℝ)
  let W : ℝ := (1 + K)^4
  let Sb : ℝ := β2/2 * ((3*len+14 : ℕ) : ℝ)^4 * 2^(m*(2*(3*len+14)+2))
  512*(4*(K*(2^g*(1024*2^(32*(len+1)^2))))*W) + W*(93*(Sb*(1224*2^(32*(len+1)^2))))

private lemma small_pow_aux {d A : ℕ} {x : ℝ} (h : Sides.Small d A x) (k : ℕ) :
    Sides.Small d (k * A) (x ^ k) := by
  induction k with
  | zero => simpa using Sides.Small.unit d
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma small_two_pow {d A y : ℕ} (h : y ≤ A * (d + 1) ^ 2) :
    Sides.Small d A ((2:ℝ) ^ y) :=
  ⟨by positivity, pow_le_pow_right₀ (by norm_num) h⟩

private lemma small_mono {d A B : ℕ} {x : ℝ} (h : Sides.Small d A x) (hAB : A ≤ B) :
    Sides.Small d B x :=
  ⟨h.1, h.2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hAB))⟩

private lemma coeffCap_small (g m : ℕ) {β2 : ℝ} (hβ : 0 ≤ β2) :
    ∃ A : ℕ, ∀ len : ℕ, Sides.Small len A (coeffCap g m β2 len) := by
  refine ⟨1 + ((⌈(512:ℝ)⌉₊ + ((⌈(4:ℝ)⌉₊ + (15 + (g + (⌈(1024:ℝ)⌉₊ + 32)))) + 4*16)) +
    (4*16 + (⌈(93:ℝ)⌉₊ + (((⌈β2/2⌉₊ + 4*14) + 30*m) + (⌈(1224:ℝ)⌉₊ + 32))))), fun len => ?_⟩
  have hK : Sides.Small len 15 ((3*len+15 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hK1 : Sides.Small len 16 (1 + ((3*len+15 : ℕ) : ℝ)) := by
    have := Sides.Small.of_nat (d := len) (A := 16) (n := 1 + (3*len+15)) (by omega)
    simpa using this
  have hW := small_pow_aux hK1 4
  have hg : Sides.Small len g ((2:ℝ)^g) := small_two_pow
    (Nat.le_mul_of_pos_right g (pow_pos (Nat.succ_pos len) 2))
  have h32 : Sides.Small len 32 ((2:ℝ)^(32*(len+1)^2)) := small_two_pow le_rfl
  have hN : Sides.Small len 14 ((3*len+14 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hN4 := small_pow_aux hN 4
  have hE : Sides.Small len (30*m) ((2:ℝ)^(m*(2*(3*len+14)+2))) := by
    apply small_two_pow
    have h : 2*(3*len+14)+2 ≤ 30*(len+1)^2 := by nlinarith [Nat.zero_le len]
    calc m*(2*(3*len+14)+2) ≤ m*(30*(len+1)^2) := Nat.mul_le_mul_left m h
      _ = 30*m*(len+1)^2 := by ring
  have hB := Sides.Small.fixed (x := β2/2) len (by linarith)
  have hS := (hB.mul hN4).mul hE
  have c1 := Sides.Small.fixed (x := (512:ℝ)) len (by norm_num)
  have c2 := Sides.Small.fixed (x := (4:ℝ)) len (by norm_num)
  have c3 := Sides.Small.fixed (x := (1024:ℝ)) len (by norm_num)
  have c4 := Sides.Small.fixed (x := (93:ℝ)) len (by norm_num)
  have c5 := Sides.Small.fixed (x := (1224:ℝ)) len (by norm_num)
  exact (c1.mul ((c2.mul (hK.mul (hg.mul (c3.mul h32)))).mul hW)).add
    (hW.mul (c4.mul (hS.mul (c5.mul h32))))

private theorem norm_facts (hN : NormalizeStatement) {P : Parameters} (X : Sample P) :
    (∀ q, freeMeasure X.D {q} = 0) ∧
    (∀ p ∈ freeSupport X.D, (varianceMap X.D p : ℝ) = clock X.D X.D.profile p) ∧
    0 ≤ X.Q.scalarRate ∧ X.Q.scalarRate ≤ P.β ^ 2 := by
  have hn2 : 2 ≤ X.n := X.hn
  have hm1 : 0 < X.n - 1 := by omega
  have hNe : X.D.N = X.n - 1 + 1 := by have := X.hN; omega
  have H := hN.1 X.D (X.n - 1) hm1 hNe X.ht X.hc X.mass
  have hsc : X.Q.scalarRate = SKUpper.scalarSpeed X.D := H.2.2.2.2.2.2.2.1
  have hsb : SKUpper.scalarSpeed X.D ∈ Icc (X.D.β ^ 2 / 2) (X.D.β ^ 2) :=
    SKSharp.speedBounds X.D (by have := X.hN; omega)
  refine ⟨H.2.2.1, fun p hp => (H.2.2.2.2.2.2.2.2 p hp).1, ?_, ?_⟩
  · rw [hsc]; exact le_trans (by positivity) hsb.1
  · rw [hsc, ← X.hβ]; exact hsb.2

private theorem names_len {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) (hij : i ≠ j) : B.names.length = 4 := by
  have h1 := congrArg List.length B.comb.tags_eq
  have h2 := tags_len (X := Name (JointName (row s).length)) (pair := marks) (fun _ => rfl)
    ({i, j} : Labels)
  rw [List.length_map, h2, Finset.card_pair hij] at h1
  omega

private theorem base_size {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) : B.base.size = 3 * (s.length + 1) + 3 := by
  have hJ : (jointPast B.oldTime).length = s.length + 1 := by
    rw [jointPast, List.length_ofFn]
    simp [row]
  show (combTree _ _ _ (jointPast B.oldTime)).size = _
  rw [comb_size, hJ]

private theorem factor_change (hN : NormalizeStatement) {P : Parameters} {X : Sample P}
    {s : History.Word} {i j : ℕ} (B : OffPanel X s i j) (hij : i ≠ j) {R : OffRoute s}
    (hR : R ∈ B.list) {g m : ℕ} (hm : Real.exp (P.β^2) ≤ 2^m) (hG : X.Geo g)
    (hs : s.length < X.d) {x : ℝ} (hx : x ∈ X.region)
    (σ : Times) (h0 : B.ordered R false x σ) (h1 : B.ordered R true x σ) :
    |B.factor R true x σ - B.factor R false x σ| ≤ X.r * coeffCap g m (P.β^2) s.length := by
  obtain ⟨hat, hcl, hr0, hr1⟩ := norm_facts hN X
  have hRR := list_routes B hR
  have hsD0 : 0 < X.D.s := X.D.floorRange.1
  have : IsFiniteMeasure (freeMeasure X.D) := ⟨freeMeasure_univ_lt_top X.D⟩
  have hmass : (freeMeasure X.D).real univ = 1 - X.D.s := freeMeasure_real_univ_reserve X.D
  have hbw : (CompactWeights.ofFree X.D.s (freeMeasure X.D)).Bounded 1 (1 - X.D.s) := by
    have hb := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
    have hc : ‖X.D.s‖ + (freeMeasure X.D).real univ = 1 := by
      rw [Real.norm_of_nonneg hsD0.le, hmass]; ring
    rw [hc, hmass] at hb
    exact hb
  have hrp := r_pos X
  have hsh := shift_nonneg hrp.le s.length
  set ε := (2:ℝ)^g * shift X.r s.length with hεdef
  have hε : 0 ≤ ε := by positivity
  have hstrip := strip_measure hG hs hx hat
  have hle := end_le hG hs hx
  set σf := B.atEnd false x σ with hσf
  have hσfp : σf B.p = X.offEnd s false x := Function.update_self ..
  have hLeft : ∀ q, |(CompactWeights.ofFree X.D.s (freeMeasure X.D)).left
      (Function.update σf B.p (X.offEnd s true x) q) -
      (CompactWeights.ofFree X.D.s (freeMeasure X.D)).left (σf q)| ≤ ε := by
    intro q
    by_cases hq : q = B.p
    · subst hq
      rw [Function.update_self, hσfp]
      exact (weight_left _ _ hle).trans hstrip
    · rw [Function.update_of_ne hq, sub_self, abs_zero]; exact hε
  have hRight : ∀ q, |(CompactWeights.ofFree X.D.s (freeMeasure X.D)).right
      (Function.update σf B.p (X.offEnd s true x) q) -
      (CompactWeights.ofFree X.D.s (freeMeasure X.D)).right (σf q)| ≤ ε := by
    intro q
    by_cases hq : q = B.p
    · subst hq
      rw [Function.update_self, hσfp]
      exact (weight_right _ _ hle).trans hstrip
    · rw [Function.update_of_ne hq, sub_self, abs_zero]; exact hε
  have hTnd : (B.base.windowForks univ).Nodup := by
    show ((combTree _ _ _ (jointPast B.oldTime)).windowForks univ).Nodup
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact B.comb.unique
  have hRnd := route_unique_clocks B.comb.fresh hRR hTnd
  have hmem : B.p ∈ R.tree.forkNodes := (route_has_slot hRR B.p).mpr (Or.inr (pivot_fork B))
  have hP : R.tree.windowForks {B.p} = B.p ::ₘ 0 := unique_slot hRnd hmem
  have hNames := B.comb.route_labels hRR
  have hupd : Function.update σf B.p (X.offEnd s true x) = B.atEnd true x σ := by
    simp only [hσf, OffPanel.atEnd, Function.update_idem]
  have hOrd' : (R.tree.retimeClocks (Function.update σf B.p (X.offEnd s true x))).orderedForks := by
    rw [hupd]; exact h1.2
  have hbound := panel_coeff_change X.Q X.D.profile.val
    (CompactWeights.ofFree X.D.s (freeMeasure X.D)) hbw hε (offL s) (offR s)
    (by simp [offL, offR]) {i,j} hRR B.p hP hNames σf (X.offEnd s true x) h0.2 hOrd' hLeft hRight
  dsimp only at hbound
  rw [hupd] at hbound
  have hcb : cumulantBound ({i,j} : Labels) = 512 := by
    simp only [cumulantBound, Finset.card_pair hij]; norm_num
  have hc3 : cumulantMoveCap ({i,j} : Labels).card = 93 := by
    rw [Finset.card_pair hij]; norm_num [cumulantMoveCap]
  rw [hcb, hc3, names_len B hij, base_size B, hσfp] at hbound
  have hcl' : X.Q.levelClock = varianceMap X.D := CompactRow.ofTrial_levelClock _ _ _ _
  rw [hcl'] at hbound
  have hδ := vmap_change hG hs hx hcl

  set n := s.length with hn
  have hK : 1 + (((3 * (n + 1) + 3 + 2 * 4 : ℕ)) : ℝ) = ((3*n+15 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hK, mul_one] at hbound
  have hRs : R.tree.size ≤ 3*n+14 := by
    have := (route_size hRR).1; rw [base_size B, names_len B hij] at this; omega
  have hscal : scalarMovingSlopeCap (Real.sqrt X.Q.scalarRate) R.tree.size R.tree.size ≤
      P.β^2/2 * ((3*n+14 : ℕ) : ℝ)^4 * 2^(m*(2*(3*n+14)+2)) := by
    refine (scalarMovingSlopeCap_mono _ hRs hRs).trans ?_
    refine scal_le_aux _ _ m _ ?_ hm
    rw [Real.sq_sqrt hr0]; exact hr1
  have hsc0 := scalarMovingSlopeCap_nonneg (Real.sqrt X.Q.scalarRate) R.tree.size R.tree.size
  have hw : LowerFork.width X.r n ≤ X.r * 2^(32*(n+1)^2) := by
    unfold LowerFork.width
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hrp.le
  have hδ' : |(varianceMap X.D (X.offEnd s true x) : ℝ) - varianceMap X.D (X.offEnd s false x)|
      ≤ X.r * (1224 * 2^(32*(n+1)^2)) := by
    refine hδ.trans ?_
    unfold shift at *
    nlinarith
  have hW0 : (0:ℝ) ≤ (1 + ((3*n+15 : ℕ) : ℝ))^4 := by positivity
  refine le_of_eq_of_le ?_ (hbound.trans ?_)
  · rfl
  unfold coeffCap
  dsimp only
  have e1 : (512:ℝ) * ((4:ℕ) * (((3*n+15 : ℕ) : ℝ) * ε) * (1 + ((3*n+15 : ℕ) : ℝ))^4) =
      X.r * (512*(4*(((3*n+15 : ℕ) : ℝ)*(2^g*(1024*2^(32*(n+1)^2))))*
        (1 + ((3*n+15 : ℕ) : ℝ))^4)) := by
    rw [hεdef]; unfold shift; push_cast; ring
  have e2 : (1 + ((3*n+15 : ℕ) : ℝ))^4 * (93 * (scalarMovingSlopeCap (Real.sqrt X.Q.scalarRate)
      R.tree.size R.tree.size * |(varianceMap X.D (X.offEnd s true x) : ℝ) -
        varianceMap X.D (X.offEnd s false x)|)) ≤
      X.r * ((1 + ((3*n+15 : ℕ) : ℝ))^4 * (93 * ((P.β^2/2 * ((3*n+14 : ℕ) : ℝ)^4 *
        2^(m*(2*(3*n+14)+2))) * (1224 * 2^(32*(n+1)^2))))) := by
    have := mul_le_mul hscal hδ' (abs_nonneg _) (hsc0.trans hscal)
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 93)
    have := mul_le_mul_of_nonneg_left this hW0
    refine this.trans (le_of_eq ?_)
    ring
  rw [mul_add, e1]
  linarith

private theorem pow_bound_aux (n : ℕ) (hn : 1 ≤ n) : (24 * n) ^ 4 ≤ 2 ^ (23 * n ^ 2) := by
  have h1 : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  have h2 : n ^ 4 ≤ 2 ^ (4 * n) := by
    calc n ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (4 * n) := by rw [← pow_mul, mul_comm]
  calc (24 * n) ^ 4 = 24 ^ 4 * n ^ 4 := by ring
    _ ≤ 2 ^ 19 * 2 ^ (4 * n) := Nat.mul_le_mul (by norm_num) h2
    _ = 2 ^ (19 + 4 * n) := by rw [pow_add]
    _ ≤ 2 ^ (23 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem panel_cap {O : Type} (D : SKUpper.Trial) {m : ℕ} (Q : CompactRow m)
    (a₀ b₀ : O) (A : Labels) (hA : A.card = 2) {a : ClockLevel} {T : CompactTree (Name O)}
    {L₀ : List (Name O × ClockLevel)} {R : Route (Name O)} (hR : R ∈ routes a L₀ T)
    (n : ℕ) (hn : 1 ≤ n) (hL : L₀.length = 4) (hT : T.size ≤ 3 * n + 3) (γ : Times) :
    |panelCoefficient D Q a₀ b₀ A R γ| ≤ (2:ℝ) ^ (32 * n ^ 2) := by
  have hcap := panelCoefficient_cap D Q a₀ b₀ A hR γ
  dsimp only at hcap
  rw [hL] at hcap
  have hs := D.floorRange
  have hmass : (SKUpper.freeMeasure D).real univ = 1 - D.s :=
    SKUpper.freeMeasure_real_univ_reserve D
  have hs0 : ‖D.s‖ ≤ 1 / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hm0 : 0 ≤ (SKUpper.freeMeasure D).real univ := by
    rw [hmass]; linarith [hs.2]
  have hm1 : (SKUpper.freeMeasure D).real univ ≤ 1 := by
    rw [hmass]; linarith [hs.1]
  have hsm : ‖D.s‖ + (SKUpper.freeMeasure D).real univ ≤ 3 / 2 := by linarith
  have hu : ((T.size + 2 * 4 : ℕ) : ℝ) ≤ 3 * (n : ℝ) + 11 := by
    exact_mod_cast (show T.size + 2 * 4 ≤ 3 * n + 11 by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod : (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) * (‖D.s‖ + (SKUpper.freeMeasure D).real univ)
      ≤ (3 * (n : ℝ) + 12) * (3 / 2) :=
    mul_le_mul (by linarith) hsm (by positivity) (by positivity)
  have hbase0 : (0 : ℝ) ≤ 1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
      (‖D.s‖ + (SKUpper.freeMeasure D).real univ) := by positivity
  have hbase : 1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
      (‖D.s‖ + (SKUpper.freeMeasure D).real univ) ≤ 24 * (n : ℝ) := by
    nlinarith
  have hW : (1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
      (‖D.s‖ + (SKUpper.freeMeasure D).real univ)) ^ 4 ≤ (24 * (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hbase0 hbase 4
  have hpow : (24 * (n : ℝ)) ^ 4 ≤ (2:ℝ) ^ (23 * n ^ 2) := by
    exact_mod_cast pow_bound_aux n hn
  have hcum : cumulantBound A = 2 ^ 9 := by
    unfold cumulantBound; rw [hA]; norm_num
  calc |panelCoefficient D Q a₀ b₀ A R γ|
      ≤ (1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
          (‖D.s‖ + (SKUpper.freeMeasure D).real univ)) ^ 4 * cumulantBound A := hcap
    _ ≤ (2:ℝ) ^ (23 * n ^ 2) * 2 ^ 9 := by
        rw [hcum]
        exact mul_le_mul (hW.trans hpow) le_rfl (by positivity) (by positivity)
    _ = (2:ℝ) ^ (23 * n ^ 2 + 9) := by rw [pow_add]
    _ ≤ (2:ℝ) ^ (32 * n ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith

private theorem factor_cap {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) (hij : i ≠ j) {R : OffRoute s} (hR : R ∈ B.list) (e : Bool)
    (x : ℝ) (σ : Times) : |B.factor R e x σ| ≤ (2:ℝ) ^ (32 * (s.length+1) ^ 2) :=
  panel_cap X.D X.Q (offL s) (offR s) ({i, j} : Labels) (Finset.card_pair hij)
    (list_routes B hR) (s.length + 1) (by omega) (names_len B hij) (le_of_eq (base_size B)) _

private theorem D_cases {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) (R : OffRoute s) (x : ℝ) (σ : Times) :
    (B.ordered R false x σ ∧ B.ordered R true x σ ∧
      B.term R true x σ - B.term R false x σ - B.move R x σ =
        (B.factor R true x σ - B.factor R false x σ) * B.value R false x σ) ∨
    (B.ordered R true x σ ∧
      |B.term R true x σ - B.term R false x σ - B.move R x σ| ≤
        |B.factor R true x σ| * |B.value R true x σ|) ∨
    (B.ordered R false x σ ∧
      |B.term R true x σ - B.term R false x σ - B.move R x σ| ≤
        |B.factor R false x σ| * |B.value R false x σ|) ∨
    (¬ B.ordered R false x σ ∧ ¬ B.ordered R true x σ ∧
      B.term R true x σ - B.term R false x σ - B.move R x σ = 0) := by
  unfold OffPanel.term OffPanel.move
  by_cases h0 : B.ordered R false x σ <;> by_cases h1 : B.ordered R true x σ
  · left; simp only [h0, h1, and_self, ↓reduceIte, true_and]; ring
  · right; right; left
    simp only [h0, h1, and_false, ↓reduceIte, true_and]
    rw [zero_sub, sub_zero, abs_neg, abs_mul]
  · right; left
    simp only [h0, h1, and_true, ↓reduceIte, true_and]
    rw [sub_zero, sub_zero, abs_mul]
  · right; right; right
    simp [h0, h1]

private theorem slot_split {χ : Measure ℝ} [IsFiniteMeasure χ] {ν : Measure Level}
    [IsFiniteMeasure ν] (L : List Level) (σ0 : Times) (D G0 : ℝ × Times → ℝ)
    (G : Level → ℝ × Times → ℝ)
    (hD : Measurable D) (hG0 : Measurable G0) (hG : ∀ v, Measurable (G v))
    {C : ℝ} (hC : 0 ≤ C) (hDb : ∀ z, ‖D z‖ ≤ C) (hG0b : ∀ z, ‖G0 z‖ ≤ C)
    (hGb : ∀ v z, ‖G v z‖ ≤ C)
    (hdom : ∀ z, |D z| ≤ G0 z + ∑ v ∈ L.toFinset, G v z) :
    ∫ x, |integrateSlots ν (fun τ => D (x,τ)) L σ0| ∂χ ≤
      ∫ x, |integrateSlots ν (fun τ => G0 (x,τ)) L σ0| ∂χ +
        ∑ v ∈ L.toFinset, ∫ x, |integrateSlots ν (fun τ => G v (x,τ)) L σ0| ∂χ := by
  have reg (F : ℝ × Times → ℝ) (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ C) (x : ℝ) :
      Regular (fun τ => F (x,τ)) :=
    ⟨hF.comp (measurable_const.prodMk measurable_id), C, hC, fun τ => hb (x,τ)⟩
  have integ (F : ℝ × Times → ℝ) (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ C) :
      Integrable (fun x => |integrateSlots ν (fun τ => F (x,τ)) L σ0|) χ := by
    have hm := (measurable_integrateSlots_family ν L F hF).comp
      ((measurable_id (α := ℝ)).prodMk (measurable_const (a := σ0)))
    refine (Integrable.of_bound hm.aestronglyMeasurable (ν.real univ ^ L.length * C)
      (.of_forall fun x => integrateSlots_norm_le ν L _ hC (fun τ => hb (x,τ)) σ0)).abs
  have hpt (x : ℝ) : |integrateSlots ν (fun τ => D (x,τ)) L σ0| ≤
      |integrateSlots ν (fun τ => G0 (x,τ)) L σ0| +
        ∑ v ∈ L.toFinset, |integrateSlots ν (fun τ => G v (x,τ)) L σ0| := by
    refine (integrateSlots_abs_le (reg D hD hDb x) L σ0).trans ?_
    have hS : Regular (fun τ => ∑ v ∈ L.toFinset, G v (x,τ)) :=
      regular_finsetSum _ _ (fun v _ => reg (G v) (hG v) (hGb v) x)
    refine (integrateSlots_mono ν L _ _ (fun τ => abs_nonneg _)
      ((reg G0 hG0 hG0b x).add hS) (fun τ => hdom (x,τ)) σ0).trans ?_
    rw [integrateSlots_add ν L _ _ (reg G0 hG0 hG0b x) hS,
      integrateSlots_finsetSum ν L _ _ (fun v _ => reg (G v) (hG v) (hGb v) x)]
    exact add_le_add (le_abs_self _) (Finset.sum_le_sum fun v _ => le_abs_self _)
  have hsum := integrable_finsetSum L.toFinset fun v _ => integ (G v) (hG v) (hGb v)
  refine (integral_mono (integ D hD hDb) ((integ G0 hG0 hG0b).add hsum)
    hpt).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integ G0 hG0 hG0b) hsum,
    integral_finsetSum _ fun v _ => integ (G v) (hG v) (hGb v)]

private def hitSet {P : Parameters} (X : Sample P) (s : History.Word) (L : List Level) :
    Set (ℝ × Times) :=
  {z | ∃ v ∈ L, z.2 v ∈ Icc (X.offEnd s false z.1) (X.offEnd s true z.1)}

private theorem lo_meas {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool) :
    Measurable (fun x => X.offEnd s e x) := translatedMark_measurable _

private theorem hitSet_meas {P : Parameters} (X : Sample P) (s : History.Word) (L : List Level) :
    MeasurableSet (hitSet X s L) := by
  have e : hitSet X s L = ⋃ v ∈ L.toFinset,
      {z : ℝ × Times | maskHit (some v) (X.offEnd s false z.1) (X.offEnd s true z.1) z.2} := by
    ext z
    simp only [hitSet, mem_ofPred_eq, mem_iUnion, List.mem_toFinset, exists_prop, maskHit,
      Option.mem_def, Option.some.injEq, forall_eq']
  rw [e]
  exact Finset.measurableSet_biUnion _ fun v _ =>
    maskHit_measurable (some v) (lo_meas X s false) (lo_meas X s true)

private theorem mul_ite' (c J : ℝ) (p : Prop) [Decidable p] :
    c * (if p then J else 0) = if p then c * J else 0 := by
  split_ifs <;> ring

private theorem common_piece (hN : NormalizeStatement) {P : Parameters} {X : Sample P}
    {g m a b : ℕ} (hm : Real.exp (P.β^2) ≤ 2^m) (hG : X.Geo g) (hC : X.Charts)
    (hEnv : OffEnvelopes X a) (hCuts : OffCuts X b) {s : History.Word} (hs : s.length < X.d)
    {i j : ℕ} (hij : i ≠ j) (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list)
    {D : ℝ × Times → ℝ} (hD : Measurable D) {CD : ℝ} (hCD : 0 ≤ CD) (hDb : ∀ z, ‖D z‖ ≤ CD)
    (hDx : ∀ z : ℝ × Times, z.1 ∈ X.region →
      D z = B.term R true z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) -
        B.term R false z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) -
        B.move R z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2))
    (σ0 : Times) :
    ∫ x, |integrateSlots (freeMeasure X.D)
        (fun τ => (hitSet X s R.freeSlots)ᶜ.indicator (fun z => |D z|) (x,τ)) R.freeSlots σ0| ∂X.χ
      ≤ (X.r * coeffCap g m (P.β^2) s.length) * Sides.price s.length a *
        (4 * (Sides.price s.length b * X.r^2)) := by
  have : IsFiniteMeasure X.χ := hG.finite
  have : IsFiniteMeasure (freeMeasure X.D) := ⟨freeMeasure_univ_lt_top X.D⟩
  have hνm : (freeMeasure X.D).real univ ≤ 1 := by
    rw [freeMeasure_real_univ_reserve]; linarith [X.D.floorRange.1]
  have hRR := list_routes B hR
  have hnd : R.freeSlots.Nodup := freeSlots_unique B.comb.fresh hRR
  have hregm : MeasurableSet X.region := retainedRegion_measurable _ _ _ _ _ _
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregm
  set Kc := X.r * coeffCap g m (P.β^2) s.length
  have hKc : 0 ≤ Kc := by
    have := (r_pos X).le
    obtain ⟨A0, hA0⟩ := coeffCap_small g m (sq_nonneg P.β)
    exact mul_nonneg this (hA0 s.length).1
  have hpa := (Sides.price_pos s.length a).le
  have hpb := (Sides.price_pos s.length b).le
  set c := Kc * Sides.price s.length a with hc
  have hc0 : 0 ≤ c := mul_nonneg hKc hpa
  obtain ⟨Ji, hJi, hJi0, hJiI, hi⟩ := hCuts s hs i j hij B R hR false i (by simp) none (by simp)
  obtain ⟨Jj, hJj, hJj0, hJjI, hj⟩ := hCuts s hs i j hij B R hR false j (by simp) none (by simp)
  set F : ℝ × Times → ℝ := (hitSet X s R.freeSlots)ᶜ.indicator (fun z => |D z|) with hF
  have hFm : Measurable F := hD.abs.indicator (hitSet_meas X s _).compl
  have hFb : ∀ z, ‖F z‖ ≤ CD := by
    intro z
    simp only [hF, Set.indicator, Real.norm_eq_abs]
    split_ifs
    · rw [abs_abs]; exact (Real.norm_eq_abs _ ▸ hDb z)
    · simpa using hCD
  have hgate : ∀ x, gateSlot none (X.offEnd s false x) (X.offEnd s true x)
      (fun τ => F (x,τ)) = fun τ => F (x,τ) := by
    intro x; funext τ; simp [gateSlot, maskHit]
  have key := masked2 (χ := X.χ) hνm hFm hCD hFb (lo_meas X s false) (lo_meas X s true) none
    zero_le_one (.of_forall fun x => measureReal_mono (subset_univ _) |>.trans hνm) hnd
    (by simp) (offSplit R.tree i) (offSplit R.tree j)
    (A := c * (2 * (Sides.price s.length b * X.r^2))) (by positivity)
    (hJi.const_mul c) (hJj.const_mul c) (fun r => mul_nonneg hc0 (hJi0 r))
    (fun r => mul_nonneg hc0 (hJj0 r)) σ0 (fun τ => by
      obtain ⟨gi, hgi, hgiI, hgib⟩ := hi τ
      obtain ⟨gj, hgj, hgjI, hgjb⟩ := hj τ
      refine ⟨fun x => c * (gi x + gj x), (hgi.add hgj).const_mul c, ?_, ?_⟩
      · rw [integral_const_mul, integral_add hgi hgj]
        have := mul_le_mul_of_nonneg_left (add_le_add hgiI hgjI) hc0
        refine this.trans (le_of_eq ?_)
        split_ifs <;> ring
      · filter_upwards [hgib, hgjb, hae] with x hbi hbj hx
        refine ⟨mul_nonneg hc0 (add_nonneg hbi.1 hbj.1), fun r _ => ?_⟩
        change |F (x, τ)| ≤ _
        simp only [hF, Set.indicator]
        split_ifs with hhit
        · rw [abs_abs]
          have hno : ∀ v ∈ R.freeSlots, τ v ∉ Icc (X.offEnd s false x) (X.offEnd s true x) :=
            fun v hv hv' => hhit ⟨v, hv, hv'⟩
          have hsame := order_same B hG hC hs hx hR τ hno
          rw [hDx (x,τ) hx]
          set σ := rootPanelAt B.q B.base (B.γ x) τ
          by_cases h0 : B.ordered R false x σ
          · have h1 := hsame.mp h0
            have hd : B.term R true x σ - B.term R false x σ - B.move R x σ =
                (B.factor R true x σ - B.factor R false x σ) * B.value R false x σ := by
              unfold OffPanel.term OffPanel.move
              simp only [h0, h1, and_self, ↓reduceIte]; ring
            rw [hd, abs_mul]
            have hf := factor_change hN B hij hR hm hG hs hx σ h0 h1
            have hmn : maskHit none (X.offEnd s false x) (X.offEnd s true x)
                (rootPanelAt B.q B.base (B.γ x) (maskTimes none τ r)) := fun v hv => by
              simp at hv
            have ci := hbi.2 r hmn h0
            have cj := hbj.2 r hmn h0
            have hv := hEnv s hs i j hij B R hR false x hx σ (aligned_rp B x τ) h0 _ _ ci cj
            calc |B.factor R true x σ - B.factor R false x σ| * |B.value R false x σ|
                ≤ Kc * (Sides.price s.length a * (gi x + gj x)) :=
                  mul_le_mul hf hv (abs_nonneg _) hKc
              _ = c * (gi x + gj x) := by rw [hc]; ring
          · have h1 : ¬ B.ordered R true x σ := fun h => h0 (hsame.mpr h)
            have hd : B.term R true x σ - B.term R false x σ - B.move R x σ = 0 := by
              unfold OffPanel.term OffPanel.move
              simp [h0, h1]
            rw [hd, abs_zero]; exact mul_nonneg hc0 (add_nonneg hbi.1 hbj.1)
        · simp only [abs_zero]; exact mul_nonneg hc0 (add_nonneg hbi.1 hbj.1))
  simp only [hgate] at key
  refine key.trans ?_
  change 1 * _ ≤ _
  rw [one_mul, integral_const_mul, integral_const_mul]
  have e1 := mul_le_mul_of_nonneg_left hJiI hc0
  have e2 := mul_le_mul_of_nonneg_left hJjI hc0
  rw [hc] at e1 e2 ⊢
  nlinarith

private theorem hit_piece {P : Parameters} {X : Sample P}
    {g a b : ℕ} (hG : X.Geo g)
    (hEnv : OffEnvelopes X a) (hCuts : OffCuts X b) {s : History.Word} (hs : s.length < X.d)
    {i j : ℕ} (hij : i ≠ j) (B : OffPanel X s i j) {R : OffRoute s} (hR : R ∈ B.list)
    {D : ℝ × Times → ℝ} (hD : Measurable D) {CD : ℝ} (hCD : 0 ≤ CD) (hDb : ∀ z, ‖D z‖ ≤ CD)
    (hDx : ∀ z : ℝ × Times, z.1 ∈ X.region →
      D z = B.term R true z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) -
        B.term R false z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) -
        B.move R z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2))
    (hat : ∀ q, freeMeasure X.D {q} = 0) {v : Level} (hv : v ∈ R.freeSlots) (σ0 : Times) :
    ∫ x, |integrateSlots (freeMeasure X.D) (gateSlot (some v) (X.offEnd s false x)
        (X.offEnd s true x) (fun τ => |D (x,τ)|)) R.freeSlots σ0| ∂X.χ
      ≤ (2^g * shift X.r s.length) * ((2 * 2^(32*(s.length+1)^2)) * Sides.price s.length a *
        (8 * (Sides.price s.length b * X.r^2))) := by
  have : IsFiniteMeasure X.χ := hG.finite
  have : IsFiniteMeasure (freeMeasure X.D) := ⟨freeMeasure_univ_lt_top X.D⟩
  have hνm : (freeMeasure X.D).real univ ≤ 1 := by
    rw [freeMeasure_real_univ_reserve]; linarith [X.D.floorRange.1]
  have hRR := list_routes B hR
  have hnd : R.freeSlots.Nodup := freeSlots_unique B.comb.fresh hRR
  have hregm : MeasurableSet X.region := retainedRegion_measurable _ _ _ _ _ _
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregm
  set Kf : ℝ := 2^(32*(s.length+1)^2)
  have hKf : 0 ≤ Kf := by positivity
  have hpa := (Sides.price_pos s.length a).le
  have hpb := (Sides.price_pos s.length b).le
  set c := 2 * Kf * Sides.price s.length a with hc
  have hc0 : 0 ≤ c := by positivity
  have hε : 0 ≤ (2:ℝ)^g * shift X.r s.length := mul_nonneg (by positivity)
    (shift_nonneg (r_pos X).le _)
  have ho : ∀ w ∈ (some v : Option Level), w ∈ R.freeSlots := by
    intro w hw; rw [Option.mem_some_iff.mp hw] at hv; exact hv
  obtain ⟨J1, hJ1, hJ10, hJ1I, h1⟩ := hCuts s hs i j hij B R hR false i (by simp) (some v) ho
  obtain ⟨J2, hJ2, hJ20, hJ2I, h2⟩ := hCuts s hs i j hij B R hR true i (by simp) (some v) ho
  obtain ⟨J3, hJ3, hJ30, hJ3I, h3⟩ := hCuts s hs i j hij B R hR false j (by simp) (some v) ho
  obtain ⟨J4, hJ4, hJ40, hJ4I, h4⟩ := hCuts s hs i j hij B R hR true j (by simp) (some v) ho
  have hfo := free_out B hR hv
  have key := masked2 (χ := X.χ) hνm hD.abs hCD (fun z => by simpa using hDb z)
    (lo_meas X s false) (lo_meas X s true) (some v) hε
    (hae.mono fun x hx => strip_measure hG hs hx hat) hnd ho
    (offSplit R.tree i) (offSplit R.tree j)
    (A := c * (4 * (Sides.price s.length b * X.r^2))) (by positivity)
    ((hJ1.add hJ2).const_mul c) ((hJ3.add hJ4).const_mul c)
    (fun r => mul_nonneg hc0 (add_nonneg (hJ10 r) (hJ20 r)))
    (fun r => mul_nonneg hc0 (add_nonneg (hJ30 r) (hJ40 r))) σ0 (fun τ => by
      obtain ⟨g1, hg1, hg1I, hg1b⟩ := h1 τ
      obtain ⟨g2, hg2, hg2I, hg2b⟩ := h2 τ
      obtain ⟨g3, hg3, hg3I, hg3b⟩ := h3 τ
      obtain ⟨g4, hg4, hg4I, hg4b⟩ := h4 τ
      refine ⟨fun x => c * ((g1 x + g3 x) + (g2 x + g4 x)),
        (((hg1.add hg3).add (hg2.add hg4))).const_mul c, ?_, ?_⟩
      · rw [integral_const_mul, integral_add (f := fun a => g1 a + g3 a)
          (g := fun a => g2 a + g4 a) (hg1.add hg3) (hg2.add hg4),
          integral_add hg1 hg3, integral_add hg2 hg4]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hg1I hg3I) (add_le_add hg2I hg4I)) hc0
        refine this.trans (le_of_eq ?_)
        split_ifs <;> ring
      · filter_upwards [hg1b, hg2b, hg3b, hg4b, hae] with x b1 b2 b3 b4 hx
        have hgn := add_nonneg (add_nonneg b1.1 b3.1) (add_nonneg b2.1 b4.1)
        refine ⟨mul_nonneg hc0 hgn, fun r hhit => ?_⟩
        rw [abs_abs, hDx _ hx]
        set σ := rootPanelAt B.q B.base (B.γ x) (maskTimes (some v) τ r) with hσ
        have hmh : maskHit (some v) (X.offEnd s false x) (X.offEnd s true x) σ := by
          intro w hw
          have hw' : v = w := Option.mem_some_iff.mp hw
          subst hw'
          rw [hσ, rp_free B _ _ hfo.1 hfo.2]
          exact hhit v hw
        have hal := aligned_rp B x (maskTimes (some v) τ r)
        have fb := factor_cap B hij hR
        rcases D_cases B R x σ with ⟨h0, h1, hd⟩ | ⟨h1, hd⟩ | ⟨h0, hd⟩ | ⟨-, -, hd⟩
        · rw [hd, abs_mul]
          have hv := hEnv s hs i j hij B R hR false x hx σ hal h0 _ _ (b1.2 r hmh h0)
            (b3.2 r hmh h0)
          have hf : |B.factor R true x σ - B.factor R false x σ| ≤ 2 * Kf := by
            have := abs_sub (B.factor R true x σ) (B.factor R false x σ)
            linarith [fb true x σ, fb false x σ]
          calc |B.factor R true x σ - B.factor R false x σ| * |B.value R false x σ|
              ≤ (2 * Kf) * (Sides.price s.length a * (g1 x + g3 x)) :=
                mul_le_mul hf hv (abs_nonneg _) (by positivity)
            _ ≤ c * ((g1 x + g3 x) + (g2 x + g4 x)) := by
                rw [hc]
                have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hKf) hpa)
                  (add_nonneg b2.1 b4.1)
                nlinarith
        · have hv := hEnv s hs i j hij B R hR true x hx σ hal h1 _ _ (b2.2 r hmh h1)
            (b4.2 r hmh h1)
          refine hd.trans ?_
          calc |B.factor R true x σ| * |B.value R true x σ|
              ≤ Kf * (Sides.price s.length a * (g2 x + g4 x)) :=
                mul_le_mul (fb true x σ) hv (abs_nonneg _) hKf
            _ ≤ c * ((g1 x + g3 x) + (g2 x + g4 x)) := by
                rw [hc]
                have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hKf) hpa)
                  (add_nonneg b1.1 b3.1)
                have := mul_nonneg (mul_nonneg hKf hpa) (add_nonneg b2.1 b4.1)
                nlinarith
        · have hv := hEnv s hs i j hij B R hR false x hx σ hal h0 _ _ (b1.2 r hmh h0)
            (b3.2 r hmh h0)
          refine hd.trans ?_
          calc |B.factor R false x σ| * |B.value R false x σ|
              ≤ Kf * (Sides.price s.length a * (g1 x + g3 x)) :=
                mul_le_mul (fb false x σ) hv (abs_nonneg _) hKf
            _ ≤ c * ((g1 x + g3 x) + (g2 x + g4 x)) := by
                rw [hc]
                have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hKf) hpa)
                  (add_nonneg b2.1 b4.1)
                have := mul_nonneg (mul_nonneg hKf hpa) (add_nonneg b1.1 b3.1)
                nlinarith
        · rw [hd, abs_zero]; exact mul_nonneg hc0 hgn)
  refine key.trans ?_
  change (2^g * shift X.r s.length) * _ ≤ _
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [integral_const_mul, integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hJ1 hJ2, integral_add hJ3 hJ4]
  have e1 := mul_le_mul_of_nonneg_left (add_le_add hJ1I hJ2I) hc0
  have e2 := mul_le_mul_of_nonneg_left (add_le_add hJ3I hJ4I) hc0
  rw [hc] at e1 e2 ⊢
  nlinarith

private theorem reg_of {P : Parameters} {X : Sample P} (f : ℝ → Times → ℝ)
    (hm : Measurable (Function.uncurry fun x => X.region.indicator f x)) (L : ℝ)
    (hL : ∀ x ∈ X.region, ∀ σ, |f x σ| ≤ L) {x : ℝ} (hx : x ∈ X.region) : Regular (f x) := by
  have e : f x = fun σ => Function.uncurry (fun x => X.region.indicator f x) (x, σ) := by
    funext σ; simp [Function.uncurry, Set.indicator_of_mem hx]
  exact ⟨by rw [e]; exact hm.comp (measurable_const.prodMk measurable_id), |L|, abs_nonneg _,
    fun σ => (Real.norm_eq_abs _).trans_le ((hL x hx σ).trans (le_abs_self _))⟩

private theorem reg_sub {F G : Times → ℝ} (hF : Regular F) (hG : Regular G) :
    Regular (fun σ => F σ - G σ) := by
  obtain ⟨C, hC, hF'⟩ := hF.bound
  obtain ⟨D, hD, hG'⟩ := hG.bound
  exact ⟨hF.meas.sub hG.meas, C + D, add_nonneg hC hD,
    fun σ => (norm_sub_le _ _).trans (add_le_add (hF' σ) (hG' σ))⟩

private theorem route_bound (hN : NormalizeStatement) {P : Parameters} {X : Sample P}
    {g m a b : ℕ} (hm : Real.exp (P.β^2) ≤ 2^m) (hG : X.Geo g) (hC : X.Charts)
    (hReg : OffRegular X) (hEnv : OffEnvelopes X a) (hCuts : OffCuts X b) {s : History.Word}
    (hs : s.length < X.d) {i j : ℕ} (hij : i ≠ j) (B : OffPanel X s i j) {R : OffRoute s}
    (hR : R ∈ B.list) :
    Bill X.χ (B.error R)
      ((X.r * coeffCap g m (P.β^2) s.length) * Sides.price s.length a *
        (4 * (Sides.price s.length b * X.r^2)) +
       4 * ((2^g * shift X.r s.length) * ((2 * 2^(32*(s.length+1)^2)) *
        Sides.price s.length a * (8 * (Sides.price s.length b * X.r^2))))) := by
  have : IsFiniteMeasure X.χ := hG.finite
  have : IsFiniteMeasure (freeMeasure X.D) := ⟨freeMeasure_univ_lt_top X.D⟩
  obtain ⟨hat, -, -, -⟩ := norm_facts hN X
  obtain ⟨-, hR'⟩ := hReg s hs i j hij B
  obtain ⟨hEint, -, hMeas⟩ := hR' R hR
  obtain ⟨hmt, Lt, hLt⟩ := hMeas (B.term R true) (Set.mem_insert_of_mem _ ⟨true, rfl⟩)
  obtain ⟨hmf, Lf, hLf⟩ := hMeas (B.term R false) (Set.mem_insert_of_mem _ ⟨false, rfl⟩)
  obtain ⟨hmv, Lm, hLm⟩ := hMeas (B.move R) (Set.mem_insert _ _)
  have hRR := list_routes B hR
  set L := R.freeSlots with hLdef
  have hρ : Measurable (fun z : ℝ × Times => (z.1, rootPanelAt B.q B.base (B.γ z.1) z.2)) :=
    measurable_fst.prodMk (rootPanelAt_measurable B.q B.base B.γ B.meas)
  let ind (f : ℝ → Times → ℝ) (z : ℝ × Times) : ℝ :=
    X.region.indicator f z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2)
  have hind (f : ℝ → Times → ℝ) (hf : Measurable (Function.uncurry fun x => X.region.indicator f x)) :
      Measurable (ind f) := hf.comp hρ
  have hindb (f : ℝ → Times → ℝ) (K : ℝ) (hK : ∀ x ∈ X.region, ∀ σ, |f x σ| ≤ K) (z : ℝ × Times) :
      |ind f z| ≤ |K| := by
    simp only [ind]
    by_cases hz : z.1 ∈ X.region
    · rw [Set.indicator_of_mem hz]; exact (hK _ hz _).trans (le_abs_self _)
    · rw [Set.indicator_of_notMem hz]; simp
  let D (z : ℝ × Times) : ℝ := ind (B.term R true) z - ind (B.term R false) z - ind (B.move R) z
  have hD : Measurable D := ((hind _ hmt).sub (hind _ hmf)).sub (hind _ hmv)
  set CD := |Lt| + |Lf| + |Lm|
  have hCD : 0 ≤ CD := by positivity
  have hDb : ∀ z, ‖D z‖ ≤ CD := by
    intro z
    rw [Real.norm_eq_abs]
    have := hindb _ _ hLt z; have := hindb _ _ hLf z; have := hindb _ _ hLm z
    have h1 := abs_sub (ind (B.term R true) z - ind (B.term R false) z) (ind (B.move R) z)
    have h2 := abs_sub (ind (B.term R true) z) (ind (B.term R false) z)
    linarith
  have hDx : ∀ z : ℝ × Times, z.1 ∈ X.region →
      D z = B.term R true z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) -
        B.term R false z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) -
        B.move R z.1 (rootPanelAt B.q B.base (B.γ z.1) z.2) := by
    intro z hz
    simp only [D, ind, Set.indicator_of_mem hz]
  set σ0 : Times := fun _ => 0
  set G0 : ℝ × Times → ℝ := (hitSet X s L)ᶜ.indicator (fun z => |D z|) with hG0
  have hG0m : Measurable G0 := hD.abs.indicator (hitSet_meas X s _).compl
  have hG0b : ∀ z, ‖G0 z‖ ≤ CD := by
    intro z
    simp only [hG0, Set.indicator, Real.norm_eq_abs]
    split_ifs
    · rw [abs_abs]; exact (Real.norm_eq_abs _ ▸ hDb z)
    · simpa using hCD
  let Gv (v : Level) (z : ℝ × Times) : ℝ :=
    gateSlot (some v) (X.offEnd s false z.1) (X.offEnd s true z.1) (fun τ => |D (z.1,τ)|) z.2
  have hGvm (v : Level) : Measurable (Gv v) :=
    hD.abs.indicator (maskHit_measurable (some v) (lo_meas X s false) (lo_meas X s true))
  have hGvb (v : Level) (z : ℝ × Times) : ‖Gv v z‖ ≤ CD :=
    gateSlot_bound (some v) hCD (fun τ => by simpa using hDb (z.1,τ)) _
  have hGv0 (v : Level) (z : ℝ × Times) : 0 ≤ Gv v z := by
    simp only [Gv, gateSlot, Set.indicator]
    split_ifs <;> simp
  have hdom : ∀ z, |D z| ≤ G0 z + ∑ v ∈ L.toFinset, Gv v z := by
    intro z
    by_cases hz : z ∈ hitSet X s L
    · obtain ⟨v, hv, hv'⟩ := hz
      have h1 : Gv v z = |D z| := by
        simp only [Gv, gateSlot]
        rw [Set.indicator_of_mem (show maskHit (some v) _ _ z.2 from fun w hw => by
          rw [← Option.mem_some_iff.mp hw]; exact hv')]
      have h2 := Finset.single_le_sum (f := fun v => Gv v z) (fun w _ => hGv0 w z)
        (List.mem_toFinset.mpr hv)
      have h3 : 0 ≤ G0 z := by
        simp only [hG0, Set.indicator]; split_ifs <;> simp
      linarith
    · have h1 : G0 z = |D z| := by
        simp only [hG0]; rw [Set.indicator_of_mem (show z ∈ (hitSet X s L)ᶜ from hz)]
      have h2 : 0 ≤ ∑ v ∈ L.toFinset, Gv v z := Finset.sum_nonneg fun w _ => hGv0 w z
      linarith
  have hsplit := slot_split (χ := X.χ) (ν := freeMeasure X.D) L σ0 D G0 Gv hD hG0m hGvm hCD
    hDb hG0b hGvb hdom
  have hcom := common_piece hN hm hG hC hEnv hCuts hs hij B hR hD hCD hDb hDx σ0
  have hhit (v : Level) (hv : v ∈ L.toFinset) :=
    hit_piece hG hEnv hCuts hs hij B hR hD hCD hDb hDx hat (List.mem_toFinset.mp hv) σ0

  have hregm : MeasurableSet X.region := retainedRegion_measurable _ _ _ _ _ _
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregm
  have hconv : ∫ x, |B.error R x| ∂X.χ =
      ∫ x, |integrateSlots (freeMeasure X.D) (fun τ => D (x,τ)) L σ0| ∂X.χ := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    have rt := reg_of _ hmt _ hLt hx
    have rf := reg_of _ hmf _ hLf hx
    have rv := reg_of _ hmv _ hLm hx
    have e1 : B.error R x = integrateSlots (freeMeasure X.D)
        (fun σ => B.term R true x σ - B.term R false x σ - B.move R x σ) L (B.γ x) := by
      rw [isub _ _ _ _ (reg_sub rt rf) rv, isub _ _ _ _ rt rf]
      rfl
    have hl : ∀ q ∈ L, q ∉ insert B.q B.base.forkNodes ∧ q ≠ 1 := fun q hq => free_out B hR hq
    have e2 := integrateSlots_rootPanelAt (freeMeasure X.D)
      (fun σ => B.term R true x σ - B.term R false x σ - B.move R x σ) B.q B.base L hl
      (B.γ x) σ0
    have hroot : rootPanelAt B.q B.base (B.γ x) σ0 = B.γ x := (B.root x).symm
    rw [hroot] at e2
    rw [e1, ← e2]
    congr 1
    congr 1
    funext τ
    exact (hDx (x,τ) hx).symm
  refine ⟨hEint, ?_⟩
  rw [hconv]
  refine hsplit.trans (add_le_add hcom ?_)
  refine (Finset.sum_le_sum hhit).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (L.toFinset.card : ℝ) ≤ 4 := by
    have h1 := List.toFinset_card_le L
    have h2 := (freeSlots_sub hRR).length_le
    rw [List.length_map, names_len B hij] at h2
    exact_mod_cast h1.trans h2
  refine mul_le_mul_of_nonneg_right hcard ?_
  have := shift_nonneg (r_pos X).le s.length
  have := (Sides.price_pos s.length a).le
  have := (Sides.price_pos s.length b).le
  positivity

private lemma exp_le_two_pow_aux (x : ℝ) : ∃ m : ℕ, Real.exp x ≤ (2:ℝ) ^ m := by
  refine ⟨2 * ⌈x⌉₊, ?_⟩
  have h1 : Real.exp x ≤ Real.exp ((⌈x⌉₊ : ℕ) : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil x)
  have h2 : Real.exp (((⌈x⌉₊ : ℕ) : ℝ) * 1) = Real.exp 1 ^ ⌈x⌉₊ := Real.exp_nat_mul 1 _
  rw [mul_one] at h2
  have h3 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have h4 : Real.exp 1 ^ ⌈x⌉₊ ≤ (4:ℝ) ^ ⌈x⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have h5 : (4:ℝ) ^ ⌈x⌉₊ = (2:ℝ) ^ (2 * ⌈x⌉₊) := by
    rw [pow_mul]; norm_num
  rw [h2] at h1
  exact h1.trans (h4.trans h5.le)

private lemma final_small (g a b A0 : ℕ) : ∃ C : ℕ, ∀ (d : ℕ) (cap : ℝ), Sides.Small d A0 cap →
    Sides.Small d C (cap * Sides.price d a * 4 * Sides.price d b +
      4 * (2^g * 1024 * 2^(32*(d+1)^2) * (2 * 2^(32*(d+1)^2)) * Sides.price d a * 8 *
        Sides.price d b)) := by
  refine ⟨1 + ((A0 + a + ⌈(4:ℝ)⌉₊ + b) +
    (⌈(4:ℝ)⌉₊ + (g + ⌈(1024:ℝ)⌉₊ + 32 + (⌈(2:ℝ)⌉₊ + 32) + a + ⌈(8:ℝ)⌉₊ + b))), ?_⟩
  intro d cap hcap
  have hg : Sides.Small d g ((2:ℝ)^g) := small_two_pow
    (Nat.le_mul_of_pos_right g (pow_pos (Nat.succ_pos d) 2))
  have h32 : Sides.Small d 32 ((2:ℝ)^(32*(d+1)^2)) := small_two_pow le_rfl
  have pa := Sides.Small.paid d a
  have pb := Sides.Small.paid d b
  have c4 := Sides.Small.fixed (x := (4:ℝ)) d (by norm_num)
  have c2 := Sides.Small.fixed (x := (2:ℝ)) d (by norm_num)
  have c8 := Sides.Small.fixed (x := (8:ℝ)) d (by norm_num)
  have c1024 := Sides.Small.fixed (x := (1024:ℝ)) d (by norm_num)
  exact (((hcap.mul pa).mul c4).mul pb).add
    (c4.mul (((((hg.mul c1024).mul h32).mul (c2.mul h32)).mul pa).mul c8 |>.mul pb))

public theorem OffFreeze : SKSharp.Low.OffFreezeStatement := by
  intro hS P g a b
  obtain ⟨m, hm⟩ := exp_le_two_pow_aux (P.β ^ 2)
  obtain ⟨A0, hA0⟩ := coeffCap_small g m (sq_nonneg P.β)
  obtain ⟨C, hCs⟩ := final_small g a b A0
  refine ⟨C, Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ X _ _ => ?_⟩
  intro hG hC hReg hEnv hCuts s hs i j hij B R hR
  have hb := route_bound hS.norm hm hG hC hReg hEnv hCuts hs hij B hR
  refine ⟨hb.1, hb.2.trans ?_⟩
  have hsm := (hCs s.length _ (hA0 s.length)).2
  have hr := (r_pos X).le
  have hr3 : 0 ≤ X.r ^ 3 := by positivity
  have e : (X.r * coeffCap g m (P.β^2) s.length) * Sides.price s.length a *
        (4 * (Sides.price s.length b * X.r^2)) +
       4 * ((2^g * shift X.r s.length) * ((2 * 2^(32*(s.length+1)^2)) *
        Sides.price s.length a * (8 * (Sides.price s.length b * X.r^2)))) =
      (coeffCap g m (P.β^2) s.length * Sides.price s.length a * 4 * Sides.price s.length b +
        4 * (2^g * 1024 * 2^(32*(s.length+1)^2) * (2 * 2^(32*(s.length+1)^2)) *
          Sides.price s.length a * 8 * Sides.price s.length b)) * X.r ^ 3 := by
    unfold shift; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hsm hr3

end SKSharp.Lower.Proofs
