module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs

open SKSharp SKSharp.Low
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank
open MeasureTheory Set Filter SKSharp.Moving
open scoped Classical ENNReal

private theorem maj_comb {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    {c1 c2 K1 K2 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) {F1 F2 G : Z → ℝ}
    (m1 : Majorant χ F1 K1) (m2 : Majorant χ F2 K2)
    (hG : ∀ z, G z = 0 ∨ |G z| ≤ c1 * F1 z + c2 * F2 z) :
    Majorant χ (fun z => |G z|) (c1 * K1 + c2 * K2) := by
  obtain ⟨g1, hg1, hI1, hm1⟩ := m1
  obtain ⟨g2, hg2, hI2, hm2⟩ := m2
  refine ⟨fun z => c1 * g1 z + c2 * g2 z, (hg1.const_mul c1).add (hg2.const_mul c2), ?_, ?_⟩
  · rw [integral_add (hg1.const_mul c1) (hg2.const_mul c2), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hI1 h1) (mul_le_mul_of_nonneg_left hI2 h2)
  · filter_upwards [hm1, hm2] with z hz1 hz2
    have hnn : 0 ≤ c1 * g1 z + c2 * g2 z := add_nonneg (mul_nonneg h1 hz1.1) (mul_nonneg h2 hz2.1)
    refine ⟨hnn, ?_⟩
    rcases hG z with h | h
    · rw [h, abs_zero]; exact hnn
    · exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hz1.2 h1)
        (mul_le_mul_of_nonneg_left hz2.2 h2))

private theorem maj_const {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    (hχ : χ.real univ ≤ 1) {E : ℝ} (hE : 0 ≤ E) : Majorant χ (fun _ => E) E := by
  refine ⟨fun _ => E, integrable_const _, ?_, .of_forall fun _ => ⟨hE, le_rfl⟩⟩
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left hE hχ

private theorem int_affine2 {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1) {J : α → ℝ} (hJ : Integrable J ν)
    {K A B : ℝ} (hI : ∫ w, J w ∂ν ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ w, (A + B * J w) ∂ν ≤ A + B * K := by
  rw [integral_add (integrable_const A) (hJ.const_mul B), integral_const, integral_const_mul,
    smul_eq_mul]
  have h1 : ν.real univ * A ≤ A := mul_le_of_le_one_left hA hν
  have h2 : B * ∫ w, J w ∂ν ≤ B * K := mul_le_mul_of_nonneg_left hI hB
  linarith

private noncomputable def rho (free : List SKSharp.Heat.ClockLevel) (γ τ : Times) : Times :=
  fun l => if l ∈ free then τ l else γ l

private theorem rho_update (free : List SKSharp.Heat.ClockLevel) (γ σ : Times)
    {u : SKSharp.Heat.ClockLevel} (hu : u ∈ free) (r : SKSharp.Heat.ClockLevel) :
    rho free γ (Function.update σ u r) = Function.update (rho free γ σ) u r := by
  funext l
  by_cases hl : l = u
  · subst hl; simp [rho, hu]
  · simp only [rho, Function.update_of_ne hl]

private theorem integrateSlots_rho {ν : Measure SKSharp.Heat.ClockLevel}
    (free : List SKSharp.Heat.ClockLevel) (γ : Times) (G : Times → ℝ) :
    ∀ (s : List SKSharp.Heat.ClockLevel), (∀ u ∈ s, u ∈ free) → ∀ σ : Times,
      integrateSlots ν (fun τ => G (rho free γ τ)) s σ = integrateSlots ν G s (rho free γ σ)
  | [], _, σ => rfl
  | u :: us, hs, σ => by
    simp only [integrateSlots]
    congr 1
    funext r
    rw [integrateSlots_rho free γ G us (fun v hv => hs v (List.mem_cons_of_mem _ hv)),
      rho_update free γ σ (hs u (List.mem_cons_self)) r]

private theorem integrateSlots_congr_off {ν : Measure SKSharp.Heat.ClockLevel} (G : Times → ℝ) :
    ∀ (s : List SKSharp.Heat.ClockLevel) (σ σ' : Times),
      (∀ l, l ∉ s → σ l = σ' l) → integrateSlots ν G s σ = integrateSlots ν G s σ'
  | [], σ, σ', h => by
    have : σ = σ' := funext fun l => h l (List.not_mem_nil)
    subst this
    rfl
  | u :: us, σ, σ', h => by
    simp only [integrateSlots]
    congr 1
    funext r
    apply integrateSlots_congr_off G us
    intro l hl
    by_cases hlu : l = u
    · subst hlu; simp
    · simp only [Function.update_of_ne hlu]
      exact h l (by simp [hl, hlu])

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
  have hmass : (SKUpper.freeMeasure D).real univ = 1 - D.s := SKUpper.freeMeasure_real_univ_reserve D
  have hs0 : ‖D.s‖ ≤ 1 / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hm0 : 0 ≤ (SKUpper.freeMeasure D).real univ := by
    rw [hmass]; linarith [hs.2]
  have hm1 : (SKUpper.freeMeasure D).real univ ≤ 1 := by
    rw [hmass]; linarith [hs.1]
  have hsm : ‖D.s‖ + (SKUpper.freeMeasure D).real univ ≤ 3 / 2 := by linarith
  have hsm0 : 0 ≤ ‖D.s‖ + (SKUpper.freeMeasure D).real univ := by positivity
  have hu : ((T.size + 2 * 4 : ℕ) : ℝ) ≤ 3 * (n : ℝ) + 11 := by
    exact_mod_cast (show T.size + 2 * 4 ≤ 3 * n + 11 by omega)
  have hu0 : (0 : ℝ) ≤ ((T.size + 2 * 4 : ℕ) : ℝ) := Nat.cast_nonneg _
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

private theorem price_le_of_le (d k k' : ℕ) (h : k ≤ k') :
    Sides.price d k ≤ Sides.price d k' := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem price_mul (d k k' : ℕ) :
    Sides.price d k * Sides.price d k' = Sides.price d (k + k') := by
  unfold Sides.price
  rw [← pow_add]
  congr 1
  ring

private theorem one_le_price (d k : ℕ) : (1:ℝ) ≤ Sides.price d k := by
  unfold Sides.price
  exact one_le_pow₀ (by norm_num)

private theorem two_le_price (d : ℕ) : (2:ℝ) ≤ Sides.price d 1 := by
  unfold Sides.price
  have : 1 ≤ (1 * (d + 1) ^ 2) := by rw [one_mul]; exact Nat.one_le_pow _ _ (Nat.succ_pos d)
  calc (2:ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (1 * (d + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) this

private theorem two_pow_le_price (d w : ℕ) : (2:ℝ) ^ w ≤ Sides.price d w := by
  unfold Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.le_mul_of_pos_right w (by positivity)

private theorem final_bound (d a m w : ℕ) {r3 E : ℝ} (hr : 0 ≤ r3) (hE : E ≤ 2 ^ w * r3) :
    Sides.price d 32 * Sides.price d a * (Sides.price d m * r3) + Sides.price d 32 * E ≤
      Sides.price d (1 + 32 + a + m + w) * r3 := by
  have p32 := one_le_price d 32
  have pa := one_le_price d a
  have pm := one_le_price d m
  have pw := one_le_price d w
  have p1 := two_le_price d
  have hEw : E ≤ Sides.price d w * r3 :=
    hE.trans (mul_le_mul_of_nonneg_right (two_pow_le_price d w) hr)
  set Q := Sides.price d 32 * Sides.price d a * Sides.price d m * Sides.price d w with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpam : 1 ≤ Sides.price d a * Sides.price d m := by nlinarith
  have e1 : Sides.price d 32 * Sides.price d a * (Sides.price d m * r3) ≤ Q * r3 := by
    have h0 : 0 ≤ Sides.price d 32 * Sides.price d a * Sides.price d m * r3 := by positivity
    have := mul_le_mul_of_nonneg_left pw h0
    rw [hQ]; nlinarith
  have e2 : Sides.price d 32 * E ≤ Q * r3 := by
    have h0 : 0 ≤ Sides.price d 32 * Sides.price d w * r3 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hpam h0
    have h4 := mul_le_mul_of_nonneg_left hEw (by linarith : (0:ℝ) ≤ Sides.price d 32)
    rw [hQ]; nlinarith
  have e3 : 2 * (Q * r3) ≤ Sides.price d 1 * (Q * r3) :=
    mul_le_mul_of_nonneg_right p1 (mul_nonneg hQ0 hr)
  have e4 : Sides.price d (1 + 32 + a + m + w) * r3 = Sides.price d 1 * (Q * r3) := by
    rw [← price_mul, ← price_mul, ← price_mul, ← price_mul, hQ]
    ring
  rw [e4]
  linarith

public theorem OffMixed : SKSharp.Low.OffMixedStatement := by
  intro hShared P g w t f a
  refine ⟨1 + 32 + a + max t f + w, Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ X _ _ => ?_⟩
  intro hGeo hCharts hReg hRead hWeights hPrices hFresh hSingles s hs i j hij B R hR S u v hSingle
  have : IsFiniteMeasure X.χ := hGeo.finite
  have hνfin : IsFiniteMeasure (SKUpper.freeMeasure X.D) :=
    ⟨SKUpper.freeMeasure_univ_lt_top X.D⟩
  have hνmass : (SKUpper.freeMeasure X.D).real univ ≤ 1 := by
    rw [SKUpper.freeMeasure_real_univ_reserve]; linarith [X.D.floorRange.1]
  have hχmass : X.χ.real univ ≤ 1 := hGeo.mass_le
  have hr0 : 0 ≤ X.r := by
    unfold Sample.r SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr3 : 0 ≤ X.r ^ 3 := pow_nonneg hr0 3
  have hD2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  obtain ⟨-, hR'⟩ := hReg s hs i j hij B
  obtain ⟨-, hMint, hMeas⟩ := hR' R hR
  obtain ⟨hMmeas, L, hL⟩ := hMeas (B.move R) (Set.mem_insert _ _)
  obtain ⟨hav, hv, hneq', havoid, hrd⟩ := (hRead s hs i j hij B R hR).2.2.1 S u v hSingle
  have hSq := hSingles s hs i j hij B R hR S u v hSingle
  obtain ⟨l, hl⟩ : ∃ l : SKUpper.Level, l = exteriorDeparture 0 S u := ⟨_, rfl⟩
  rw [← hl] at hav hneq' hSq
  obtain ⟨hPmaj, -⟩ := hPrices s hs
  obtain ⟨Jf, hJf, hJf0, hJfI, hJfm⟩ := hFresh s hs
  have hEw : bandScoreEnergy X.D (P.J.a / 2) ≤ 2 ^ w * X.r ^ 3 := hWeights.mixed
  have hE0 : 0 ≤ bandScoreEnergy X.D (P.J.a / 2) := bandScoreEnergy_nonneg X.D (P.J.a / 2)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = bandScoreEnergy X.D (P.J.a / 2) := ⟨_, rfl⟩
  rw [← hEdef] at hEw hE0
  have hpos : ∀ k : ℕ, (0:ℝ) ≤ Sides.price s.length k := fun k => by
    unfold Sides.price; positivity

  have hU : Unused B.q B.base B.names := B.comb.fresh
  have hRR : R ∈ routes B.q B.names B.base := (List.mem_filter.mp hR).1
  have hdisj : ∀ z ∈ insert B.q B.base.forkNodes, z ∉ R.freeSlots :=
    fun z hz hzR => (freeSlots_disjoint hU hRR hzR) hz
  have hali : ∀ (z : ℝ) (σ : Times), B.aligned z (rho R.freeSlots (B.γ z) σ) := by
    intro z σ
    unfold OffPanel.aligned
    intro q hq
    simp [rho, hdisj q hq]
  have hLen : B.names.length = 4 := by
    have h1 := congrArg List.length B.comb.tags_eq
    have h2 := tags_len (X := Name (JointName (row s).length)) (pair := marks) (fun _ => rfl)
      ({i, j} : Labels)
    rw [List.length_map, h2, Finset.card_pair hij] at h1
    omega
  have hTs : B.base.size = 3 * (s.length + 1) + 3 := by
    have hJ : (jointPast B.oldTime).length = s.length + 1 := by
      rw [jointPast, List.length_ofFn]
      simp [row]
    show (combTree _ _ _ (jointPast B.oldTime)).size = _
    rw [comb_size, hJ]
  have hCoef : ∀ σ, |panelCoefficient X.D X.Q (offL s) (offR s) ({i, j} : Labels) R σ| ≤
      Sides.price s.length 32 := by
    intro σ
    have hcap := panel_cap X.D X.Q (offL s) (offR s) ({i, j} : Labels)
      (Finset.card_pair hij) hRR (s.length + 1) (by omega) hLen (le_of_eq hTs) σ
    unfold Sides.price
    exact hcap.trans_eq (by ring_nf)

  have hCutpoint : ∀ x, x ∈ X.region → P.J.a / 2 ≤ (X.offEnd s true x : ℝ) := by
    intro x hx
    have hoff : X.offset (row s) true = 2 * LowerFork.shift X.r s.length := by
      cases s <;> simp [row, Sample.offset]
    have hshift := LowerFork.shift_mono_public hr0 (show s.length ≤ X.d by omega)
    have hzmem : x + X.offset (row s) true ∈ Icc x (x + 2 * LowerFork.shift X.r X.d) := by
      rw [hoff]
      constructor
      · have hsh0 := LowerFork.shift_nonneg hr0 s.length
        linarith
      · linarith
    have hsupp := hGeo.supp x hx _ hzmem
    have hsupp' : x + 2 * LowerFork.shift X.r s.length ∈ Ioo P.J.a P.J.c := by
      simpa [hoff] using hsupp.1
    have h01' : x + 2 * LowerFork.shift X.r s.length ∈ Icc (0:ℝ) 1 := by
      constructor
      · linarith [P.J.start, hsupp'.1]
      · linarith [P.J.interior, P.J.top.2, hsupp'.2]
    have hval : (X.offEnd s true x : ℝ) = x + X.offset (row s) true := by
      change (X.mark (row s) true x : ℝ) = _
      rw [Sample.mark, hoff]
      exact LowerFork.translatedMark_val h01'
    rw [hval]
    linarith [P.J.start, hsupp.1.1]

  obtain ⟨Fr, hFrdef⟩ : ∃ Fr : ℝ × Times → ℝ, ∀ x σ,
      Fr (x, σ) = X.region.indicator (B.move R) x (rho R.freeSlots (B.γ x) σ) :=
    ⟨fun z => X.region.indicator (B.move R) z.1 (rho R.freeSlots (B.γ z.1) z.2),
      fun _ _ => rfl⟩
  have hFm : Measurable Fr := by
    have hr : ∀ l, Measurable (fun z : ℝ × Times => rho R.freeSlots (B.γ z.1) z.2 l) := by
      intro l
      by_cases hl : l ∈ R.freeSlots
      · simp only [rho, hl, ↓reduceIte]
        exact (measurable_pi_apply l).comp measurable_snd
      · simp only [rho, hl, ↓reduceIte]
        exact (measurable_pi_apply l).comp (B.meas.comp measurable_fst)
    have hcomp : Measurable (fun z : ℝ × Times => (z.1, rho R.freeSlots (B.γ z.1) z.2)) :=
      measurable_fst.prodMk (Measurable.of_eval hr)
    have heq : Fr = (Function.uncurry fun x => X.region.indicator (B.move R) x) ∘
        (fun z : ℝ × Times => (z.1, rho R.freeSlots (B.γ z.1) z.2)) := by
      funext ⟨x, σ⟩
      exact hFrdef x σ
    rw [heq]
    exact hMmeas.comp hcomp
  have hC0 : (0:ℝ) ≤ |L| := abs_nonneg L
  have hCb : ∀ z, ‖Fr z‖ ≤ |L| := by
    rintro ⟨x, σ⟩
    rw [hFrdef, Real.norm_eq_abs]
    by_cases hx : x ∈ X.region
    · rw [Set.indicator_of_mem hx]
      exact (hL x hx _).trans (le_abs_self L)
    · rw [Set.indicator_of_notMem hx]
      simp

  have hslot : ∀ x τ, integrateSlots (SKUpper.freeMeasure X.D) (fun γ => Fr (x, γ)) [v] τ = 0 ∨
      |integrateSlots (SKUpper.freeMeasure X.D) (fun γ => Fr (x, γ)) [v] τ| ≤
        Sides.price s.length 32 * Sides.price s.length a *
          B.fee x (rho R.freeSlots (B.γ x) τ) l + Sides.price s.length 32 * E := by
    intro x τ
    have hunf : integrateSlots (SKUpper.freeMeasure X.D) (fun γ => Fr (x, γ)) [v] τ =
        ∫ r, Fr (x, Function.update τ v r) ∂(SKUpper.freeMeasure X.D) := rfl
    by_cases hx : x ∈ X.region
    swap
    · left
      rw [hunf]
      have : (fun r => Fr (x, Function.update τ v r)) = fun _ => 0 := by
        funext r
        rw [hFrdef, Set.indicator_of_notMem hx]
        rfl
      rw [this, integral_zero]
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = rho R.freeSlots (B.γ x) τ := ⟨_, rfl⟩
    rw [← hσ]
    have hSigw : ∀ r, rho R.freeSlots (B.γ x) (Function.update τ v r) = Function.update σ v r := by
      intro r; rw [hσ]; exact rho_update R.freeSlots (B.γ x) τ hv r
    have hAlignw : ∀ r, B.aligned x (Function.update σ v r) := by
      intro r; rw [← hSigw r]; exact hali x _
    have hret : ∀ r, S.retimeClocks (Function.update σ v r) = S.retimeClocks σ := by
      intro r
      exact S.retime_congr_of_avoidsWindow _ _
        (fun q hq => Function.update_of_ne (show q ≠ v from hq) r σ) havoid
    obtain ⟨Fp, hFp⟩ : ∃ Fp : Path.Point X.D → ℝ,
        Fp = X.offOne s x (B.hits R) (S.retimeClocks σ) u := ⟨_, rfl⟩
    obtain ⟨coef, hcoef⟩ : ∃ coef : SKUpper.Level → ℝ, coef = fun r =>
        if B.ordered R false x (Function.update σ v r) ∧ B.ordered R true x (Function.update σ v r)
        then B.factor R true x (Function.update σ v r) else 0 := ⟨_, rfl⟩
    have hK := hpos 32
    have hCoefBound : ∀ r, |coef r| ≤ Sides.price s.length 32 := by
      intro r
      rw [hcoef]
      dsimp only
      split_ifs
      · exact hCoef _
      · rw [abs_zero]; exact hK
    have hAt : ∀ e : Bool, Measurable (fun r : SKUpper.Level =>
        B.atEnd e x (Function.update σ v r)) := by
      intro e
      refine measurable_pi_iff.mpr fun q => ?_
      simp only [OffPanel.atEnd, Function.update_apply]
      split_ifs
      · exact measurable_const
      · exact measurable_id
      · exact measurable_const
    have hCoefMeas : Measurable coef := by
      have hset : ∀ e : Bool, MeasurableSet {r : SKUpper.Level |
          B.ordered R e x (Function.update σ v r)} :=
        fun e => (measurableSet_strict_zero R.tree).preimage (hAt e)
      have hPanel : Measurable (fun r : SKUpper.Level => B.factor R true x
          (Function.update σ v r)) :=
        (panelCoefficient_measurable X.D X.Q (offL s) (offR s) ({i, j} : Labels) R).comp
          (hAt true)
      rw [hcoef]
      exact Measurable.ite ((hset false).inter (hset true)) hPanel measurable_const
    have hCoefZero : ∀ r, r ∉ cutoffBand (P.J.a / 2) → coef r = 0 := by
      intro r hr
      by_contra hne
      have hOrd : B.ordered R false x (Function.update σ v r) ∧
          B.ordered R true x (Function.update σ v r) := by
        by_contra hno
        apply hne
        rw [hcoef]
        dsimp only
        rw [ite_eq_right hno]
      have hlt := (hrd x hx _ ⟨hAlignw r, hOrd.1, hOrd.2⟩).1
      rw [Function.update_self] at hlt
      apply hr
      change P.J.a / 2 ≤ (r : ℝ)
      exact (hCutpoint x hx).trans hlt.le
    have hPoint : ∀ r, Fr (x, Function.update τ v r) =
        coef r * ∫ ω, Fp ω * planted X.D r ω ∂Path.law X.D := by
      intro r
      rw [hFrdef, Set.indicator_of_mem hx, hSigw]
      unfold OffPanel.move
      by_cases hOrd : B.ordered R false x (Function.update σ v r) ∧
          B.ordered R true x (Function.update σ v r)
      · rw [ite_eq_left hOrd, hcoef]
        dsimp only
        rw [ite_eq_left hOrd]
        have h := (hrd x hx _ ⟨hAlignw r, hOrd.1, hOrd.2⟩).2.2.2
        rw [hret r, Function.update_self, ← hFp] at h
        rw [h]
      · rw [ite_eq_right hOrd, hcoef]
        dsimp only
        rw [ite_eq_right hOrd, zero_mul]
    by_cases hex : ∃ r, B.ordered R false x (Function.update σ v r) ∧
        B.ordered R true x (Function.update σ v r)
    · right
      obtain ⟨r₀, hOrd₀⟩ := hex
      have hcom₀ : B.common R x (Function.update σ v r₀) := ⟨hAlignw r₀, hOrd₀.1, hOrd₀.2⟩
      have hRd₀ := hrd x hx _ hcom₀
      rw [hret r₀, ← hFp] at hRd₀
      have hFmem : MemLp Fp ⊤ (Path.law X.D) := hRd₀.2.1
      have hFint : Integrable Fp (Path.law X.D) := hFmem.integrable le_top
      have hF2 : MemLp Fp 2 (Path.law X.D) := hFmem.mono_exponent le_top
      have hFmean : (∫ ω, Fp ω ∂Path.law X.D) = 0 := hRd₀.2.2.1
      have hsq := hSq x hx _ hcom₀
      rw [hret r₀, ← hFp] at hsq
      have hfee : B.fee x (Function.update σ v r₀) l = B.fee x σ l := by
        unfold OffPanel.fee
        rw [Function.update_of_ne hneq']
      rw [hfee] at hsq
      have hA0 : 0 ≤ Sides.price s.length a * B.fee x σ l :=
        le_trans (integral_nonneg fun _ => sq_nonneg _) hsq
      have hPair := integrate_planted_pairing X.D hD2 hρ hCoefMeas hK hCoefBound hFint
      have hBd := plantedPairing_bound X.D hD2 hρ hCoefMeas hK hCoefBound hCoefZero hF2 hFmean
      rw [← hEdef] at hBd
      rw [hunf, integral_congr_ae (Filter.Eventually.of_forall hPoint), hPair]
      have hs1 : √(∫ ω, Fp ω ^ 2 ∂Path.law X.D) ≤ √(Sides.price s.length a * B.fee x σ l) :=
        Real.sqrt_le_sqrt hsq
      have hA := Real.sq_sqrt hA0
      have hB := Real.sq_sqrt hE0
      have hn1 := Real.sqrt_nonneg (Sides.price s.length a * B.fee x σ l)
      have hn2 := Real.sqrt_nonneg E
      have hn3 := Real.sqrt_nonneg (∫ ω, Fp ω ^ 2 ∂Path.law X.D)
      have hY : 2 * √(Sides.price s.length a * B.fee x σ l) * √E ≤
          Sides.price s.length a * B.fee x σ l + E := by
        nlinarith [sq_nonneg (√(Sides.price s.length a * B.fee x σ l) - √E)]
      have hm : 2 * Sides.price s.length 32 * √(∫ ω, Fp ω ^ 2 ∂Path.law X.D) * √E ≤
          Sides.price s.length 32 * (2 * √(Sides.price s.length a * B.fee x σ l) * √E) := by
        have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK)
        have := mul_le_mul_of_nonneg_right this hn2
        linarith
      have hm2 := mul_le_mul_of_nonneg_left hY hK
      calc _ ≤ _ := hBd
        _ ≤ _ := hm
        _ ≤ _ := hm2
        _ = _ := by ring
    · left
      rw [hunf]
      have : (fun r => Fr (x, Function.update τ v r)) = fun _ => 0 := by
        funext r
        rw [hPoint r, hcoef]
        dsimp only
        rw [ite_eq_right (fun h => hex ⟨r, h⟩), zero_mul]
      rw [this, integral_zero]

  have hc1 : (0:ℝ) ≤ Sides.price s.length 32 * Sides.price s.length a :=
    mul_nonneg (hpos 32) (hpos a)
  have hc2 : (0:ℝ) ≤ Sides.price s.length 32 := hpos 32
  have hEmaj : Majorant X.χ (fun _ => E) E := maj_const hχmass hE0
  have hmain : ∃ (T : List SKSharp.Heat.ClockLevel) (K : ℝ), T.Nodup ∧ T ⊆ R.freeSlots ∧
      K ≤ Sides.price s.length (1 + 32 + a + max t f + w) * X.r ^ 3 ∧ ∀ τ : Times,
        Majorant X.χ (fun x => |integrateSlots (SKUpper.freeMeasure X.D)
          (fun γ => Fr (x, γ)) T τ|) K := by
    have hfin := final_bound s.length a (max t f) w hr3 hEw
    by_cases hOld : l ∈ Set.range B.oldTime
    · refine ⟨[v], Sides.price s.length 32 * Sides.price s.length a *
          (Sides.price s.length t * X.r ^ 3) + Sides.price s.length 32 * E,
        List.nodup_singleton _, ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_singleton.mp hz]; exact hv
      · refine le_trans ?_ hfin
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (price_le_of_le s.length t (max t f) (le_max_left _ _)) hr3)
          hc1
        linarith
      · intro τ
        refine maj_comb hc1 hc2 hPmaj hEmaj (fun z => ?_)
        have h := hslot z τ
        have hfee : B.fee z (rho R.freeSlots (B.γ z) τ) l = X.offPrescribed s z := by
          unfold OffPanel.fee; rw [ite_eq_left hOld]
        rwa [hfee] at h
    · have hlf : l ∈ R.freeSlots := hav.resolve_left hOld
      refine ⟨[l, v], Sides.price s.length 32 * E + Sides.price s.length 32 *
          Sides.price s.length a * (Sides.price s.length f * X.r ^ 3), ?_, ?_, ?_, ?_⟩
      · simp [hneq']
      · intro z hz
        rcases List.mem_cons.mp hz with h | h
        · rw [h]; exact hlf
        · rw [List.mem_singleton.mp h]; exact hv
      · refine le_trans ?_ hfin
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (price_le_of_le s.length f (max t f) (le_max_right _ _)) hr3)
          hc1
        linarith
      · intro τ
        have hper : ∀ r, Majorant X.χ (fun z => |integrateSlots (SKUpper.freeMeasure X.D)
            (fun γ => Fr (z, γ)) [v] (Function.update τ l r)|)
            (Sides.price s.length 32 * E + Sides.price s.length 32 * Sides.price s.length a * Jf r) := by
          intro r
          refine (maj_comb hc1 hc2 (hJfm r) hEmaj (fun z => ?_)).enlarge (le_of_eq (by ring))
          have h := hslot z (Function.update τ l r)
          have hfee : B.fee z (rho R.freeSlots (B.γ z) (Function.update τ l r)) l =
              X.offFresh s r z := by
            unfold OffPanel.fee
            rw [ite_eq_right hOld]
            simp [rho, hlf]
          rwa [hfee] at h
        have hint := SKSharp.Heat.Spine.inner_single_price hFm hC0 hCb [v] l τ
          (fun r => Sides.price s.length 32 * E + Sides.price s.length 32 *
            Sides.price s.length a * Jf r) ((integrable_const _).add (hJf.const_mul _)) hper
        exact hint.enlarge (int_affine2 hνmass hJf hJfI (mul_nonneg hc2 hE0) hc1)
  obtain ⟨T, K, hTnd, hTsub, hK, hP⟩ := hmain
  have hsnd : R.freeSlots.Nodup := freeSlots_unique hU hRR
  have hbd := integrateSlots_inner_price hνmass hFm hC0 hCb hsnd hTnd hTsub (B.γ 0) hP
  have hregm : MeasurableSet X.region := LowerFork.retainedRegion_measurable _ _ _ _ _ _
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregm
  have hconv : ∫ x, |B.moving R x| ∂X.χ =
      ∫ x, |integrateSlots (SKUpper.freeMeasure X.D) (fun γ => Fr (x, γ)) R.freeSlots (B.γ 0)|
        ∂X.χ := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    have e1 : (fun γ => Fr (x, γ)) = fun γ => B.move R x (rho R.freeSlots (B.γ x) γ) := by
      funext γ; rw [hFrdef, Set.indicator_of_mem hx]
    have e2 := integrateSlots_rho (ν := SKUpper.freeMeasure X.D) R.freeSlots (B.γ x)
      (B.move R x) R.freeSlots (fun u hu => hu) (B.γ 0)
    have e3 := integrateSlots_congr_off (ν := SKUpper.freeMeasure X.D) (B.move R x) R.freeSlots
      (rho R.freeSlots (B.γ x) (B.γ 0)) (B.γ x) (fun l hl => by simp [rho, hl])
    rw [e1, e2, e3]
    rfl
  unfold OffPanel.paid Bill
  refine ⟨hMint, ?_⟩
  rw [hconv]
  exact hbd.trans hK

end SKSharp.Lower.Proofs
