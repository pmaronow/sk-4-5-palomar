module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp SKSharp.Low SKUpper
open Heat Heat.MarkedNames Heat.Sites Cavity Heat.CompactRow Heat.Placement LowerFork

noncomputable section

private theorem level_coe {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ((SKSharp.Path.level y : Level) : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hy)

private theorem measurable_level : Measurable SKSharp.Path.level := by
  unfold SKSharp.Path.level
  exact (continuous_projIcc (h := zero_le_one)).measurable

private theorem pa_sub (K : Cavity.Labels) (j : ℕ) (f g : Cavity.Labels → ℝ) :
    Cavity.poolAverage K j (fun A => f A - g A) =
      Cavity.poolAverage K j f - Cavity.poolAverage K j g := by
  unfold Cavity.poolAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]

private theorem lip_step (ν : Measure Level) [IsFiniteMeasure ν] (s K lo hi : ℝ) (F : ℝ → ℝ)
    (hK : 0 < K)
    (hF : ∀ x : ℝ, lo ≤ x → x ≤ hi → ν.real {w : Level | (w:ℝ) ≤ x} = F x - s)
    (hdens : ∀ a b : ℝ, lo ≤ a → a ≤ b → b ≤ hi → F b - F a ≤ K * (b - a))
    (q t : Level) (hqt : q ≤ t) (hq : lo < (q:ℝ)) (ht : (t:ℝ) ≤ hi) :
    0 ≤ (s + ν.real (Iio t)) - (s + ν.real (Iio q)) ∧
    (s + ν.real (Iio t)) - (s + ν.real (Iio q)) ≤ K * ((t:ℝ) - q) ∧
    0 ≤ (s + ν.real (Iic t)) - (s + ν.real (Iic q)) ∧
    (s + ν.real (Iic t)) - (s + ν.real (Iic q)) ≤ K * ((t:ℝ) - q) := by
  have hqt' : (q:ℝ) ≤ t := Subtype.coe_le_coe.mpr hqt
  have hlo_t : lo ≤ (t:ℝ) := hq.le.trans hqt'
  have hq_hi : (q:ℝ) ≤ hi := hqt'.trans ht
  have hR : ∀ w : Level, lo ≤ (w:ℝ) → (w:ℝ) ≤ hi → ν.real (Iic w) = F w - s := by
    intro w h1 h2
    exact hF (w:ℝ) h1 h2
  have hRq := hR q hq.le hq_hi
  have hRt := hR t hlo_t ht
  have hmono_iic : ν.real (Iic q) ≤ ν.real (Iic t) :=
    measureReal_mono (Iic_subset_Iic.mpr hqt)
  have hmono_iio : ν.real (Iio q) ≤ ν.real (Iio t) :=
    measureReal_mono (Iio_subset_Iio hqt)
  have sandwich : ∀ q' : ℝ, lo ≤ q' → q' < (q:ℝ) →
      (s + ν.real (Iio t)) - (s + ν.real (Iio q)) ≤ F t - F q' := by
    intro q' h1 h2
    have hsub : {w : Level | (w:ℝ) ≤ q'} ⊆ Iio q := by
      intro w hw
      show w < q
      exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt hw h2)
    have hA : ν.real {w : Level | (w:ℝ) ≤ q'} ≤ ν.real (Iio q) := measureReal_mono hsub
    have hB : ν.real (Iio t) ≤ ν.real (Iic t) := measureReal_mono Iio_subset_Iic_self
    have hC := hF q' h1 (by linarith)
    rw [hRt] at hB
    linarith
  constructor
  · linarith
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmin : 0 < min (ε / K) ((q:ℝ) - lo) := lt_min (div_pos hε hK) (by linarith)
    have hδ1 : min (ε / K) ((q:ℝ) - lo) ≤ ε / K := min_le_left _ _
    have hδ2 : min (ε / K) ((q:ℝ) - lo) ≤ (q:ℝ) - lo := min_le_right _ _
    have hq' : lo ≤ (q:ℝ) - min (ε / K) ((q:ℝ) - lo) := by linarith
    have hq'' : (q:ℝ) - min (ε / K) ((q:ℝ) - lo) < q := by linarith
    have key := sandwich _ hq' hq''
    have hd := hdens ((q:ℝ) - min (ε / K) ((q:ℝ) - lo)) t hq' (by linarith) ht
    have hKδ : K * min (ε / K) ((q:ℝ) - lo) ≤ ε := by
      calc K * min (ε / K) ((q:ℝ) - lo) ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hδ1 hK.le
        _ = ε := by field_simp
    have hexp : K * ((t:ℝ) - ((q:ℝ) - min (ε / K) ((q:ℝ) - lo))) =
        K * ((t:ℝ) - q) + K * min (ε / K) ((q:ℝ) - lo) := by ring
    linarith
  constructor
  · linarith
  · have hd := hdens (q:ℝ) t hq.le hqt' ht
    linarith

private theorem radius_pos_of {P : Parameters} (X : Sample P) : 0 < X.r :=
  SKSharp.radius_pos (by have := X.hn; omega)

private theorem shift_nonneg_of {P : Parameters} (X : Sample P) (j : ℕ) :
    0 ≤ SKSharp.LowerFork.shift X.r j := by
  unfold SKSharp.LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) (radius_pos_of X).le) (by positivity)

private theorem shift_mono_of {P : Parameters} (X : Sample P) {i j : ℕ} (hij : i ≤ j) :
    SKSharp.LowerFork.shift X.r i ≤ SKSharp.LowerFork.shift X.r j :=
  SKSharp.LowerFork.shift_mono_public (radius_pos_of X).le hij

private noncomputable def testGt {P : Parameters} (X : Sample P)
    (s : History.Word) (z : ℝ) (w : JointName s.length → QuantitativePaper.Configuration X.D.N) : ℝ :=
  X.region.piecewise (fun x => X.test s x w) (fun _ => 0) z

private theorem testGt_measurable {P : Parameters} (X : Sample P)
    (s : History.Word) (hm : MeasurableSet X.region)
    (hc : ∀ w, ContinuousOn (fun x => X.test s x w) X.region)
    (w : JointName s.length → QuantitativePaper.Configuration X.D.N) :
    Measurable (fun z => testGt X s z w) :=
  ContinuousOn.measurable_piecewise (hc w) continuousOn_const hm

private theorem mean_gap_window {P : Parameters} {G : ℕ} {X : Sample P}
    (hg : X.Geo G) (j : ℕ) (hjd : j ≤ X.d) {x z : ℝ}
    (hx : x ∈ X.region) (hz : z ∈ Icc x (x + 2 * SKSharp.LowerFork.shift X.r j)) :
    |(varianceMap X.D (SKSharp.Path.level z) : ℝ) - z| ≤
      100 * SKSharp.LowerFork.width X.r j := by
  have hr := radius_pos_of X
  have hr1 : X.r ≤ 1 := SKSharp.radius_le (by have := X.hn; omega)
  have hmono : SKSharp.LowerFork.shift X.r j ≤ SKSharp.LowerFork.shift X.r X.d :=
    SKSharp.LowerFork.shift_mono_public hr.le hjd
  obtain ⟨i, hi, hxi⟩ := SKSharp.LowerFork.retainedRegion_witness hx
  have hsh : 2 * SKSharp.LowerFork.shift X.r j ≤ P.η :=
    (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans X.fit
  have hsep := SKSharp.LowerFork.retained_separation hg.tiling X.ht.1 hr hr1 hg.buf hi hxi j hsh
  have hm := hsep.2.2 z hz
  have hz' : z ∈ Icc x (x + 2 * SKSharp.LowerFork.shift X.r X.d) := by
    refine ⟨hz.1, ?_⟩
    have := hz.2
    nlinarith
  have hsupp := hg.supp x hx z hz'
  obtain ⟨-, hinc, hscal, -, -, -, -, -, -, -, hfs, -⟩ := X.hc
  obtain ⟨-, -, h3⟩ := hfs (SKSharp.Path.level z) hsupp.2.1
  have hz01 : z ∈ Icc (0:ℝ) 1 := by
    have hzJ := hsupp.1
    exact ⟨(P.J.start.trans hzJ.1).le,
      (hzJ.2.trans (P.J.interior.trans P.J.top.2)).le⟩
  have hlevel : ((SKSharp.Path.level z : Level) : ℝ) = z := level_coe hz01
  have hmean : |expectedSelfOverlap X.D (SKSharp.Path.level z) - z| ≤
      100 * SKSharp.LowerFork.width X.r j := by
    have hprof : atProfile X.D X.D.profile = X.D := by simp [atProfile]
    rw [← hprof]
    simpa [SKSharp.realMean, SKSharp.Path.level] using hm
  have hc0 : 0 ≤ incidentVariance X.D / scalarSpeed X.D := div_nonneg hinc.le hscal.le
  have hc1 : incidentVariance X.D / scalarSpeed X.D ≤ 1 := by
    rw [div_le_one hscal]
    have hf : 0 ≤ fieldSpeed X.D.β X.D.ρ := by
      unfold fieldSpeed
      exact mul_nonneg (sq_nonneg _) X.ht.1.le
    unfold scalarSpeed
    linarith
  rw [hlevel] at h3
  rw [h3, abs_mul, abs_of_nonneg hc0]
  exact (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans
    (by rw [one_mul]; exact hmean)

set_option maxHeartbeats 900000 in
public theorem CubicRow : SKSharp.Low.CubicRowStatement := by
  intro _hnorm hreg P B G
  let C₀ : ℕ := ⌈2048 * (P.A + 1)⌉₊
  let D : ℕ := C₀ + B + G + 64
  refine ⟨D, ?_⟩
  intro X hg hch hmom hsquare s hs
  let j : ℕ := s.length
  let r := X.r
  let h := SKSharp.LowerFork.shift r j
  let e : ℝ := 2 * h
  let k : ℕ := (row s).length
  let u : ℝ → Fin k → Level := X.past (row s)
  let q : ℝ → Level := X.mark (row s) false
  let t : ℝ → Level := X.mark (row s) true
  let lo : ℝ → Level := SKSharp.Path.level
  let hi : ℝ → Level := fun x => SKSharp.Path.level (x + e)
  let GG : ℝ → JointTest k X.D.N := fun x => testGt X (row s) x
  have hr := radius_pos_of X
  have hr1 : r ≤ 1 := SKSharp.radius_le (by have := X.hn; omega)
  have hη0 : 0 ≤ P.η := (Real.sqrt_nonneg _).trans hg.buf
  have hjd : j ≤ X.d := by dsimp [j]; omega
  have hdrow : depth (row s) ≤ X.d := by simp [depth, row]; omega
  have hk : k = j + 1 := by simp [k, j, row]
  have hrowlength : (row s).length = j + 1 := by simp [j, row]
  have hshift : 0 < h := by
    dsimp [h, r]
    unfold SKSharp.LowerFork.shift
    positivity
  have hshift0 : 0 ≤ h := hshift.le
  have hmono := shift_mono_of X hjd
  have hfitj : 2 * h ≤ P.η := by
    dsimp [h, r]
    exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans X.fit
  have hregion : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hdepth : depth (row s) = j := by simp [depth, row, j]
  have hqoff0 : X.offset (row s) false = SKSharp.LowerFork.shift X.r j := by
    cases s <;> simp [row, Sample.offset, j]
  have htoff0 : X.offset (row s) true = 2 * SKSharp.LowerFork.shift X.r j := by
    cases s <;> simp [row, Sample.offset, j]
  have hqoff : X.offset (row s) false = h := by simpa [h, r] using hqoff0
  have htoff : X.offset (row s) true = 2 * h := by simpa [h, r] using htoff0
  have hqeq (x : ℝ) : q x = SKSharp.LowerFork.translatedMark h x := by
    simp [q, Sample.mark, hqoff]
  have hteq (x : ℝ) : t x = SKSharp.LowerFork.translatedMark (2 * h) x := by
    simp [t, Sample.mark, htoff]
  have hmoments : ∀ x ∈ X.region, ∀ b : Bool,
      jointExpect X.D X.ht.1 (jointTree (u x, X.mark (row s) b x))
        (fun w => |X.test (row s) x w| ^ 21) ≤ Sides.price j D := by
    intro x hx b
    have hm := hmom.high (row s) (by simpa [hdepth] using hjd) b x hx 21 (by norm_num) (by norm_num)
    have hprice : Sides.price (depth (row s)) B ≤ Sides.price j D := by
      simp only [hdepth, Sides.price]
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.mul_le_mul_right ((j + 1) ^ 2) (by dsimp [D, C₀]; omega)
    exact hm.trans (by simpa [hdepth] using hprice)
  have hfinite : IsFiniteMeasure X.χ := hg.finite
  have hmass : X.χ.real univ ≤ 1 := hg.mass_le
  have hintTrue : Integrable (X.fresh (row s) true) X.χ := hreg P G X hg hch (row s) hdrow true
  have hintFalse : Integrable (X.fresh (row s) false) X.χ := hreg P G X hg hch (row s) hdrow false
  have hint : Integrable (History.increment (X.fresh (row s))) X.χ := by
    rw [History.increment]
    exact hintTrue.sub hintFalse
  have hcoeff : 2048 * (P.A + 1) ≤ (2:ℝ) ^ C₀ := by
    have hc : (C₀:ℝ) < (2:ℝ) ^ C₀ := by
      exact_mod_cast Nat.lt_two_pow_self
    have hceil : 2048 * (P.A + 1) ≤ (C₀:ℝ) := by
      exact Nat.le_ceil _
    linarith
  have hC32 : 32 ≤ D := by dsimp [D]; omega
  have hpowcost : 2048 * (P.A + 1) * (2:ℝ) ^ (32 * (j + 1) ^ 2) ≤
      (2:ℝ) ^ (D * (j + 1) ^ 2) := by
    let m : ℕ := (j + 1) ^ 2
    have hcD : C₀ + 32 ≤ D := by dsimp [D]; omega
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ (2:ℝ) ^ (32 * (j + 1) ^ 2) by positivity)
    rw [← pow_add] at hmul
    have hm : 1 ≤ m := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hC0 : C₀ + 32 * m ≤ (C₀ + 32) * m := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right C₀ hm) (32 * m)
    have hmulD := Nat.mul_le_mul_right m hcD
    have hexp : C₀ + 32 * (j + 1) ^ 2 ≤ D * (j + 1) ^ 2 := by
      dsimp [m] at hC0 hmulD ⊢
      exact hC0.trans hmulD
    exact hmul.trans (by
      apply pow_le_pow_right₀ (by norm_num)
      exact_mod_cast hexp)
  have hpriceG : (2:ℝ) ^ G ≤ Sides.price j D := by
    simp only [Sides.price]
    apply pow_le_pow_right₀ (by norm_num)
    have hGD : G ≤ D := by dsimp [D]; omega
    have hm : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact hGD.trans (Nat.le_mul_of_pos_right D hm)
  have hcost : e * (SKUpper.defect X.D + X.r ^ 3) ≤ Sides.price j D * X.r ^ 3 := by
    have hA : 0 ≤ P.A := P.hA.le
    have hb : 1 ≤ X.b := X.hb
    have hb3 : 1 ≤ X.b ^ 3 := one_le_pow₀ hb
    have hb6 : 1 ≤ (X.b ^ 3) ^ 2 := one_le_pow₀ hb3
    have hratio : (X.r / X.b ^ 3) ^ 2 ≤ X.r ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg X.r) hb6
    have hdef : SKUpper.defect X.D ≤ P.A * X.r ^ 2 := by
      exact X.small.trans (mul_le_mul_of_nonneg_left hratio hA)
    have hr3 : X.r ^ 3 ≤ X.r ^ 2 := by
      calc
        X.r ^ 3 = X.r * X.r ^ 2 := by ring
        _ ≤ 1 * X.r ^ 2 := mul_le_mul_of_nonneg_right (by simpa [r] using hr1) (sq_nonneg X.r)
        _ = X.r ^ 2 := by ring
    have hsmall : SKUpper.defect X.D + X.r ^ 3 ≤ (P.A + 1) * X.r ^ 2 := by
      nlinarith [hdef, hr3, P.hA.le]
    have heq : e = 2048 * X.r * (2:ℝ) ^ (32 * (j + 1) ^ 2) := by
      dsimp [e, h, r]
      unfold SKSharp.LowerFork.shift
      ring
    rw [heq]
    calc
      2048 * X.r * (2:ℝ) ^ (32 * (j + 1) ^ 2) *
          (SKUpper.defect X.D + X.r ^ 3)
        ≤ 2048 * X.r * (2:ℝ) ^ (32 * (j + 1) ^ 2) * ((P.A + 1) * X.r ^ 2) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (2048 * (P.A + 1) * (2:ℝ) ^ (32 * (j + 1) ^ 2)) * X.r ^ 3 := by ring
      _ ≤ (2:ℝ) ^ (D * (j + 1) ^ 2) * X.r ^ 3 :=
        mul_le_mul_of_nonneg_right hpowcost (by positivity)
      _ = Sides.price j D * X.r ^ 3 := by simp [Sides.price]
  have mu : Measurable u := by
    apply Measurable.of_eval
    intro i
    exact SKSharp.LowerFork.translatedMark_measurable (X.offsets (row s) i)
  have mq : Measurable q := by
    change Measurable (X.mark (row s) false)
    exact SKSharp.LowerFork.translatedMark_measurable (X.offset (row s) false)
  have mt : Measurable t := by
    change Measurable (X.mark (row s) true)
    exact SKSharp.LowerFork.translatedMark_measurable (X.offset (row s) true)
  have ml : Measurable lo := measurable_level
  have mh : Measurable hi := by
    exact measurable_level.comp (measurable_id.add_const e)
  have mg : ∀ w, Measurable (fun x => GG x w) := by
    intro w
    change Measurable (fun x => testGt X (row s) x w)
    exact testGt_measurable X (row s) hregion
      (hch.continuous (row s) (by simpa [hdepth] using hjd)) w
  have hignore : ∀ x, Heat.Sites.IgnoresMovingPair (GG x) (none, false) (none, true) := by
    intro x z z' hz
    by_cases hx : x ∈ X.region
    · simp [GG, testGt, hx]
      exact hch.ignore (row s) x z z' hz
    · simp [GG, testGt, hx]
  have hocc : ∀ p : Level, X.χ.real {x : ℝ | p ∈ Icc (lo x) (hi x)} ≤ e := by
    intro p
    have hae : {x : ℝ | p ∈ Icc (lo x) (hi x)} ≤ᵐ[X.χ]
        {x : ℝ | (p:ℝ) ∈ Icc x (x + 2 * h)} := by
      filter_upwards [ae_restrict_mem hregion] with x hx
      intro hp
      have hx01 := SKSharp.LowerFork.retainedRegion_unit hη0 hx
      have hright := hg.supp x hx (x + 2 * h)
        ⟨by linarith [hshift0], by nlinarith [hmono]⟩
      have hright01 : x + 2 * h ∈ Icc (0:ℝ) 1 := by
        exact ⟨(P.J.start.trans hright.1.1).le,
          (hright.1.2.trans (P.J.interior.trans P.J.top.2)).le⟩
      have hlo : ((lo x : Level) : ℝ) = x := level_coe hx01
      have hhi : ((hi x : Level) : ℝ) = x + 2 * h := by
        change ((SKSharp.Path.level (x + e) : Level) : ℝ) = _
        rw [level_coe hright01]
      have hp1 : (lo x : ℝ) ≤ (p:ℝ) := Subtype.coe_le_coe.mpr hp.1
      have hp2 : (p:ℝ) ≤ (hi x : ℝ) := Subtype.coe_le_coe.mpr hp.2
      rw [hlo] at hp1
      rw [hhi] at hp2
      exact ⟨hp1, hp2⟩
    have hshiftocc := hsquare.shift (2 * h) (p:ℝ) (by positivity)
    have hmeasure := measure_mono_ae hae
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hmeasure
    change (X.χ {x : ℝ | p ∈ Icc (lo x) (hi x)}).toReal ≤ e
    simpa [e] using hreal.trans hshiftocc
  have hIcc : ∀ x ∈ X.region, (∀ i : Fin k, u x i ∈ Icc (lo x) (hi x)) := by
    intro x hx i
    have hStages := (hch.stages (row s) (by simpa [hdepth] using hjd)).1 i
    have hOff0 : 0 ≤ X.offsets (row s) i := by
      rcases hStages with hzero | ⟨m, hm, hu, hW⟩
      · exact hzero.1.symm.le
      · exact hu.1
    have hGap := (hch.gap (row s) (by simpa [hdepth] using hjd)).2 i
    have hOffhi : X.offsets (row s) i ≤ h := by
      rw [hqoff] at hGap
      dsimp [h]
      linarith [hGap, hr.le]
    have hlo : lo x ≤ u x i := by
      change SKSharp.Path.level x ≤ SKSharp.LowerFork.translatedMark (X.offsets (row s) i) x
      exact SKSharp.Path.level_mono (by linarith)
    have hhi : u x i ≤ hi x := by
      change SKSharp.LowerFork.translatedMark (X.offsets (row s) i) x ≤
        SKSharp.Path.level (x + e)
      apply SKSharp.Path.level_mono
      dsimp [e]
      linarith
    exact ⟨hlo, hhi⟩
  have hvalid : ∀ᵐ x ∂X.χ,
      q x ≤ t x ∧ t x ∈ Icc (lo x) (hi x) ∧ q x ∈ Icc (lo x) (hi x) ∧
      (∀ i : Fin k, u x i ∈ Icc (lo x) (hi x)) ∧
      X.cubicStep (q x) (t x) (Sides.price j D * e) ∧
      ∀ p ∈ ({q x, t x} : Set Level),
        (u x, p) ∈ jointDomain X.D k (· < ·) ∧
        jointExpect X.D X.ht.1 (jointTree (u x, p)) (fun w => |GG x w| ^ 21) ≤ Sides.price j D := by
    filter_upwards [ae_restrict_mem hregion] with x hx
    have hx01 := SKSharp.LowerFork.retainedRegion_unit hη0 hx
    have hend1 := hg.supp x hx (x + h) ⟨by linarith [hshift0], by nlinarith [hmono]⟩
    have hend2 := hg.supp x hx (x + 2 * h) ⟨by linarith [hshift0], by nlinarith [hmono]⟩
    have hq01 : x + h ∈ Icc (0:ℝ) 1 :=
      ⟨(P.J.start.trans hend1.1.1).le,
        (hend1.1.2.trans (P.J.interior.trans P.J.top.2)).le⟩
    have ht01 : x + 2 * h ∈ Icc (0:ℝ) 1 :=
      ⟨(P.J.start.trans hend2.1.1).le,
        (hend2.1.2.trans (P.J.interior.trans P.J.top.2)).le⟩
    have hqcoe : (q x : ℝ) = x + h := by rw [hqeq]; exact SKSharp.LowerFork.translatedMark_val hq01
    have htcoe : (t x : ℝ) = x + 2 * h := by rw [hteq]; exact SKSharp.LowerFork.translatedMark_val ht01
    have hqt : q x ≤ t x := Subtype.coe_le_coe.mp (by rw [hqcoe, htcoe]; linarith)
    have hqlo : lo x ≤ q x := by
      rw [hqeq x]
      change SKSharp.Path.level x ≤ SKSharp.Path.level (x + h)
      exact SKSharp.Path.level_mono (by linarith [hshift0])
    have hqhi : q x ≤ hi x := by
      rw [hqeq x]
      change SKSharp.Path.level (x + h) ≤ SKSharp.Path.level (x + e)
      exact SKSharp.Path.level_mono (by dsimp [e]; linarith [hshift0])
    have htlo : lo x ≤ t x := by
      rw [hteq x]
      change SKSharp.Path.level x ≤ SKSharp.Path.level (x + 2 * h)
      exact SKSharp.Path.level_mono (by linarith [hshift0])
    have hthi : t x ≤ hi x := by
      rw [hteq x]
      change SKSharp.Path.level (x + 2 * h) ≤ SKSharp.Path.level (x + e)
      rw [show e = 2 * h by rfl]
    have hqJ : P.J.a < (q x : ℝ) := by rw [hqcoe]; exact hend1.1.1
    have htJ : (t x : ℝ) < P.J.c := by rw [htcoe]; exact hend2.1.2
    have hF : ∀ y : ℝ, P.J.a ≤ y → y ≤ P.J.c →
        (freeMeasure X.D).real {w : Level | (w:ℝ) ≤ y} = cdf X.D y - X.D.s := by
      intro y hy1 hy2
      have hs01 : X.D.s ∈ Icc (0:ℝ) 1 :=
        ⟨X.D.floorRange.1.le, by linarith [X.D.floorRange.2]⟩
      exact QuantitativeFollowup.parisiFreeMeasure_real_cdf X.D.profile.val X.D.s y hs01
        X.D.profile.property ⟨by linarith [P.J.start, hy1], by linarith [hy2, P.J.interior, P.J.top.2]⟩
    have hden : ∀ a b : ℝ, P.J.a ≤ a → a ≤ b → b ≤ P.J.c →
        cdf X.D b - cdf X.D a ≤ 2 ^ G * (b - a) :=
      fun a b ha hab hb => hg.density a b ha hab hb
    have hfinν : IsFiniteMeasure (freeMeasure X.D) :=
      QuantitativeFollowup.parisiFreeMeasure_finite X.D.profile.val X.D.s
    have hLip := lip_step (freeMeasure X.D) X.D.s (2 ^ G) P.J.a P.J.c
      (fun y => cdf X.D y) (by positivity) hF hden (q x) (t x) hqt
      (by exact hqJ) (by exact htJ.le)
    have hwidth : (t x : ℝ) - (q x : ℝ) = h := by rw [htcoe, hqcoe]; ring
    have hpowG : (2:ℝ)^G ≤ Sides.price j D := hpriceG
    have hBig : (2:ℝ)^G * ((t x:ℝ) - (q x:ℝ)) ≤ Sides.price j D * e := by
      rw [hwidth, show e = 2*h by rfl]
      have h1 := mul_le_mul_of_nonneg_right hpowG hshift0
      have h2 : Sides.price j D * h ≤ Sides.price j D * (2 * h) :=
        mul_le_mul_of_nonneg_left (by linarith [hshift0]) (Sides.price_pos j D).le
      exact h1.trans (by simpa using h2)
    have hqphys : x + h ∈ Icc x (x + 2 * SKSharp.LowerFork.shift X.r j) := by
      constructor <;> dsimp [h, r] <;> linarith [hshift0]
    have htphys : x + 2 * h ∈ Icc x (x + 2 * SKSharp.LowerFork.shift X.r j) := by
      constructor <;> dsimp [h, r] <;> linarith [hshift0]
    have hclock1 := mean_gap_window hg j hjd hx hqphys
    have hclock2 := mean_gap_window hg j hjd hx htphys
    have hQ : X.Q.levelClock = varianceMap X.D :=
      SKSharp.Heat.CompactRow.ofTrial_levelClock X.D (show 0 < X.n - 1 by have := X.hn; omega)
        X.ht X.hc
    have hqgap : |(varianceMap X.D (q x) : ℝ) - (x + h)| ≤ 100 *
        SKSharp.LowerFork.width X.r j := by
      rw [hqeq x]
      change |(varianceMap X.D (SKSharp.Path.level (x+h)) : ℝ) - (x+h)| ≤ _
      exact hclock1
    have htgap : |(varianceMap X.D (t x) : ℝ) - (x + 2 * h)| ≤ 100 *
        SKSharp.LowerFork.width X.r j := by
      rw [hteq x]
      change |(varianceMap X.D (SKSharp.Path.level (x+2*h)) : ℝ) - (x+2*h)| ≤ _
      exact hclock2
    have hclock : |(X.Q.levelClock (t x):ℝ) - X.Q.levelClock (q x)| ≤
        2 * h + 200 * SKSharp.LowerFork.width X.r j := by
      rw [congrFun hQ (t x), congrFun hQ (q x)]
      have h1 := abs_le.mp htgap
      have h2 := abs_le.mp hqgap
      have h : (varianceMap X.D (t x):ℝ) - (varianceMap X.D (q x):ℝ) =
          ((varianceMap X.D (t x):ℝ) - (x+2*h)) + h + ((x+h) - (varianceMap X.D (q x):ℝ)) := by ring
      rw [h]
      apply abs_le.mpr
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h200 : 200 * SKSharp.LowerFork.width X.r j ≤ h := by
      have ha : (1:ℝ) ≤ (2:ℝ) ^ (16 * (j + 1) ^ 2) := one_le_pow₀ (by norm_num)
      have hxpow : (2:ℝ) ^ (32 * (j + 1) ^ 2) = ((2:ℝ) ^ (16 * (j + 1) ^ 2)) ^ 2 := by
        rw [← pow_mul]
        congr 1
        omega
      dsimp [h]
      unfold SKSharp.LowerFork.shift SKSharp.LowerFork.width
      rw [hxpow]
      have hfac : (200:ℝ) * (2:ℝ) ^ (16 * (j + 1) ^ 2) ≤
          1024 * ((2:ℝ) ^ (16 * (j + 1) ^ 2)) ^ 2 := by nlinarith [ha]
      calc
        200 * (X.r * (2:ℝ) ^ (16 * (j + 1) ^ 2)) =
            X.r * (200 * (2:ℝ) ^ (16 * (j + 1) ^ 2)) := by ring
        _ ≤ X.r * (1024 * ((2:ℝ) ^ (16 * (j + 1) ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac hr.le
        _ = 1024 * X.r * ((2:ℝ) ^ (16 * (j + 1) ^ 2)) ^ 2 := by ring
    have hClockBound : 2 * h + 200 * SKSharp.LowerFork.width X.r j ≤ Sides.price j D * e := by
      have hp2 : (2:ℝ) ≤ Sides.price j D := by
        have hDpos : 1 ≤ D := by dsimp [D]; omega
        have hmpos : 0 < (j + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hexp : 1 ≤ D * (j + 1) ^ 2 := by
          exact hDpos.trans (Nat.le_mul_of_pos_right D hmpos)
        unfold Sides.price
        calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ (2:ℝ) ^ (D * (j + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
      rw [show e = 2*h by rfl]
      have h3h : 3*h ≤ Sides.price j D * (2*h) := by
        have hprod := mul_nonneg (sub_nonneg.mpr hp2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hshift0)
        nlinarith
      nlinarith [h200, h3h]
    have hstep : X.cubicStep (q x) (t x) (Sides.price j D * e) := by
      unfold Sample.cubicStep
      refine ⟨?_, ?_, ?_⟩
      · change |(X.D.s + (freeMeasure X.D).real (Iio (q x))) -
          (X.D.s + (freeMeasure X.D).real (Iio (t x)))| ≤ _
        rw [abs_sub_comm, abs_of_nonneg hLip.1]
        exact le_trans (hLip.2.1.trans (by rw [hwidth])) hBig
      · change |(X.D.s + (freeMeasure X.D).real (Iic (q x))) -
          (X.D.s + (freeMeasure X.D).real (Iic (t x)))| ≤ _
        rw [abs_sub_comm, abs_of_nonneg hLip.2.2.1]
        exact le_trans (hLip.2.2.2.trans (by rw [hwidth])) hBig
      · exact hclock.trans hClockBound
    refine ⟨hqt, ⟨htlo, hthi⟩, ⟨hqlo, hqhi⟩, hIcc x hx, hstep, ?_⟩
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · have hstrict := hch.strict (row s) (by simpa [hdepth] using hjd) false x hx
        have hM := hmoments x hx false
        have hGG : GG x = X.test (row s) x := by
          funext w
          simp [GG, testGt, hx]
        refine ⟨?_, ?_⟩
        · simpa [u, q, Sample.times, hqoff] using hstrict
        · simpa [GG, testGt, hx, u, q, Sample.mark] using hM
      · have hstrict := hch.strict (row s) (by simpa [hdepth] using hjd) true x hx
        have hM := hmoments x hx true
        refine ⟨?_, ?_⟩
        · simpa [u, t, Sample.times, htoff] using hstrict
        · simpa [GG, testGt, hx, u, t, Sample.mark] using hM
  have hvalue : ∀ᵐ x ∂X.χ,
      |History.increment (X.fresh (row s)) x| =
        |Cavity.poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha / 2) ^ A.card *
          (X.cubicRun (none, false) (none, true) (GG x) A (jointTree (u x, t x)) -
            X.cubicRun (none, false) (none, true) (GG x) A (jointTree (u x, q x)))) /
          (Nat.factorial 3 : ℝ)| := by
    filter_upwards [ae_restrict_mem hregion] with x hx
    have hGG : GG x = X.test (row s) x := by
      funext w
      simp [GG, testGt, hx]
    let PA (b : Bool) : ℝ := Cavity.poolAverage (Finset.range 4) 3 (fun A =>
      (X.Q.alpha / 2) ^ A.card * X.cubicRun (none, false) (none, true) (GG x) A
        (jointTree (u x, X.mark (row s) b x)))
    have hfresh (b : Bool) : X.fresh (row s) b x = PA b / (Nat.factorial 3 : ℝ) := by
      unfold Sample.fresh Sample.times PA Sample.cubicRun
      rw [hGG]
      rfl
    have hpa : Cavity.poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha / 2) ^ A.card *
        (X.cubicRun (none, false) (none, true) (GG x) A (jointTree (u x, t x)) -
          X.cubicRun (none, false) (none, true) (GG x) A (jointTree (u x, q x)))) =
        PA true - PA false := by
      unfold PA
      rw [← pa_sub]
      congr 1
      funext A
      simp [q, t, Sample.mark]
      ring
    rw [History.increment]
    change |X.fresh (row s) true x - X.fresh (row s) false x| = _
    rw [hfresh true, hfresh false, hpa]
    congr 1
    ring
  refine ⟨k, ?_, hfinite, hmass, hint, e, hcost, u, q, t, lo, hi, GG,
    mu, mq, mt, ml, mh, mg, hignore, hocc, hvalid, hvalue⟩
  · rw [hk]

end

end SKSharp.Lower.Proofs
