module
public import SX.Short.Statements.OrderedCurrent

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

set_option maxHeartbeats 1000000

namespace SKSharp.Short.Proofs

private theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

private theorem abs_mul_le_of {a y C : ℝ} (_hC : 0 ≤ C) (ha : |a| ≤ 1) (hy : |y| ≤ C) :
    |a * y| ≤ C := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg y]

private theorem sq_sub_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

private theorem sq_sub_two_mul_le (a b : ℝ) : (a - 2 * b) ^ 2 ≤ 2 * a ^ 2 + 8 * b ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * b)]

private theorem sq_abs_le_four {x : ℝ} (h : |x| ≤ 2) : |x| ^ 2 ≤ 4 := by
  nlinarith [abs_nonneg x]

private theorem abs_mul_le_mul {a y A B : ℝ} (ha : |a| ≤ A) (hy : |y| ≤ B) (hA : 0 ≤ A) :
    |a * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hy (abs_nonneg _) hA

private theorem max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private theorem abs_max_zero_le_one {x : ℝ} (h : |x| ≤ 1) : |max x 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans h) zero_le_one

private theorem abs_max_neg_zero_le_one {x : ℝ} (h : |x| ≤ 1) : |max (-x) 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((neg_le_abs _).trans h) zero_le_one

private theorem measurable_Y_section {D : SKUpper.Trial} (ω : SKSharp.Path.Point D) :
    Measurable (fun q => SKSharp.Path.Y D q ω) :=
  Measurable.of_uncurry_right (SKSharp.Path.Y_meas D)

private theorem measurable_xi_section {D : SKUpper.Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (ω : SKSharp.Path.Point D) : Measurable (fun q => SKSharp.Path.xi D q ω) :=
  Measurable.of_uncurry_right (SKSharp.Moving.xi_meas hN ht)

private theorem memLp_avg {D : SKUpper.Trial} {μ : Measure SKUpper.Level} [IsFiniteMeasure μ]
    {F : SKUpper.Level → SKSharp.Path.Point D → ℝ} (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : ∀ q ω, |F q ω| ≤ C) :
    MemLp (fun ω => ∫ q, F q ω ∂μ) ⊤ (SKSharp.Path.law D) :=
  SKSharp.Delay.average_bounded (SKSharp.Path.joint_bound (χ := μ) measurable_id hF hC)

private theorem sq_integrable_of_top {D : SKUpper.Trial} {f : SKSharp.Path.Point D → ℝ}
    (h : MemLp f ⊤ (SKSharp.Path.law D)) : Integrable (fun ω => f ω ^ 2) (SKSharp.Path.law D) :=
  (h.mono_exponent le_top).integrable_sq

private theorem sqrt_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Integrable f ν) (h0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) ν := by
  refine Integrable.mono' (hf.add (integrable_const 1))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  show Real.sqrt (f x) ≤ f x + 1
  nlinarith [Real.sq_sqrt (h0 x), Real.sqrt_nonneg (f x), sq_nonneg (Real.sqrt (f x) - 1 / 2)]

private theorem long_le_thermal {D : SKUpper.Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : SKUpper.Level) :
    2 * SKSharp.Moving.longitudinal D p ≤ SKUpper.physicalThermalSquare D p := by
  have h1 := (SKSharp.native.thermal.1 D hN ht).2 p
  have h2 := (SKSharp.Thermal.traceChain D hN ht p).2.1
  have h3 : SKSharp.Moving.longitudinal D p = SKUpper.longitudinal D p :=
    SKSharp.Thermal.longitudinal_eq_native D p
  linarith

private theorem yWeighted {D : SKUpper.Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {μ : Measure SKUpper.Level} [IsFiniteMeasure μ] (hμ : μ ≤ SKUpper.freeMeasure D)
    {g : SKUpper.Level → ℝ} (hg : Measurable g) (hgb : ∀ z, |g z| ≤ 1) :
    ∫ ω, (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ^ 2 ∂SKSharp.Path.law D ≤
      32 * ∫ q, SKSharp.Moving.meanEnergy D q ∂μ := by
  obtain ⟨μp, hμp⟩ : ∃ m : Measure SKUpper.Level,
      m = μ.withDensity (fun q => ENNReal.ofReal (max (g q) 0)) := ⟨_, rfl⟩
  obtain ⟨μm, hμm⟩ : ∃ m : Measure SKUpper.Level,
      m = μ.withDensity (fun q => ENNReal.ofReal (max (-g q) 0)) := ⟨_, rfl⟩
  have hgp : Measurable (fun q => ENNReal.ofReal (max (g q) 0)) :=
    (hg.max measurable_const).ennreal_ofReal
  have hgm : Measurable (fun q => ENNReal.ofReal (max (-g q) 0)) :=
    (hg.neg.max measurable_const).ennreal_ofReal
  have hp1 : ∀ q, ENNReal.ofReal (max (g q) 0) ≤ 1 := fun q =>
    ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans (abs_max_zero_le_one (hgb q)))
  have hm1 : ∀ q, ENNReal.ofReal (max (-g q) 0) ≤ 1 := fun q =>
    ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans (abs_max_neg_zero_le_one (hgb q)))
  have hpL : μp ≤ μ := by
    rw [hμp]; exact (withDensity_mono (Eventually.of_forall hp1)).trans_eq withDensity_one
  have hmL : μm ≤ μ := by
    rw [hμm]; exact (withDensity_mono (Eventually.of_forall hm1)).trans_eq withDensity_one
  have : IsFiniteMeasure μp := isFiniteMeasure_of_le μ hpL
  have : IsFiniteMeasure μm := isFiniteMeasure_of_le μ hmL
  have hpD : μp ≤ SKUpper.freeMeasure D := hpL.trans hμ
  have hmD : μm ≤ SKUpper.freeMeasure D := hmL.trans hμ
  have hτp : ∀ q, (ENNReal.ofReal (max (g q) 0)).toReal = max (g q) 0 :=
    fun q => ENNReal.toReal_ofReal (le_max_right _ _)
  have hτm : ∀ q, (ENNReal.ofReal (max (-g q) 0)).toReal = max (-g q) 0 :=
    fun q => ENNReal.toReal_ofReal (le_max_right _ _)
  have hwp : ∀ ω, (∫ q, SKSharp.Path.Y D q ω ∂μp) =
      ∫ q, max (g q) 0 * SKSharp.Path.Y D q ω ∂μ := by
    intro ω
    rw [hμp, integral_withDensity_eq_integral_toReal_smul hgp
      (Eventually.of_forall fun q => (hp1 q).trans_lt ENNReal.one_lt_top)]
    simp only [hτp, smul_eq_mul]
  have hwm : ∀ ω, (∫ q, SKSharp.Path.Y D q ω ∂μm) =
      ∫ q, max (-g q) 0 * SKSharp.Path.Y D q ω ∂μ := by
    intro ω
    rw [hμm, integral_withDensity_eq_integral_toReal_smul hgm
      (Eventually.of_forall fun q => (hm1 q).trans_lt ENNReal.one_lt_top)]
    simp only [hτm, smul_eq_mul]
  have hintP : ∀ ω, Integrable (fun q => max (g q) 0 * SKSharp.Path.Y D q ω) μ := fun ω =>
    integrable_of_bdd ((hg.max measurable_const).mul (measurable_Y_section ω)) (C := 4)
      (fun q => abs_mul_le_of (by norm_num) (abs_max_zero_le_one (hgb q))
        (SKSharp.Path.Y_bound D q ω))
  have hintM : ∀ ω, Integrable (fun q => max (-g q) 0 * SKSharp.Path.Y D q ω) μ := fun ω =>
    integrable_of_bdd ((hg.neg.max measurable_const).mul (measurable_Y_section ω)) (C := 4)
      (fun q => abs_mul_le_of (by norm_num) (abs_max_neg_zero_le_one (hgb q))
        (SKSharp.Path.Y_bound D q ω))
  have hsplit : ∀ ω, (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) =
      (∫ q, SKSharp.Path.Y D q ω ∂μp) - ∫ q, SKSharp.Path.Y D q ω ∂μm := by
    intro ω
    rw [hwp ω, hwm ω, ← integral_sub (hintP ω) (hintM ω)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show g q * SKSharp.Path.Y D q ω =
      max (g q) 0 * SKSharp.Path.Y D q ω - max (-g q) 0 * SKSharp.Path.Y D q ω
    rw [← sub_mul, max_sub_max_neg]
  have hYp : MemLp (fun ω => ∫ q, SKSharp.Path.Y D q ω ∂μp) ⊤ (SKSharp.Path.law D) :=
    memLp_avg (F := SKSharp.Path.Y D) (SKSharp.Path.Y_meas D) (SKSharp.Path.Y_bound D)
  have hYm : MemLp (fun ω => ∫ q, SKSharp.Path.Y D q ω ∂μm) ⊤ (SKSharp.Path.law D) :=
    memLp_avg (F := SKSharp.Path.Y D) (SKSharp.Path.Y_meas D) (SKSharp.Path.Y_bound D)
  have hYg : MemLp (fun ω => ∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ⊤ (SKSharp.Path.law D) :=
    memLp_avg (F := fun q ω => g q * SKSharp.Path.Y D q ω)
      ((hg.comp measurable_fst).mul (SKSharp.Path.Y_meas D))
      (fun q ω => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.Y_bound D q ω))
  have hsq : ∀ ω, (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ^ 2 ≤
      2 * ((∫ q, SKSharp.Path.Y D q ω ∂μp) ^ 2 + (∫ q, SKSharp.Path.Y D q ω ∂μm) ^ 2) := by
    intro ω
    rw [hsplit ω]
    exact sq_sub_le _ _
  have hA2 := sq_integrable_of_top hYp
  have hB2 := sq_integrable_of_top hYm
  have hAB : Integrable (fun ω => (∫ q, SKSharp.Path.Y D q ω ∂μp) ^ 2 +
      (∫ q, SKSharp.Path.Y D q ω ∂μm) ^ 2) (SKSharp.Path.law D) := hA2.add hB2
  have hint : ∫ ω, (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ^ 2 ∂SKSharp.Path.law D ≤
      ∫ ω, 2 * ((∫ q, SKSharp.Path.Y D q ω ∂μp) ^ 2 +
        (∫ q, SKSharp.Path.Y D q ω ∂μm) ^ 2) ∂SKSharp.Path.law D :=
    integral_mono (sq_integrable_of_top hYg) (hAB.const_mul 2) (fun ω => hsq ω)
  rw [integral_const_mul, integral_add hA2 hB2] at hint
  have hXp2 := SKSharp.Moving.signed_square hN ht hpD
  have hXm2 := SKSharp.Moving.signed_square hN ht hmD
  have hEp : ∫ q, SKSharp.Moving.meanEnergy D q ∂μp ≤ ∫ q, SKSharp.Moving.meanEnergy D q ∂μ :=
    integral_mono_measure hpL (Eventually.of_forall fun q => SKSharp.Moving.energy_nonneg D q)
      (SKSharp.Moving.energy_integrable D μ)
  have hEm : ∫ q, SKSharp.Moving.meanEnergy D q ∂μm ≤ ∫ q, SKSharp.Moving.meanEnergy D q ∂μ :=
    integral_mono_measure hmL (Eventually.of_forall fun q => SKSharp.Moving.energy_nonneg D q)
      (SKSharp.Moving.energy_integrable D μ)
  linarith only [hint, hXp2, hXm2, hEp, hEm]

private theorem xiWeighted {D : SKUpper.Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {μ : Measure SKUpper.Level} [IsFiniteMeasure μ] (hμ : μ ≤ SKUpper.freeMeasure D)
    {g : SKUpper.Level → ℝ} (hg : Measurable g) (hgb : ∀ z, |g z| ≤ 1)
    (hL : Integrable (fun z => Real.sqrt (SKSharp.Moving.longitudinal D z)) μ) :
    ∫ ω, (∫ q, g q * SKSharp.Path.xi D q ω ∂μ) ^ 2 ∂SKSharp.Path.law D ≤
      (∫ q, Real.sqrt (SKSharp.Moving.longitudinal D q) ∂μ) ^ 2 := by
  have hxi : Measurable (Function.uncurry (SKSharp.Path.xi D)) :=
    SKSharp.Moving.xi_meas hN ht
  have hJm : Measurable (fun p : SKUpper.Level × SKSharp.Path.Point D =>
      g p.1 * SKSharp.Path.xi D p.1 p.2) := (hg.comp measurable_fst).mul hxi
  obtain ⟨F, hF⟩ : ∃ F : SKSharp.Path.Point D → ℝ,
      ∀ ω, F ω = ∫ q, g q * SKSharp.Path.xi D q ω ∂μ := ⟨_, fun ω => rfl⟩
  have hFe : F = fun ω => ∫ q, g q * SKSharp.Path.xi D q ω ∂μ := funext hF
  have hFm : Measurable F := by
    rw [hFe]
    exact hJm.stronglyMeasurable.integral_prod_left'.measurable
  have hFb : ∀ ω, |F ω| ≤ 2 := by
    intro ω
    rw [hF ω]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 2)
      (f := fun q => g q * SKSharp.Path.xi D q ω) (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.xi_bound D q ω))
    rw [Real.norm_eq_abs] at h
    have hm1 : μ.real Set.univ ≤ 1 := SKSharp.Moving.subprob hμ
    exact h.trans (by linarith only [hm1])
  have hFmem : MemLp F ⊤ (SKSharp.Path.law D) := by
    rw [hFe]
    exact memLp_avg (F := fun q ω => g q * SKSharp.Path.xi D q ω) hJm
      (fun q ω => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.xi_bound D q ω))
  have hFsq : Integrable (fun ω => F ω ^ 2) (SKSharp.Path.law D) := sq_integrable_of_top hFmem
  have hgoal : ∫ ω, (∫ q, g q * SKSharp.Path.xi D q ω ∂μ) ^ 2 ∂SKSharp.Path.law D
      = ∫ ω, F ω ^ 2 ∂SKSharp.Path.law D :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [hF ω])
  rw [hgoal]

  have hcs : ∀ q, |∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D| ≤
      Real.sqrt (SKSharp.Moving.longitudinal D q) *
        Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) := by
    intro q
    have hxq : Measurable (fun ω => SKSharp.Path.xi D q ω) :=
      Measurable.of_uncurry_left hxi
    have hA : Integrable (fun ω => SKSharp.Path.xi D q ω ^ 2) (SKSharp.Path.law D) :=
      integrable_of_bdd (hxq.pow_const 2) (C := 4) (fun ω => by
        rw [abs_pow]
        exact sq_abs_le_four (SKSharp.Path.xi_bound D q ω))
    have hint := SKSharp.Energy.integral_abs_le_sqrt_mul (μ := SKSharp.Path.law D)
      (f := fun ω => SKSharp.Path.xi D q ω * F ω) (A := fun ω => SKSharp.Path.xi D q ω ^ 2)
      (B := fun ω => F ω ^ 2) hA hFsq (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall fun ω => le_of_eq (by simp [Real.sqrt_sq_eq_abs, abs_mul]))
    have hxlong : ∫ ω, SKSharp.Path.xi D q ω ^ 2 ∂SKSharp.Path.law D =
        SKSharp.Moving.longitudinal D q := rfl
    calc |∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D|
        ≤ ∫ ω, |SKSharp.Path.xi D q ω * F ω| ∂SKSharp.Path.law D := abs_integral_le_integral_abs
      _ ≤ Real.sqrt (∫ ω, SKSharp.Path.xi D q ω ^ 2 ∂SKSharp.Path.law D) *
            Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) := hint
      _ = Real.sqrt (SKSharp.Moving.longitudinal D q) *
            Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) := by rw [hxlong]

  have hint2 : Integrable (fun p : SKSharp.Path.Point D × SKUpper.Level =>
      g p.2 * SKSharp.Path.xi D p.2 p.1 * F p.1) ((SKSharp.Path.law D).prod μ) := by
    refine integrable_of_bdd ?_ (C := 2 * 2) ?_
    · exact ((hg.comp measurable_snd).mul (hxi.comp measurable_swap)).mul
        (hFm.comp measurable_fst)
    · intro p
      exact abs_mul_le_mul
        (abs_mul_le_of (by norm_num) (hgb p.2) (SKSharp.Path.xi_bound D p.2 p.1))
        (hFb p.1) (by norm_num)
  have hdual : ∫ ω, F ω ^ 2 ∂SKSharp.Path.law D =
      ∫ q, g q * (∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D) ∂μ := by
    calc ∫ ω, F ω ^ 2 ∂SKSharp.Path.law D
        = ∫ ω, ∫ q, g q * SKSharp.Path.xi D q ω * F ω ∂μ ∂SKSharp.Path.law D := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          show F ω ^ 2 = ∫ q, g q * SKSharp.Path.xi D q ω * F ω ∂μ
          rw [integral_mul_const, ← hF ω]
          ring
      _ = ∫ q, ∫ ω, g q * SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D ∂μ :=
          integral_integral_swap (f := fun ω q => g q * SKSharp.Path.xi D q ω * F ω) hint2
      _ = ∫ q, g q * (∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          show (∫ ω, g q * SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D) =
            g q * ∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have hc_meas : Measurable (fun q => ∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D) := by
    have hm : Measurable (fun p : SKUpper.Level × SKSharp.Path.Point D =>
        SKSharp.Path.xi D p.1 p.2 * F p.2) := hxi.mul (hFm.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hS : ∫ q, g q * (∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D) ∂μ ≤
      (∫ q, Real.sqrt (SKSharp.Moving.longitudinal D q) ∂μ) *
        Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) := by
    rw [← integral_mul_const]
    have hSint : Integrable (fun q => Real.sqrt (SKSharp.Moving.longitudinal D q) *
        Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D)) μ := hL.mul_const _
    refine integral_mono ?_ hSint (fun q => ?_)
    · refine Integrable.mono' (hL.mul_const (Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D)))
        ((hg.mul hc_meas).aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |g q| * |∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D|
          ≤ 1 * |∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D| :=
            mul_le_mul_of_nonneg_right (hgb q) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hcs q
    · calc g q * (∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D)
          ≤ |g q * (∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D)| := le_abs_self _
        _ = |g q| * |∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D| := abs_mul _ _
        _ ≤ 1 * |∫ ω, SKSharp.Path.xi D q ω * F ω ∂SKSharp.Path.law D| :=
            mul_le_mul_of_nonneg_right (hgb q) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hcs q
  have hB0 : 0 ≤ ∫ ω, F ω ^ 2 ∂SKSharp.Path.law D := integral_nonneg fun ω => sq_nonneg _
  have hS0 : 0 ≤ ∫ q, Real.sqrt (SKSharp.Moving.longitudinal D q) ∂μ :=
    integral_nonneg fun q => Real.sqrt_nonneg _
  have hmain := (le_of_eq hdual).trans hS
  have hsqrtB : Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) ^ 2 =
      ∫ ω, F ω ^ 2 ∂SKSharp.Path.law D := Real.sq_sqrt hB0
  have ha0 := Real.sqrt_nonneg (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D)
  have hle : Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) ≤
      ∫ q, Real.sqrt (SKSharp.Moving.longitudinal D q) ∂μ := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    have h2 : (∫ q, Real.sqrt (SKSharp.Moving.longitudinal D q) ∂μ) *
        Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) <
        Real.sqrt (∫ ω, F ω ^ 2 ∂SKSharp.Path.law D) ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right hcon' (lt_of_le_of_lt hS0 hcon')
    linarith only [h2, hmain, hsqrtB]
  rw [← hsqrtB, sq, sq]
  exact mul_le_mul hle hle ha0 hS0

private theorem weightedBound {D : SKUpper.Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {μ : Measure SKUpper.Level} [IsFiniteMeasure μ] (hμ : μ ≤ SKUpper.freeMeasure D)
    {g : SKUpper.Level → ℝ} (hg : Measurable g) (hgb : ∀ z, |g z| ≤ 1)
    (hL : Integrable (fun z => Real.sqrt (SKSharp.Moving.longitudinal D z)) μ) :
    MemLp (fun ω => ∫ q, g q * SKSharp.Moving.fluctuation D q ω ∂μ) ⊤ (SKSharp.Path.law D) ∧
    ∫ ω, (∫ q, g q * SKSharp.Moving.fluctuation D q ω ∂μ) ^ 2 ∂SKSharp.Path.law D ≤
      2 * (32 * ∫ q, SKSharp.Moving.meanEnergy D q ∂μ) +
        8 * (∫ q, Real.sqrt (SKSharp.Moving.longitudinal D q) ∂μ) ^ 2 := by
  have hYg := yWeighted hN ht hμ hg hgb
  have hXg := xiWeighted hN ht hμ hg hgb hL
  have hFm : Measurable (Function.uncurry (fun q ω => g q * SKSharp.Moving.fluctuation D q ω)) :=
    (hg.comp measurable_fst).mul (SKSharp.Moving.fluctuation_meas hN ht)
  have hFmem : MemLp (fun ω => ∫ q, g q * SKSharp.Moving.fluctuation D q ω ∂μ) ⊤
      (SKSharp.Path.law D) :=
    memLp_avg (F := fun q ω => g q * SKSharp.Moving.fluctuation D q ω) hFm
      (fun q ω => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Moving.fluctuation_bound D q ω))
  have hYm : MemLp (fun ω => ∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ⊤ (SKSharp.Path.law D) :=
    memLp_avg (F := fun q ω => g q * SKSharp.Path.Y D q ω)
      ((hg.comp measurable_fst).mul (SKSharp.Path.Y_meas D))
      (fun q ω => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.Y_bound D q ω))
  have hXm : MemLp (fun ω => ∫ q, g q * SKSharp.Path.xi D q ω ∂μ) ⊤ (SKSharp.Path.law D) :=
    memLp_avg (F := fun q ω => g q * SKSharp.Path.xi D q ω)
      ((hg.comp measurable_fst).mul (SKSharp.Moving.xi_meas hN ht))
      (fun q ω => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.xi_bound D q ω))
  refine ⟨hFmem, ?_⟩
  have hFeq : ∀ ω, (∫ q, g q * SKSharp.Moving.fluctuation D q ω ∂μ) =
      (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) - 2 * ∫ q, g q * SKSharp.Path.xi D q ω ∂μ := by
    intro ω
    have hiY : Integrable (fun q => g q * SKSharp.Path.Y D q ω) μ :=
      integrable_of_bdd (hg.mul (measurable_Y_section ω)) (C := 4)
        (fun q => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.Y_bound D q ω))
    have hiX : Integrable (fun q => g q * SKSharp.Path.xi D q ω) μ :=
      integrable_of_bdd (hg.mul (measurable_xi_section hN ht ω)) (C := 2)
        (fun q => abs_mul_le_of (by norm_num) (hgb q) (SKSharp.Path.xi_bound D q ω))
    rw [← integral_const_mul, ← integral_sub hiY (hiX.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show g q * SKSharp.Moving.fluctuation D q ω =
      g q * SKSharp.Path.Y D q ω - 2 * (g q * SKSharp.Path.xi D q ω)
    rw [SKSharp.Moving.fluctuation_eq]
    ring
  have hpt : ∀ ω, (∫ q, g q * SKSharp.Moving.fluctuation D q ω ∂μ) ^ 2 ≤
      2 * (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ^ 2 +
        8 * (∫ q, g q * SKSharp.Path.xi D q ω ∂μ) ^ 2 := by
    intro ω
    rw [hFeq ω]
    exact sq_sub_two_mul_le _ _
  have hI2 : Integrable (fun ω => 2 * (∫ q, g q * SKSharp.Path.Y D q ω ∂μ) ^ 2 +
      8 * (∫ q, g q * SKSharp.Path.xi D q ω ∂μ) ^ 2) (SKSharp.Path.law D) :=
    ((sq_integrable_of_top hYm).const_mul 2).add ((sq_integrable_of_top hXm).const_mul 8)
  have hint := integral_mono (sq_integrable_of_top hFmem) hI2 (fun ω => hpt ω)
  rw [integral_add ((sq_integrable_of_top hYm).const_mul 2)
    ((sq_integrable_of_top hXm).const_mul 8), integral_const_mul, integral_const_mul] at hint
  linarith only [hint, hYg, hXg]

public theorem ShortOrderedForecast : SKSharp.ShortOrderedForecastStatement := by
  intro s n d k hgood
  unfold SKSharp.ShortOrderedData.Forecast
  intro p hp g hg hgb
  have hN : 2 ≤ d.D.N := by
    have h1 := d.f.size
    have h2 := d.f.hm
    show 2 ≤ d.x.D.N
    rw [h1]
    omega
  have ht : 0 < d.D.ρ := d.f.ht.1
  have : IsFiniteMeasure (SKUpper.freeMeasure d.D) :=
    parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hT := hgood.tail
  have hG := hgood.geom
  have hTnn : ∀ z : SKUpper.Level, 0 ≤ SKUpper.physicalThermalSquare d.D z := fun z => by
    have h1 := long_le_thermal hN ht z
    have h2 := SKSharp.Moving.longitudinal_nonneg d.D z
    linarith
  have hLν : Integrable (fun z => Real.sqrt (SKSharp.Moving.longitudinal d.D z))
      (SKUpper.freeMeasure d.D) :=
    sqrt_integrable (SKSharp.Moving.long_int hN ht)
      (fun z => SKSharp.Moving.longitudinal_nonneg d.D z)
  have hTν : Integrable (fun z => Real.sqrt (SKUpper.physicalThermalSquare d.D z))
      (SKUpper.freeMeasure d.D) :=
    sqrt_integrable hT.upper.1 hTnn
  have hμle : (SKUpper.freeMeasure d.D).restrict (Set.Ioi p) ≤ SKUpper.freeMeasure d.D :=
    Measure.restrict_le_self
  have hLμ : Integrable (fun z => Real.sqrt (SKSharp.Moving.longitudinal d.D z))
      ((SKUpper.freeMeasure d.D).restrict (Set.Ioi p)) := hLν.integrableOn
  have hW := weightedBound hN ht hμle hg hgb hLμ

  have hsubset : Set.Ioi p ⊆ {z : SKUpper.Level | d.x.v ≤ SKUpper.cdf d.D (z : ℝ)} := by
    intro z hz
    have hpz : (p : ℝ) ≤ (z : ℝ) := Subtype.coe_le_coe.mpr (Set.mem_Ioi.mp hz).le
    have hmono : SKUpper.cdf d.D (p : ℝ) ≤ SKUpper.cdf d.D (z : ℝ) :=
      Paper.parisiCDF_monotone d.D.profile.val hpz
    exact le_trans hp hmono

  have hM8 : 8 * ∫ z, SKSharp.Moving.meanEnergy d.D z ∂((SKUpper.freeMeasure d.D).restrict
      (Set.Ioi p)) ≤ d.P k := by
    have hnn : ∀ z, 0 ≤ SKSharp.Moving.scoreRate d.D z := fun z =>
      mul_nonneg (by norm_num) (SKSharp.Moving.energy_nonneg d.D z)
    have h2 : ∫ z in Set.Ioi p, SKSharp.Moving.scoreRate d.D z ∂(SKUpper.freeMeasure d.D) ≤
        ∫ z in {z : SKUpper.Level | d.x.v ≤ SKUpper.cdf d.D (z : ℝ)},
          SKSharp.Moving.scoreRate d.D z ∂(SKUpper.freeMeasure d.D) :=
      setIntegral_mono_set (Integrable.integrableOn (s := {z : SKUpper.Level |
        d.x.v ≤ SKUpper.cdf d.D (z : ℝ)}) hT.later.1)
        (Eventually.of_forall fun z => hnn z) hsubset.eventuallyLE
    have h3 : ∫ z in Set.Ioi p, SKSharp.Moving.scoreRate d.D z ∂(SKUpper.freeMeasure d.D) =
        8 * ∫ z in Set.Ioi p, SKSharp.Moving.meanEnergy d.D z ∂(SKUpper.freeMeasure d.D) := by
      simp only [SKSharp.Moving.scoreRate, integral_const_mul]
    linarith [hT.later.2]

  have hSJ : ∫ z, Real.sqrt (SKSharp.Moving.longitudinal d.D z)
      ∂((SKUpper.freeMeasure d.D).restrict (Set.Ioi p)) ≤ d.J k := by
    have hA : ∫ z in Set.Ioi p, Real.sqrt (SKSharp.Moving.longitudinal d.D z)
        ∂(SKUpper.freeMeasure d.D) ≤
        ∫ z in Set.Ioi p, Real.sqrt (SKUpper.physicalThermalSquare d.D z)
          ∂(SKUpper.freeMeasure d.D) :=
      setIntegral_mono_on (Integrable.integrableOn (s := Set.Ioi p) hLν)
        (Integrable.integrableOn (s := Set.Ioi p) hTν) measurableSet_Ioi
        (fun z _ => Real.sqrt_le_sqrt (by
          have h1 := long_le_thermal hN ht z
          have h2 := SKSharp.Moving.longitudinal_nonneg d.D z
          linarith))
    have hB : ∫ z in Set.Ioi p, Real.sqrt (SKUpper.physicalThermalSquare d.D z)
        ∂(SKUpper.freeMeasure d.D) ≤
        ∫ z in {z : SKUpper.Level | d.x.v ≤ SKUpper.cdf d.D (z : ℝ)},
          Real.sqrt (SKUpper.physicalThermalSquare d.D z) ∂(SKUpper.freeMeasure d.D) :=
      setIntegral_mono_set (Integrable.integrableOn (s := {z : SKUpper.Level |
        d.x.v ≤ SKUpper.cdf d.D (z : ℝ)}) hTν)
        (Eventually.of_forall fun z => Real.sqrt_nonneg _) hsubset.eventuallyLE
    exact le_trans hA (le_trans hB hT.upper.2)

  have hk1 : (1 : ℝ) ≤ k := by
    have := hG.large
    exact_mod_cast (show 1 ≤ k by omega)
  have hA1 : (1 : ℝ) ≤ d.x.A := le_trans hk1 hG.high
  have hlog : 0 ≤ Real.log d.x.A := Real.log_nonneg hA1
  have hw1 : 1 ≤ d.W k := by
    show 1 ≤ (k : ℝ) * (1 + Real.log d.x.A)
    exact one_le_mul_of_one_le_of_one_le hk1 (by linarith only [hlog])
  have hMpos : 0 < d.x.M := by
    have hN' : 2 ≤ d.x.D.N := hN
    have hNpos : (0 : ℝ) < d.x.D.N := by exact_mod_cast (show 0 < d.x.D.N by omega)
    have hβ := d.x.D.positiveBeta
    show 0 < SKUpper.clockMass d.x.D.N d.x.D.β d.x.D.ρ
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    positivity
  have hJsq : (d.J k) ^ 2 = (d.W k) ^ 6 / d.x.M := by
    show ((d.W k) ^ 3 / Real.sqrt d.x.M) ^ 2 = (d.W k) ^ 6 / d.x.M
    rw [div_pow, Real.sq_sqrt hMpos.le]
    ring
  have hPJ : d.P k ≤ (d.J k) ^ 2 := by
    rw [hJsq]
    show (d.W k) ^ 4 / d.x.M ≤ (d.W k) ^ 6 / d.x.M
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hw1 (by norm_num)) hMpos.le
  have hJnn : 0 ≤ d.J k :=
    div_nonneg (pow_nonneg (by linarith [hw1]) 3) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ ∫ z, Real.sqrt (SKSharp.Moving.longitudinal d.D z)
      ∂((SKUpper.freeMeasure d.D).restrict (Set.Ioi p)) :=
    integral_nonneg fun z => Real.sqrt_nonneg _
  have hS2 : (∫ z, Real.sqrt (SKSharp.Moving.longitudinal d.D z)
      ∂((SKUpper.freeMeasure d.D).restrict (Set.Ioi p))) ^ 2 ≤ (d.J k) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hSJ hSJ hS0 hJnn
  have hfinal : ∫ ω, (∫ q, g q * SKSharp.Moving.fluctuation d.D q ω
      ∂((SKUpper.freeMeasure d.D).restrict (Set.Ioi p))) ^ 2 ∂SKSharp.Path.law d.D
      ≤ 16 * (d.J k) ^ 2 := by
    have hb := hW.2
    linarith only [hb, hM8, hPJ, hS2]
  refine ⟨fun ω => ?_, sq_integrable_of_top hW.1, ?_⟩
  · have hm : Measurable (fun z => SKSharp.Moving.fluctuation d.D z ω) :=
      Measurable.of_uncurry_right (SKSharp.Moving.fluctuation_meas hN ht)
    exact integrable_of_bdd (hg.mul hm) (C := 1)
      (fun z => abs_mul_le_of zero_le_one (hgb z) (SKSharp.Moving.fluctuation_bound d.D z ω))
  · show Real.sqrt (∫ ω, (∫ z in Set.Ioi p, g z * SKSharp.Moving.fluctuation d.D z ω
        ∂(SKUpper.freeMeasure d.D)) ^ 2 ∂SKSharp.Path.law d.D) ≤ 10 * d.J k
    rw [Real.sqrt_le_iff]
    have h100 : (10 * d.J k) ^ 2 = 100 * (d.J k) ^ 2 := by ring
    refine ⟨by linarith only [hJnn], ?_⟩
    rw [h100]
    linarith only [hfinal, sq_nonneg (d.J k)]

end SKSharp.Short.Proofs
