module
public import SX.Long.Statements.Fresh

set_option maxHeartbeats 400000

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace

namespace SKSharp.Long.Proofs
noncomputable section

private instance pathLaw_isProb (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law; infer_instance

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ ω, |g ω| ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

private lemma abs_mul_le_four {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) : |a * b| ≤ 4 := by
  rw [abs_mul]
  have h := mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith

private lemma abs_sq_le_four {a : ℝ} (ha : |a| ≤ 2) : |a ^ 2| ≤ 4 := by
  rw [abs_pow]
  have h := pow_le_pow_left₀ (abs_nonneg a) ha 2
  linarith [show ((2:ℝ)) ^ 2 = 4 by norm_num]

private lemma quad_disc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : Ω → ℝ} (ha : Integrable (fun ω => a ω ^ 2) P)
    (hb : Integrable (fun ω => b ω ^ 2) P)
    (hab : Integrable (fun ω => a ω * b ω) P) :
    (∫ ω, a ω * b ω ∂P) ^ 2 ≤ (∫ ω, a ω ^ 2 ∂P) * (∫ ω, b ω ^ 2 ∂P) := by
  have key : ∀ u : ℝ, 0 ≤ (∫ ω, a ω ^ 2 ∂P) * (u * u)
      + (2 * ∫ ω, a ω * b ω ∂P) * u + ∫ ω, b ω ^ 2 ∂P := by
    intro u
    have h0 : 0 ≤ ∫ ω, (a ω * u + b ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e1 : (fun ω => (a ω * u + b ω) ^ 2) =
        fun ω => (u * u) * a ω ^ 2 + (2 * u) * (a ω * b ω) + b ω ^ 2 := by
      funext ω; ring
    have hi1 : Integrable (fun ω => (u * u) * a ω ^ 2) P := ha.const_mul _
    have hi2 : Integrable (fun ω => (2 * u) * (a ω * b ω)) P := hab.const_mul _
    have hi12 : Integrable (fun ω => (u * u) * a ω ^ 2 + (2 * u) * (a ω * b ω)) P :=
      hi1.add hi2
    have e2 : ∫ ω, (a ω * u + b ω) ^ 2 ∂P = (∫ ω, a ω ^ 2 ∂P) * (u * u)
        + (2 * ∫ ω, a ω * b ω ∂P) * u + ∫ ω, b ω ^ 2 ∂P := by
      rw [e1, integral_add hi12 hb, integral_add hi1 hi2, integral_const_mul,
        integral_const_mul]
      ring
    linarith
  have hd := discrim_le_zero (a := ∫ ω, a ω ^ 2 ∂P) (b := 2 * ∫ ω, a ω * b ω ∂P)
    (c := ∫ ω, b ω ^ 2 ∂P) key
  unfold discrim at hd
  nlinarith [hd]

private lemma pair_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Level → Ω → ℝ) (L : Level → ℝ)
    (hR : Measurable (fun z : Level × Ω => R z.1 z.2))
    (hb : ∀ x ω, |R x ω| ≤ 2) (hL : ∀ x, ∫ ω, R x ω ^ 2 ∂P = L x) (x y : Level) :
    ∫ ω, R x ω * R y ω ∂P ≤ Real.sqrt (L x) * Real.sqrt (L y) := by
  have hmx : Measurable (fun ω => R x ω) := hR.comp (measurable_const.prodMk measurable_id)
  have hmy : Measurable (fun ω => R y ω) := hR.comp (measurable_const.prodMk measurable_id)
  have hIx : Integrable (fun ω => R x ω ^ 2) P :=
    integrable_of_abs_le (hmx.pow_const 2) (C := 4) fun ω => abs_sq_le_four (hb x ω)
  have hIy : Integrable (fun ω => R y ω ^ 2) P :=
    integrable_of_abs_le (hmy.pow_const 2) (C := 4) fun ω => abs_sq_le_four (hb y ω)
  have hIxy : Integrable (fun ω => R x ω * R y ω) P :=
    integrable_of_abs_le (hmx.mul hmy) (C := 4) fun ω => abs_mul_le_four (hb x ω) (hb y ω)
  have hq := quad_disc hIx hIy hIxy
  rw [hL x, hL y] at hq
  have hLx : 0 ≤ L x := (hL x) ▸ integral_nonneg fun ω => sq_nonneg _
  have hLy : 0 ≤ L y := (hL y) ▸ integral_nonneg fun ω => sq_nonneg _
  have hsx : Real.sqrt (L x) ^ 2 = L x := Real.sq_sqrt hLx
  have hsy : Real.sqrt (L y) ^ 2 = L y := Real.sq_sqrt hLy
  have hp : 0 ≤ Real.sqrt (L x) * Real.sqrt (L y) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hE : |∫ ω, R x ω * R y ω ∂P| ≤ Real.sqrt (L x) * Real.sqrt (L y) := by
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) hp two_ne_zero).mp ?_
    rw [sq_abs, mul_pow, hsx, hsy]
    exact hq
  exact le_trans (le_abs_self _) hE

private lemma sqrt_meas_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (R : Level → Ω → ℝ) (L : Level → ℝ)
    (hR : Measurable (fun z : Level × Ω => R z.1 z.2))
    (hL : ∀ x, ∫ ω, R x ω ^ 2 ∂P = L x) :
    Measurable (fun x => Real.sqrt (L x)) := by
  have hg : Measurable (fun z : Level × Ω => R z.1 z.2 ^ 2) := hR.pow_const 2
  have h := (hg.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have e : (fun x => ∫ ω, R x ω ^ 2 ∂P) = fun x => L x := funext hL
  have hLm : Measurable (fun x => L x) := by
    rw [← e]
    exact h
  exact hLm.sqrt

private lemma piece_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Level → Ω → ℝ) (L : Level → ℝ)
    (hR : Measurable (fun z : Level × Ω => R z.1 z.2))
    (hb : ∀ x ω, |R x ω| ≤ 2) (hL : ∀ x, ∫ ω, R x ω ^ 2 ∂P = L x)
    (μ : Measure Level) [IsFiniteMeasure μ]
    (hfi : Integrable (fun x => Real.sqrt (L x)) μ) (S : Set Level) :
    Integrable (fun ω => (∫ x in S, R x ω ∂μ) ^ 2) P ∧
      ∫ ω, (∫ x in S, R x ω ∂μ) ^ 2 ∂P ≤ (∫ x in S, Real.sqrt (L x) ∂μ) ^ 2 := by
  have hRx : ∀ ω, Measurable (fun x => R x ω) :=
    fun ω => hR.comp (measurable_id.prodMk measurable_const)

  have hG : Measurable (fun ω => ∫ x in S, R x ω ∂μ) := by
    have hg : Measurable (fun p : Ω × Level => R p.2 p.1) :=
      hR.comp (measurable_snd.prodMk measurable_fst)
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := μ.restrict S)).measurable

  have hGint : Integrable (fun ω => (∫ x in S, R x ω ∂μ) ^ 2) P := by
    refine integrable_of_abs_le (hG.pow_const 2) (C := (2 * (μ.restrict S).real univ) ^ 2)
      fun ω => ?_
    have h1 : |∫ x in S, R x ω ∂μ| ≤ 2 * (μ.restrict S).real univ := by
      have := norm_integral_le_of_norm_le_const (μ := μ.restrict S) (C := 2)
        (f := fun x => R x ω) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x ω)
      rwa [Real.norm_eq_abs] at this
    rw [abs_of_nonneg (sq_nonneg _)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  refine ⟨hGint, ?_⟩

  have hII : ∀ ω, (∫ x in S, R x ω ∂μ) ^ 2 =
      ∫ z, R z.1 ω * R z.2 ω ∂((μ.restrict S).prod (μ.restrict S)) := by
    intro ω
    have hint : Integrable (fun z : Level × Level => R z.1 ω * R z.2 ω)
        ((μ.restrict S).prod (μ.restrict S)) :=
      integrable_of_abs_le (((hRx ω).comp measurable_fst).mul ((hRx ω).comp measurable_snd))
        (C := 4) fun z => abs_mul_le_four (hb z.1 ω) (hb z.2 ω)
    rw [integral_prod _ hint]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, sq]

  have hz1 : Measurable (fun p : Ω × (Level × Level) => R p.2.1 p.1) :=
    hR.comp (measurable_snd.fst.prodMk measurable_fst)
  have hz2 : Measurable (fun p : Ω × (Level × Level) => R p.2.2 p.1) :=
    hR.comp (measurable_snd.snd.prodMk measurable_fst)
  have hswap : Integrable (Function.uncurry fun (ω : Ω) (z : Level × Level) =>
      R z.1 ω * R z.2 ω) (P.prod ((μ.restrict S).prod (μ.restrict S))) :=
    integrable_of_abs_le (hz1.mul hz2) (C := 4) fun p => abs_mul_le_four (hb _ _) (hb _ _)

  have hΦm : Measurable (fun z : Level × Level => ∫ ω, R z.1 ω * R z.2 ω ∂P) := by
    have hg : Measurable (fun p : (Level × Level) × Ω => R p.1.1 p.2 * R p.1.2 p.2) :=
      (hR.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hR.comp (measurable_fst.snd.prodMk measurable_snd))
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hΦb : ∀ z : Level × Level, |∫ ω, R z.1 ω * R z.2 ω ∂P| ≤ 4 := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := P) (C := 4)
      (f := fun ω => R z.1 ω * R z.2 ω)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_mul_le_four (hb z.1 ω) (hb z.2 ω))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact this
  have hΦi : Integrable (fun z : Level × Level => ∫ ω, R z.1 ω * R z.2 ω ∂P)
      ((μ.restrict S).prod (μ.restrict S)) :=
    integrable_of_abs_le hΦm (C := 4) hΦb

  have hfν : Integrable (fun x => Real.sqrt (L x)) (μ.restrict S) := hfi.integrableOn
  have hprod : Integrable (fun z : Level × Level => Real.sqrt (L z.1) * Real.sqrt (L z.2))
      ((μ.restrict S).prod (μ.restrict S)) :=
    hfν.mul_prod hfν
  calc ∫ ω, (∫ x in S, R x ω ∂μ) ^ 2 ∂P
      = ∫ ω, ∫ z, R z.1 ω * R z.2 ω ∂((μ.restrict S).prod (μ.restrict S)) ∂P :=
        integral_congr_ae (ae_of_all _ hII)
    _ = ∫ z, ∫ ω, R z.1 ω * R z.2 ω ∂P ∂((μ.restrict S).prod (μ.restrict S)) :=
        integral_integral_swap hswap
    _ ≤ ∫ z, Real.sqrt (L z.1) * Real.sqrt (L z.2) ∂((μ.restrict S).prod (μ.restrict S)) :=
        integral_mono hΦi hprod fun z => pair_gen P R L hR hb hL z.1 z.2
    _ = (∫ x in S, Real.sqrt (L x) ∂μ) ^ 2 := by
        rw [integral_prod_mul (fun x => Real.sqrt (L x)) (fun x => Real.sqrt (L x)), sq]

private lemma meas_residual_joint (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (fun z : Level × Path.Point D => Thermal.longitudinalResidual D z.1 z.2) := by
  have hcont : ∀ ω : Path.Point D,
      Continuous (fun q : Level => Thermal.longitudinalResidual D q ω) := by
    intro ω
    have hx : Continuous (fun q : Level => SKSharp.Path.x D q ω) :=
      SKSharp.Path.xCont hN ht ω
    have hc : Continuous (fun q : Level =>
        ⟪SKSharp.Path.x D q ω, SKSharp.Path.spin D ω - SKSharp.Path.x D q ω⟫_ℝ) :=
      hx.inner (continuous_const.sub hx)
    exact hc
  have hmeas : ∀ q : Level,
      Measurable (fun ω : Path.Point D => Thermal.longitudinalResidual D q ω) :=
    fun q => Thermal.directionMeasurable hN ht q q
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : Level) (ω : Path.Point D) => Thermal.longitudinalResidual D q ω)
    (fun ω => hcont ω) hmeas

private lemma sq_moment (D : Trial) (x : Level) :
    ∫ ω, Thermal.longitudinalResidual D x ω ^ 2 ∂Path.law D = longitudinal D x :=
  Thermal.longitudinal_eq_native D x

private lemma sqrt_point_bound {D : Trial} {i : ℕ} {t : ℝ} (hB : Budget D i t) :
    ∀ᵐ q ∂freeMeasure D,
      Real.sqrt (longitudinal D q) ≤ (t / Real.sqrt (mass D)) * (cdf D q)⁻¹ := by
  filter_upwards [Measure.support_mem_ae (μ := freeMeasure D)] with q hq
  have hpt : longitudinal D q ≤ t ^ 2 / (mass D * cdf D q ^ 2) := hB.point q hq
  have hc : 0 < cdf D q :=
    D.floorRange.1.trans_le
      (QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q)
  have hM : 0 < mass D := hB.pos
  have ht0 : 0 ≤ t := by linarith [hB.large]
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (div_nonneg ht0 (Real.sqrt_nonneg _)) (inv_nonneg.mpr hc.le), ?_⟩
  calc longitudinal D q ≤ t ^ 2 / (mass D * cdf D q ^ 2) := hpt
    _ = (t / Real.sqrt (mass D) * (cdf D q)⁻¹) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hM.le, inv_pow]; ring

private lemma sqrt_integrable {D : Trial} {i : ℕ} {t : ℝ} (hB : Budget D i t)
    (hR : Measurable (fun z : Level × Path.Point D => Thermal.longitudinalResidual D z.1 z.2)) :
    Integrable (fun x => Real.sqrt (longitudinal D x)) (freeMeasure D) :=
  Integrable.mono'
    ((SKSharp.Energy.freeCDF_inv_integral D).1.const_mul (t / Real.sqrt (mass D)))
    (sqrt_meas_gen (Path.law D) (Thermal.longitudinalResidual D) (longitudinal D) hR
      (sq_moment D)).aestronglyMeasurable
    ((sqrt_point_bound hB).mono fun q hq => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hq)

public theorem ResidualSquares : SKSharp.Long.ResidualSquaresStatement := by
  unfold SKSharp.Long.ResidualSquaresStatement SKSharp.Long.Squares SKSharp.Long.Pieces
  intro D i t hB ι _ S hS
  obtain ⟨hmeas, hdisj⟩ := hS
  obtain ⟨hN, -, ht, -⟩ := hB.moment
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have hR := meas_residual_joint D hN ht
  have hb : ∀ x ω, |Thermal.longitudinalResidual D x ω| ≤ 2 :=
    fun x ω => Thermal.directionBound D x x ω
  have hfi := sqrt_integrable hB hR
  have hpc := fun j => piece_gen (Path.law D) (Thermal.longitudinalResidual D)
    (longitudinal D) hR hb (sq_moment D) (freeMeasure D) hfi (S j)
  have hM : 0 < mass D := hB.pos
  have ht0 : 0 ≤ t := by linarith [hB.large]
  have hK0 : 0 ≤ t / Real.sqrt (mass D) := div_nonneg ht0 (Real.sqrt_nonneg _)
  have hbig : ∫ x, Real.sqrt (longitudinal D x) ∂freeMeasure D ≤ t / Real.sqrt (mass D) * t := by
    have h1 := integral_mono_ae hfi
      ((SKSharp.Energy.freeCDF_inv_integral D).1.const_mul (t / Real.sqrt (mass D)))
      (sqrt_point_bound hB)
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (SKSharp.Energy.freeCDF_inv_integral D).2 hK0
    have h3 := mul_le_mul_of_nonneg_left hB.logFloor hK0
    linarith
  have hsum : ∑ j, ∫ ω, (∫ x in S j, Thermal.longitudinalResidual D x ω ∂freeMeasure D) ^ 2
      ∂Path.law D ≤
      ∑ j, (∫ x in S j, Real.sqrt (longitudinal D x) ∂freeMeasure D) ^ 2 :=
    Finset.sum_le_sum fun j _ => (hpc j).2
  have hnn : ∀ j, 0 ≤ ∫ x in S j, Real.sqrt (longitudinal D x) ∂freeMeasure D :=
    fun j => integral_nonneg fun x => Real.sqrt_nonneg _
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j => ∫ x in S j, Real.sqrt (longitudinal D x) ∂freeMeasure D)
    (fun j _ => hnn j)
  have hU : ∑ j, ∫ x in S j, Real.sqrt (longitudinal D x) ∂freeMeasure D =
      ∫ x in ⋃ j, S j, Real.sqrt (longitudinal D x) ∂freeMeasure D :=
    (integral_iUnion_fintype hmeas hdisj (fun j => hfi.integrableOn)).symm
  have hUle : ∫ x in ⋃ j, S j, Real.sqrt (longitudinal D x) ∂freeMeasure D ≤
      ∫ x, Real.sqrt (longitudinal D x) ∂freeMeasure D :=
    setIntegral_le_integral hfi (ae_of_all _ fun x => Real.sqrt_nonneg _)
  have hUnn : 0 ≤ ∫ x in ⋃ j, S j, Real.sqrt (longitudinal D x) ∂freeMeasure D :=
    integral_nonneg fun x => Real.sqrt_nonneg _
  have hfnn : 0 ≤ ∫ x, Real.sqrt (longitudinal D x) ∂freeMeasure D :=
    integral_nonneg fun x => Real.sqrt_nonneg _
  have hKK : (t / Real.sqrt (mass D) * t) ^ 2 = t ^ 4 / mass D := by
    rw [mul_pow, div_pow, Real.sq_sqrt hM.le]; ring
  refine ⟨fun j => (hpc j).1, ?_⟩
  calc ∑ j, ∫ ω, (∫ x in S j, Thermal.longitudinalResidual D x ω ∂freeMeasure D) ^ 2
        ∂Path.law D
      ≤ ∑ j, (∫ x in S j, Real.sqrt (longitudinal D x) ∂freeMeasure D) ^ 2 := hsum
    _ ≤ (∑ j, ∫ x in S j, Real.sqrt (longitudinal D x) ∂freeMeasure D) ^ 2 := hsq
    _ = (∫ x in ⋃ j, S j, Real.sqrt (longitudinal D x) ∂freeMeasure D) ^ 2 := by rw [hU]
    _ ≤ (∫ x, Real.sqrt (longitudinal D x) ∂freeMeasure D) ^ 2 :=
        pow_le_pow_left₀ hUnn hUle 2
    _ ≤ (t / Real.sqrt (mass D) * t) ^ 2 := pow_le_pow_left₀ hfnn hbig 2
    _ = t ^ 4 / mass D := hKK

end
end SKSharp.Long.Proofs
