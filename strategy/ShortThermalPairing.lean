module
public import ShortThermalLater

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

def planted (q : Level) (ω : Path.Point D) : ℝ :=
  2 * spinScore D q ω - expectedSelfOverlap D q

theorem planted_eq_residual (q : Level) (ω : Path.Point D) :
    planted D q ω = centeredSelf D q ω + 2*longitudinalResidual D q ω := by
  rw [longitudinalResidual_eq_native]
  unfold planted centeredSelf centeredScore
  ring

theorem planted_joint_measurable (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (fun z : Level × Path.Point D => planted D z.1 z.2) := by
  have hraw : Measurable (fun z : Path.Point D => (show Sample D from z)) :=
    fun _ hs => hs.nullMeasurableSet
  have hmap : Measurable (fun z : Level × Path.Point D =>
      (z.1, (show Sample D from z.2))) :=
    measurable_fst.prodMk (hraw.comp measurable_snd)
  have hscore := (measurable_uncurry_vectorMeasureOverlapScore (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)).comp hmap
  have hmean := ((native.spin.2.2.1 D hN ht).2.1.measurable).comp
    (measurable_fst : Measurable (fun z : Level × Path.Point D => z.1))
  exact (hscore.const_mul 2).sub hmean

theorem planted_abs_le (q : Level) (ω : Path.Point D) : |planted D q ω| ≤ 4 := by
  have hscore := vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q ω
  have hmean := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  have hnon : 0 ≤ expectedSelfOverlap D q := hmean.1
  have hle : expectedSelfOverlap D q ≤ 1 := hmean.2
  unfold planted
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg hnon]
  change |spinScore D q ω| ≤ 3/2 at hscore
  linarith

theorem integrate_planted_pairing (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    {Z : Path.Point D → ℝ} (hZ : Integrable Z (Path.law D)) :
    (∫ q, f q * (∫ ω, Z ω * planted D q ω ∂Path.law D) ∂freeMeasure D) =
      ∫ ω, Z ω * weightedPlantedScore D f ω ∂Path.law D := by
  let P := Path.law D
  let ν := freeMeasure D
  let e := fun z : Level × Path.Point D => f z.1 * planted D z.1 z.2
  have he : Measurable e := (hf.comp measurable_fst).mul (planted_joint_measurable D hN ht)
  have hB : ∀ z, ‖e z‖ ≤ 4*K := fun z => by
    rw [Real.norm_eq_abs]
    unfold e
    rw [abs_mul]
    refine (mul_le_mul (hb _) (planted_abs_le D _ _) (abs_nonneg _) hK).trans_eq ?_
    ring
  have hZprod : Integrable (fun z : Level × Path.Point D => Z z.2) (ν.prod P) := by
    have h := (integrable_const (μ := ν) (1 : ℝ)).mul_prod hZ
    simpa only [one_mul] using h
  have hInt : Integrable (fun z : Level × Path.Point D => Z z.2 * (f z.1 * planted D z.1 z.2))
      (ν.prod P) := hZprod.mul_bdd he.aestronglyMeasurable (.of_forall hB)
  calc
    _ = ∫ q, ∫ ω, Z ω * (f q * planted D q ω) ∂P ∂ν := by
      apply integral_congr_ae
      filter_upwards with q
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = ∫ ω, ∫ q, Z ω * (f q * planted D q ω) ∂ν ∂P :=
      integral_integral_swap hInt
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [integral_const_mul]
      rfl

end
end SKSharp.Thermal
