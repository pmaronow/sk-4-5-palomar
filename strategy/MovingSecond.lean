module
public import FlankCenter
public import MovingCurve

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν] {a b : ℝ}

def meanEnergy (D : Trial) (z : Level) := ∫ ω, innovation D z ω ∂law D

lemma energy_meas (D : Trial) : Measurable (meanEnergy D) :=
  (innovation_meas D).stronglyMeasurable.integral_prod_right'.measurable

lemma energy_nonneg (D : Trial) (z : Level) : 0 ≤ meanEnergy D z :=
  integral_nonneg fun _ => innovation_nonneg D z _

lemma energy_integrable (D : Trial) (ν : Measure Level) [IsFiniteMeasure ν] :
    Integrable (meanEnergy D) ν :=
  ((innovation_joint (χ := ν) D measurable_id).integrable le_top).integral_prod_left

omit [IsFiniteMeasure ν] in
lemma subprob (hν : ν ≤ freeMeasure D) : ν.real univ ≤ 1 := by
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (hν univ)).trans ?_
  unfold freeMeasure
  rw [parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  exact sub_le_self _ D.floorRange.1.le

theorem signed_square (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hν : ν ≤ freeMeasure D) :
    (∫ ω, (∫ z, Y D z ω ∂ν)^2 ∂law D) ≤ 8 * ∫ z, meanEnergy D z ∂ν := by
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  obtain ⟨f,d⟩ := Density.of_map (χ := ν) (ν := freeMeasure D)
    measurable_id (show (0:ℝ) ≤ 1 by norm_num) (by simpa using hν)
  have he : powerAverage D f 1 0 = fun ω => ∫ z, Y D z ω ∂ν := by
    ext ω
    simp only [powerAverage,zero_add,pow_one,div_one]
    exact (d.move _ (score_meas_fixed D ω)).symm
  have hy : Integrable (Function.uncurry (Y D)) (ν.prod (law D)) :=
    (joint_bound (χ := ν) measurable_id (Y_meas D) (Y_bound D)).integrable le_top
  have hz : (∫ ω, ∫ z, Y D z ω ∂ν ∂law D) = 0 := by
    rw [← integral_integral_swap hy]
    simp [Flank.Y_center hN ht]
  have hh := powerMoment D f 1 0 ht d.measurable d.nonneg (fun q =>
    (abs_of_nonneg (d.bounds q).1).trans_le (d.bounds q).2) 0
  dsimp only at hh
  rw [he,hz] at hh
  norm_num at hh
  refine hh.trans ?_
  have hi : Integrable (Function.uncurry (innovation D)) (ν.prod (law D)) :=
    (innovation_joint (χ := ν) D measurable_id).integrable le_top
  unfold meanEnergy
  rw [integral_integral_swap hi,show (8:ℝ) = 2 * 4 by norm_num,mul_assoc,← integral_const_mul (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine integral_mono_of_nonneg ?_ (hi.integral_prod_right.const_mul 4) ?_
  · refine .of_forall fun ω => ?_
    rw [d.energy]
    refine mul_nonneg (sq_nonneg _) (integral_nonneg fun q =>
      mul_nonneg (mul_nonneg (d.bounds _).1 (by simp)) (innovation_nonneg D _ _))
  · refine .of_forall fun ω => ?_
    rw [d.energy]
    norm_num
    exact integral_mono_of_nonneg (.of_forall fun z =>
      mul_nonneg (d.bounds z).1 (innovation_nonneg D z ω)) (innovation_fixed ν measurable_id D ω)
      (.of_forall fun z => mul_le_of_le_one_left (innovation_nonneg _ _ _) (d.bounds z).2)

end
end SKSharp.Moving
