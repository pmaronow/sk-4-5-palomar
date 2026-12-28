module
public import HeatCubicFrozen
public import LowerReplicaMoments

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Heat.CompactRow

def cubicYoungCharge (D : Trial) (η : ℝ) (q : Level) : ℝ :=
  (η/2)*evenReplicaCharge D 1 q+(1/(2*η))*evenReplicaCharge D 2 q

theorem replicaMoment_three_le_young (D : Trial) {η : ℝ} (hη : 0<η) (q : Level) :
    replicaMoment D q 1 3 ≤ cubicYoungCharge D η q := by
  let _ : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  let f (z : ForkSample D) := |centeredOverlap D q z|^3
  let g (z : ForkSample D) := centeredOverlap D q z^2
  let h (z : ForkSample D) := centeredOverlap D q z^4
  have hP (z : ForkSample D) : f z≤(η/2)*g z+(1/(2*η))*h z := by
    let x := |centeredOverlap D q z|
    have hx : x^2=g z := by unfold x g; rw [←abs_pow,abs_of_nonneg (sq_nonneg _)]
    have hx' : x^4=h z := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hx]; unfold g h; rw [←pow_mul]
    change x^3 ≤ _
    rw [←hx,←hx']
    have H : 0≤(η*x-x^2)^2/(2*η) := by positivity
    have hEq : (η*x-x^2)^2/(2*η) = (η/2)*x^2+(1/(2*η))*x^4-x^3 := by
      field_simp
      ring
    rw [hEq] at H
    exact sub_nonneg.mp H
  have hg : Integrable g (replicaLaw D q) := by
    refine (replicaMoment_integrable D q 2 (fun z => overlap D.N z.1 z.2-expectedSelfOverlap D q)).congr
      (.of_forall fun z => ?_)
    change |centeredOverlap D q z|^2=centeredOverlap D q z^2
    rw [←abs_pow,abs_of_nonneg (sq_nonneg _)]
  have hh : Integrable h (replicaLaw D q) := by
    refine (replicaMoment_integrable D q 4 (fun z => overlap D.N z.1 z.2-expectedSelfOverlap D q)).congr
      (.of_forall fun z => ?_)
    change |centeredOverlap D q z|^4=centeredOverlap D q z^4
    rw [←abs_pow,abs_of_nonneg (by positivity)]
  have hf : replicaMoment D q 1 3 = ∫ z,f z ∂replicaLaw D q := by
    unfold replicaMoment f centeredOverlap
    simp only [div_one]
  rw [hf]
  refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
    ((hg.const_mul _).add (hh.const_mul _)) (.of_forall hP)).trans_eq ?_
  rw [integral_add' (hg.const_mul _) (hh.const_mul _),integral_const_mul,integral_const_mul]
  rfl

theorem cubicYoungCharge_integrable (D : Trial) (ht : 0 < D.ρ) (η : ℝ) :
    Integrable (cubicYoungCharge D η) (freeMeasure D) :=
  ((centered_replicaMoment_integrable D ht 2).const_mul _).add
    ((centered_replicaMoment_integrable D ht 4).const_mul _)

theorem cubicYoungCharge_nonneg (D : Trial) {η : ℝ} (hη : 0≤η) (q : Level) :
    0≤cubicYoungCharge D η q :=
  add_nonneg (mul_nonneg (by positivity) (evenReplicaCharge_nonneg D 1 q))
    (mul_nonneg (by positivity) (evenReplicaCharge_nonneg D 2 q))

end
end SKSharp.Heat.Sites
