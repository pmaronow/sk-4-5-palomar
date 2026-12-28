module
public import HeatCubicYoung
public import HeatCubicSlotSum

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Placement MarkedNames Cavity

variable {O : Type} (D : Trial)

def symbolicCubicCharge (V : CompactTree (Name O)) (A : Labels) (η : ℝ) (σ : Times) : ℝ :=
  ∑ i ∈ A,cubicYoungCharge D η (σ (V.sharedLevel (mark i false) (mark i true)))

theorem cubicYoungCharge_measurable (ht : 0 < D.ρ) (η : ℝ) :
    Measurable (cubicYoungCharge D η) :=
  ((evenReplicaCharge_measurable D ht 1).const_mul _).add ((evenReplicaCharge_measurable D ht 2).const_mul _)

theorem cubicYoungCharge_bound {η : ℝ} (hη : 0<η) (q : Level) :
    ‖cubicYoungCharge D η q‖ ≤ (η/2)*(2:ℝ)^2+(1/(2*η))*(2:ℝ)^4 := by
  unfold cubicYoungCharge
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0≤η/2),Real.norm_of_nonneg (by positivity : 0≤1/(2*η))]
  exact add_le_add (mul_le_mul_of_nonneg_left (evenReplicaCharge_bound D 1 q) (by positivity))
    (mul_le_mul_of_nonneg_left (evenReplicaCharge_bound D 2 q) (by positivity))

theorem cubicYoungCharge_regular (ht : 0 < D.ρ) {η : ℝ} (hη : 0<η) (q : Level) :
    Regular (fun σ => cubicYoungCharge D η (σ q)) :=
  ⟨(cubicYoungCharge_measurable D ht η).comp (measurable_pi_apply q),
    (η/2)*(2:ℝ)^2+(1/(2*η))*(2:ℝ)^4,by positivity,fun σ => cubicYoungCharge_bound D hη (σ q)⟩

theorem symbolicCubicCharge_regular (ht : 0 < D.ρ) (V : CompactTree (Name O)) (A : Labels)
    {η : ℝ} (hη : 0<η) : Regular (symbolicCubicCharge D V A η) :=
  regular_finsetSum A _ (fun i _ => cubicYoungCharge_regular D ht hη (V.sharedLevel (mark i false) (mark i true)))

theorem symbolicCubicCharge_nonneg (V : CompactTree (Name O)) (A : Labels)
    {η : ℝ} (hη : 0≤η) (σ : Times) : 0 ≤ symbolicCubicCharge D V A η σ :=
  Finset.sum_nonneg fun _ _ => cubicYoungCharge_nonneg D hη _

theorem integrateSlots_symbolicCubicCharge_le (ht : 0 < D.ρ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ≤1) (L : List ClockLevel) (hL : L.Nodup)
    (V : CompactTree (Name O)) (A : Labels) (hA : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∈L)
    (σ : Times) {η : ℝ} (hη : 0<η) :
    integrateSlots ν (symbolicCubicCharge D V A η) L σ≤A.card*∫ q,cubicYoungCharge D η q ∂ν := by
  unfold symbolicCubicCharge
  rw [integrateSlots_finsetSum ν L A _ (fun i _ => cubicYoungCharge_regular D ht hη (V.sharedLevel (mark i false) (mark i true)))]
  refine (Finset.sum_le_sum (g := fun _ => ∫ q,cubicYoungCharge D η q ∂ν) (fun i hi => ?_)).trans_eq ?_
  · have hi' := Integrable.of_bound (μ := ν) (cubicYoungCharge_measurable D ht η).aestronglyMeasurable
        ((η/2)*(2:ℝ)^2+(1/(2*η))*(2:ℝ)^4) (.of_forall (cubicYoungCharge_bound D hη))
    exact integrateSlots_pay_slot ν hm L hL _ (hA i hi) _ (cubicYoungCharge_nonneg D hη.le) hi' σ
  · rw [Finset.sum_const,nsmul_eq_mul]

end
end SKSharp.Heat.Sites
