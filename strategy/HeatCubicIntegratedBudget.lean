module
public import HeatCubicThreeBudget
public import HeatCubicSlotSum

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic
open SKSharp.Heat.Placement MarkedNames Cavity

variable {O : Type} (D : Trial)

theorem frozenReplicaTotal_regular (ht : 0 < D.ρ) (V : CompactTree (Name O)) (A : Labels) (m : ℕ) :
    Regular (fun σ => frozenReplicaTotal D V A σ m) :=
  regular_finsetSum A (fun i σ => frozenReplicaCharge D V σ m i) (fun i _ => frozenReplicaCharge_regular D ht V m i)

theorem integrateSlots_frozenReplicaTotal_le (ht : 0 < D.ρ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ≤1) (L : List ClockLevel) (hL : L.Nodup)
    (V : CompactTree (Name O)) (A : Labels) (hA : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∈L)
    (σ : Times) (m : ℕ) :
    integrateSlots ν (fun σ => frozenReplicaTotal D V A σ m) L σ≤A.card*(∫ q,evenReplicaCharge D m q ∂ν) := by
  unfold frozenReplicaTotal
  rw [integrateSlots_finsetSum ν L A _ (fun i _ => frozenReplicaCharge_regular D ht V m i)]
  refine (Finset.sum_le_sum (g := fun _ => ∫ q,evenReplicaCharge D m q ∂ν) (fun i hi => ?_)).trans_eq ?_
  · let q := V.sharedLevel (mark i false) (mark i true)
    let F (r : ClockLevel) := evenReplicaCharge D m r
    have hReg : Regular (fun σ => F (σ q)) := by
      refine ⟨?_,(2:ℝ)^(2*m),by positivity,fun σ => evenReplicaCharge_bound D m (σ q)⟩
      exact (evenReplicaCharge_measurable D ht m).comp (measurable_pi_apply q)
    have hFun : Integrable F ν :=
      Integrable.of_bound (evenReplicaCharge_measurable D ht m).aestronglyMeasurable _
        (.of_forall (evenReplicaCharge_bound D m))
    refine (integrateSlots_mono ν L _ (fun σ => F (σ q))
      (fun σ => frozenReplicaCharge_nonneg D V σ m i) hReg (fun σ => ?_) σ).trans
      (integrateSlots_pay_slot ν hm L hL q (hA i hi) F (evenReplicaCharge_nonneg D m) hFun σ)
    unfold frozenReplicaCharge F q
    split
    · exact evenReplicaCharge_nonneg D m _
    · exact le_rfl
  · rw [Finset.sum_const,nsmul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem integrateSlots_three_budget (ht : 0 < D.ρ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ≤1) (L : List ClockLevel) (hL : L.Nodup)
    (V : CompactTree (Name O)) (A : Labels) (hA : A.card=3)
    (hFresh : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∈L)
    (σ : Times) {C b h : ℝ} (hC : 0≤C) (hb : 0≤b) (hh : 0≤h)
    {Z : Type*} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (F : Z × Times → ℝ) (hF : Measurable F) {M : ℝ} (hM : 0≤M) (hFB : ∀ x,‖F x‖≤M)
    (hFP : ∀ σ, (∫ x,|F (x,σ)| ∂χ)≤16*C*h*(b*frozenReplicaTotal D V A σ 1+
        Real.sqrt (frozenReplicaTotal D V A σ 1)*Real.sqrt (frozenReplicaTotal D V A σ 2))) :
    (∫ x,integrateSlots ν (fun σ => |F (x,σ)|) L σ ∂χ) ≤
      48*C*h*(b*(∫ q,evenReplicaCharge D 1 q ∂ν)+
        Real.sqrt (∫ q,evenReplicaCharge D 1 q ∂ν)*Real.sqrt (∫ q,evenReplicaCharge D 2 q ∂ν)) := by
  let D₂ (σ : Times) := frozenReplicaTotal D V A σ 1
  let D₄ (σ : Times) := frozenReplicaTotal D V A σ 2
  let G (σ : Times) := Real.sqrt (D₂ σ)*Real.sqrt (D₄ σ)
  let M₂ := ∫ q,evenReplicaCharge D 1 q ∂ν
  let M₄ := ∫ q,evenReplicaCharge D 2 q ∂ν
  have h₂ : Regular D₂ := frozenReplicaTotal_regular D ht V A 1
  have h₄ : Regular D₄ := frozenReplicaTotal_regular D ht V A 2
  have hG : Regular G := regular_mul (regular_sqrt h₂) (regular_sqrt h₄)
  have h₂' := integrateSlots_frozenReplicaTotal_le D ht ν hm L hL V A hFresh σ 1
  have h₄' := integrateSlots_frozenReplicaTotal_le D ht ν hm L hL V A hFresh σ 2
  have h₂'' : integrateSlots ν D₂ L σ≤3*M₂ := by simpa only [hA,Nat.cast_ofNat] using h₂'
  have h₄'' : integrateSlots ν D₄ L σ≤3*M₄ := by simpa only [hA,Nat.cast_ofNat] using h₄'
  have hG' : integrateSlots ν G L σ≤3*(Real.sqrt M₂*Real.sqrt M₄) := by
    refine ((integrateSlots_sqrt_product ν L D₂ D₄ h₂ h₄
      (fun σ => frozenReplicaTotal_nonneg D V A σ 1) (fun σ => frozenReplicaTotal_nonneg D V A σ 2) σ).trans
      (mul_le_mul (Real.sqrt_le_sqrt h₂'') (Real.sqrt_le_sqrt h₄'') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤3),Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    calc
      _ = (Real.sqrt 3)^2*(Real.sqrt M₂*Real.sqrt M₄) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  rw [integrateSlots_fubini ν χ L (fun x => |F x|) hF.abs hM (fun z => by
    simpa only [Real.norm_eq_abs,abs_abs] using hFB z)]
  refine (integrateSlots_mono ν L _ (fun σ => (16*C*h)*(b*D₂ σ+G σ))
    (fun σ => integral_nonneg fun _ => abs_nonneg _)
    (regular_mul (regular_const _) ((regular_mul (regular_const b) h₂).add hG)) hFP σ).trans ?_
  rw [integrateSlots_factor ν L (fun _ => 16*C*h) _ (fun _ _ _ _ => rfl),integrateSlots_add ν L _ _
    (regular_mul (regular_const b) h₂) hG,integrateSlots_factor ν L (fun _ => b) D₂ (fun _ _ _ _ => rfl)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂'' hb) hG') (by positivity)).trans_eq (by
    unfold M₂ M₄
    ring)

end
end SKSharp.Heat.Sites
