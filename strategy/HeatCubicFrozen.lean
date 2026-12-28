module
public import HeatCubicCardinal
public import HeatCubicSlotCharge
public import LowerReplicaJoint

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic
open SKSharp.Heat.Placement MarkedNames Cavity

variable {O : Type} (D : Trial) {k : ℕ}

def evenReplicaCharge (m : ℕ) (q : Level) : ℝ :=
  ∫ z,centeredOverlap D q z^(2*m) ∂replicaLaw D q

theorem evenReplicaCharge_nonneg (m : ℕ) (q : Level) : 0≤evenReplicaCharge D m q := by
  unfold evenReplicaCharge
  apply integral_nonneg
  intro z
  change (0:ℝ) ≤ centeredOverlap D q z^(2*m)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem evenReplicaCharge_measurable (ht : 0 < D.ρ) (m : ℕ) : Measurable (evenReplicaCharge D m) :=
  centered_replicaMoment_measurable D ht (2*m)

theorem evenReplicaCharge_bound (m : ℕ) (q : Level) : ‖evenReplicaCharge D m q‖ ≤ (2:ℝ)^(2*m) := by
  let _ : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  unfold evenReplicaCharge
  have h := norm_integral_le_of_norm_le_const (μ := replicaLaw D q) (f := fun z : ForkSample D => centeredOverlap D q z^(2*m)) (C := (2:ℝ)^(2*m))
    (.of_forall fun z => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (centeredOverlap_bound D q z) _)
  rwa [probReal_univ,mul_one] at h

theorem replicaMoment_even_eq (m : ℕ) (q : Level) :
    replicaMoment D q 1 (2*m)=evenReplicaCharge D m q := by
  unfold replicaMoment evenReplicaCharge
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [div_one]
  change |centeredOverlap D q z|^(2*m)=_
  rw [←abs_pow,abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]

def frozenReplicaCharge (V : CompactTree (Name O)) (σ : Times) (m i : ℕ) : ℝ :=
  if V.shareLeaf (mark i false) (mark i true) then 0 else
    evenReplicaCharge D m (σ (V.sharedLevel (mark i false) (mark i true)))

theorem frozenReplicaCharge_eq (V : CompactTree (Name O)) (σ τ : Times) (hτ : τ 1=1)
    (m i : ℕ) (h : τ (V.sharedLevel (mark i false) (mark i true))=σ (V.sharedLevel (mark i false) (mark i true))) :
    productReplicaPower D (2*m) (V.retimeClocks τ) i=frozenReplicaCharge D V σ m i := by
  unfold productReplicaPower frozenReplicaCharge
  rw [propext (retime_shareLeaf τ _ _ V),retime_sharedLevel τ hτ,h,replicaMoment_even_eq]

theorem frozenReplicaCharge_nonneg (V : CompactTree (Name O)) (σ : Times) (m i : ℕ) :
    0≤frozenReplicaCharge D V σ m i := by
  unfold frozenReplicaCharge
  split
  · exact le_rfl
  · exact evenReplicaCharge_nonneg D m _

theorem frozenReplicaCharge_regular (ht : 0 < D.ρ) (V : CompactTree (Name O)) (m i : ℕ) :
    Regular (fun σ => frozenReplicaCharge D V σ m i) := by
  by_cases hs : V.shareLeaf (mark i false) (mark i true)
  · simpa only [frozenReplicaCharge,ite_eq_left hs] using (Regular.zero : Regular (fun _ => 0))
  refine ⟨?_,(2:ℝ)^(2*m),by positivity,fun σ => ?_⟩
  · simpa only [frozenReplicaCharge,ite_eq_right hs,Function.comp_def] using
      (evenReplicaCharge_measurable D ht m).comp (measurable_pi_apply (V.sharedLevel (mark i false) (mark i true)))
  · simpa only [frozenReplicaCharge,ite_eq_right hs] using evenReplicaCharge_bound D m (σ (V.sharedLevel (mark i false) (mark i true)))

def frozenArmCharge (V : CompactTree (Name O)) (B : Fin k → CompactTree (Name O)) (A : Labels)
    (σ : Times) (j : Fin k) : ℝ :=
  let J := armPairSet B A (fun i => mark i false) (fun i => mark i true) j
  ∑ i ∈ J,frozenReplicaCharge D V σ J.card i

theorem armPairSet_retime (B : Fin k → CompactTree (Name O)) (A : Labels) (σ : Times) (j : Fin k) :
    armPairSet (fun i => (B i).retimeClocks σ) A (fun i => mark i false) (fun i => mark i true) j =
    armPairSet B A (fun i => mark i false) (fun i => mark i true) j := by
  unfold armPairSet
  simp only [pairChild_retime]

theorem panelArmCharge_eq_frozen (V : CompactTree (Name O)) (B : Fin k → CompactTree (Name O)) (A : Labels)
    (σ τ : Times) (hτ : τ 1=1) (j : Fin k)
    (h : ∀ i∈A,τ (V.sharedLevel (mark i false) (mark i true))=σ (V.sharedLevel (mark i false) (mark i true))) :
    panelArmCharge D (V.retimeClocks τ) (fun i => (B i).retimeClocks σ) A j=frozenArmCharge D V B A σ j := by
  unfold panelArmCharge frozenArmCharge
  simp only [armPairSet_retime]
  exact Finset.sum_congr rfl fun i hi => frozenReplicaCharge_eq D V σ τ hτ _ i (h i (Finset.mem_filter.mp hi).1)

end
end SKSharp.Heat.Sites
