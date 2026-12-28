module
public import KScalarNativeEndpoint
public import HeatNamedReadout

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper Paper SKUpper
open SKSharp.Heat CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X S : Type}

mutual

  def selectTreeMarks (keep : X → Bool) : CompactTree X → CompactTree X
    | .leaf A => .leaf (A.filter (fun x => keep x = true))
    | .fork q cs => .fork q (selectForestMarks keep cs)

  def selectForestMarks (keep : X → Bool) : CompactForest X → CompactForest X
    | .nil => .nil
    | .cons t ts => .cons (selectTreeMarks keep t) (selectForestMarks keep ts)
end

def selectedScalarFeature (keep : X → Bool) (x : X) (σ : Configuration 1) : ℝ :=
  if keep x then Paper.spinSign (σ 0) else 1

private theorem tensor_selectLeaf_eq (keep : X → Bool) (A : Multiset X) (σ : Configuration 1) :
    tensor (selectedScalarFeature keep) (.leaf A) σ =
      Paper.spinSign (σ 0)^(A.filter (fun x => keep x = true)).card := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons x A ih =>
    change ((x ::ₘ A).map (fun y => selectedScalarFeature keep y σ)).prod = _
    have hp : (A.map (fun y => selectedScalarFeature keep y σ)).prod = _ := ih
    rw [Multiset.map_cons,Multiset.prod_cons,hp]
    cases hk : keep x
    · simp [selectedScalarFeature,hk]
    · simp [selectedScalarFeature,hk,pow_succ,mul_comm]

private theorem selectedSpinSign_pow_parity (σ : Configuration 1) (k : ℕ) :
    Paper.spinSign (σ 0)^k = if k % 2 = 0 then 1 else Paper.spinSign (σ 0) := by
  have hk : k % 2 < 2 := Nat.mod_lt _ (by decide)
  cases σ 0
  · simp only [Paper.spinSign,Bool.false_eq_true,ite_false,neg_one_pow_eq_pow_mod_two k]
    split_ifs with hh
    · rw [hh,pow_zero]
    · rw [show k%2=1 by omega,pow_one]
  · simp [Paper.spinSign]

mutual
  theorem nativeScalarKernel_selectedProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
      (keep : X → Bool) : (t : CompactShape X) → (a : Paper.Overlap) → (q : clocks t) →
      clockOrdered a t q → (z : AnisotropicObservationState 1) →
      (∫ σ, tensor (selectedScalarFeature keep) t σ ∂kernel (scalarRestartSpinModel β hβ) μ a t q z) =
        scalarTreeValue β μ a (selectTreeMarks keep (realize t q)) (nativeScalarField β hβ z)
    | .leaf A, a, q, _, z => by
      simp_rw [tensor_selectLeaf_eq,selectedSpinSign_pow_parity]
      rw [realize,selectTreeMarks,scalarTreeValue]
      split_ifs
      · let _ : IsMarkovKernel (kernel (scalarRestartSpinModel β hβ) μ a (.leaf A) q) :=
          kernel_markov _ _ _ _ _
        simp [integral_const,probReal_univ]
      · exact nativeScalar_terminalContinue_sign β hβ μ a z
    | .fork cs, a, q, hq, z => by
      change a ≤ q.1 ∧ forestClockOrdered q.1 cs q.2 at hq
      let D := scalarRestartSpinModel β hβ
      let ν := (forestKernel D μ q.1 cs q.2 ∘ₖ anisotropicObservationTransition D μ a q.1) z
      let _ : IsMarkovKernel (forestKernel D μ q.1 cs q.2) := forestKernel_markov D μ q.1 cs q.2
      let _ : MeasurableSingletonClass (ForestOutcome (Configuration 1) cs) := forestOutcomeSingleton cs
      have hi : Integrable (forestTensor (selectedScalarFeature keep) cs) ν := Integrable.of_finite
      change (∫ σ, forestTensor (selectedScalarFeature keep) cs σ ∂ν) =
        scalarTreeValue β μ a (.fork q.1 (selectForestMarks keep (realizeForest cs q.2))) (nativeScalarField β hβ z)
      rw [Kernel.integral_comp hi]
      change (∫ y, (∫ σ, forestTensor (selectedScalarFeature keep) cs σ ∂forestKernel D μ q.1 cs q.2 y)
        ∂anisotropicObservationTransition D μ a q.1 z) = _
      have hPoint (y : AnisotropicObservationState 1) :
          (∫ σ, forestTensor (selectedScalarFeature keep) cs σ ∂forestKernel D μ q.1 cs q.2 y) =
            scalarForestValue β μ q.1 (selectForestMarks keep (realizeForest cs q.2)) (nativeScalarField β hβ y) :=
        nativeScalarForestKernel_selectedProduct β hβ μ keep cs q.1 q.2 hq.2 y
      rw [funext hPoint]
      have hF := (scalarForestValue_control β μ (selectForestMarks keep (realizeForest cs q.2)) q.1).1.measurable
      rw [nativeScalarTransition_expectation β hβ μ a q.1 hq.1 _ hF,
        scalarTreeValue,max_eq_right hq.1]

  theorem nativeScalarForestKernel_selectedProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
      (keep : X → Bool) : (t : CompactForestShape X) → (a : Paper.Overlap) → (q : forestClocks t) →
      forestClockOrdered a t q → (z : AnisotropicObservationState 1) →
      (∫ σ, forestTensor (selectedScalarFeature keep) t σ ∂forestKernel (scalarRestartSpinModel β hβ) μ a t q z) =
        scalarForestValue β μ a (selectForestMarks keep (realizeForest t q)) (nativeScalarField β hβ z)
    | .nil, a, q, _, z => by
      simp only [forestTensor,forestKernel,Kernel.const_apply,integral_dirac,realizeForest,selectForestMarks,scalarForestValue]
    | .cons t ts, a, q, hq, z => by
      change clockOrdered a t q.1 ∧ forestClockOrdered a ts q.2 at hq
      let D := scalarRestartSpinModel β hβ
      let _ : IsMarkovKernel (kernel D μ a t q.1) := kernel_markov D μ a t q.1
      let _ : IsMarkovKernel (forestKernel D μ a ts q.2) := forestKernel_markov D μ a ts q.2
      change (∫ σ, tensor (selectedScalarFeature keep) t σ.1*forestTensor (selectedScalarFeature keep) ts σ.2
        ∂(kernel D μ a t q.1 ×ₖ forestKernel D μ a ts q.2) z) = _
      rw [Kernel.prod_apply,integral_prod_mul,nativeScalarKernel_selectedProduct β hβ μ keep t a q.1 hq.1,
        nativeScalarForestKernel_selectedProduct β hβ μ keep ts a q.2 hq.2]
      rfl
end

theorem nativeScalarSpinLaw_selectedProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (keep : X → Bool) (t : CompactShape X) (q : clocks t) (hq : clockOrdered 0 t q) :
    (∫ σ, tensor (selectedScalarFeature keep) t σ ∂spinLaw (scalarRestartSpinModel β hβ) μ s t q) =
      scalarRootValue β μ (selectTreeMarks keep (realize t q)) := by
  let D := scalarRestartSpinModel β hβ
  let κ := kernel D μ 0 t q
  let ρ := anisotropicObservationInitialLaw D μ s
  let U := selectTreeMarks keep (realize t q)
  let _ : IsMarkovKernel κ := kernel_markov D μ 0 t q
  let _ : MeasurableSingletonClass (Outcome (Configuration 1) t) := outcomeSingleton t
  change (∫ σ, tensor (selectedScalarFeature keep) t σ ∂κ ∘ₘ ρ) = _
  have hi : Integrable (tensor (selectedScalarFeature keep) t) (κ ∘ₘ ρ) := Integrable.of_finite
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  simp only [Kernel.const_apply]
  change (∫ y, (∫ σ, tensor (selectedScalarFeature keep) t σ ∂κ y) ∂ρ) = _
  have hPoint (y : AnisotropicObservationState 1) : (∫ σ, tensor (selectedScalarFeature keep) t σ ∂κ y) =
      scalarTreeValue β μ 0 U (nativeScalarField β hβ y) :=
    nativeScalarKernel_selectedProduct β hβ μ keep t 0 q hq y
  rw [funext hPoint]
  unfold ρ anisotropicObservationInitialLaw
  have hm : Measurable (fun y : AnisotropicObservationState 1 =>
      scalarTreeValue β μ 0 U (nativeScalarField β hβ y)) :=
    (scalarTreeValue_control β μ U 0).1.measurable.comp (measurable_nativeScalarField β hβ)
  let f (g : AnisotropicDisorder 1) : AnisotropicObservationState 1 := (g,0)
  have hmf : Measurable f := measurable_id.prodMk measurable_const
  change (∫ y, scalarTreeValue β μ 0 U (nativeScalarField β hβ y)
    ∂(anisotropicMeasureOuterLaw D μ s).map f) = _
  rw [integral_map hmf.aemeasurable hm.aestronglyMeasurable]
  simp [scalarRootValue,U,f]

theorem nativeScalarEndpoint_selectedProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (φ : ClockLevel → ClockLevel) (hφ : Monotone φ) (h0 : φ 0 = 0)
    (keep : X → Bool) (t : CompactShape X) (q : clocks t) :
    endpointValue (scalarRestartSpinModel β hβ) μ s φ (fun t _ σ => tensor (selectedScalarFeature keep) t σ) (realize t q) =
      scalarRootValue β μ (selectTreeMarks keep (realize t (mapClocks φ t (clip 0 t q)))) := by
  rw [endpointValue_realize]
  apply nativeScalarSpinLaw_selectedProduct β hβ μ s
  have ho := mapClocks_ordered hφ t 0 _ (clip_ordered 0 t q)
  rwa [h0] at ho

mutual
  theorem tensor_eq_product_of_occurs (F : X → S → ℝ) (f : X → S) :
      (t : CompactShape X) → (σ : Outcome S t) →
      (∀ x s, occurs x s t σ → f x = s) →
      tensor F t σ = ((shapeLabels t).map (fun x => F x (f x))).prod
    | .leaf A, σ, h => by
      change (A.map (fun x => F x σ)).prod = _
      rw [Multiset.map_congr rfl (fun x hx => congrArg (F x) (h x σ ⟨hx,rfl⟩).symm)]
      rfl
    | .fork ts, σ, h => tensorForest_eq_product_of_occurs F f ts σ h
  theorem tensorForest_eq_product_of_occurs (F : X → S → ℝ) (f : X → S) :
      (ts : CompactForestShape X) → (σ : ForestOutcome S ts) →
      (∀ x s, occursForest x s ts σ → f x = s) →
      forestTensor F ts σ = ((forestShapeLabels ts).map (fun x => F x (f x))).prod
    | .nil, _, _ => rfl
    | .cons t ts, σ, h => by
      change tensor F t σ.1*forestTensor F ts σ.2 =
        ((shapeLabels t+forestShapeLabels ts).map (fun x => F x (f x))).prod
      rw [Multiset.map_add,Multiset.prod_add,tensor_eq_product_of_occurs F f t σ.1 (fun x s hs => h x s (.inl hs)),
        tensorForest_eq_product_of_occurs F f ts σ.2 (fun x s hs => h x s (.inr hs))]
end

open scoped Classical in
theorem tensor_eq_named_product [Inhabited S] (F : X → S → ℝ) (t : CompactShape X) (σ : Outcome S t)
    (h : (shapeLabels t).Nodup) :
    tensor F t σ = ∏ x ∈ (shapeLabels t).toFinset, F x (readName t σ x) := by
  rw [tensor_eq_product_of_occurs F (readName t σ) t σ
    (fun x s hs => readName_of_occurs t σ x (Multiset.nodup_iff_count_le_one.mp h x) hs)]
  change _ = ((shapeLabels t).toFinset.val.map (fun x => F x (readName t σ x))).prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr h]

end
end SKSharp.Scalar
