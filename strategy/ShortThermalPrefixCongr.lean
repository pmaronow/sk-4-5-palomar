module
public import ShortThermalPrefixResponse

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {X : Type} {n : ℕ}

theorem forestKernel_named_congr (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (p : Level) (T U : CompactForest X) (F : (X → Configuration n) → ℝ)
    (hn : (CompactTree.forestLabels T).Nodup) (hlabels : CompactTree.forestLabels T = CompactTree.forestLabels U)
    (h : ∀ G : X → Configuration n → ℝ, ∀ z, conditionalForestTensor D μ G p T z =
      conditionalForestTensor D μ G p U z) (v : AnisotropicObservationState n) :
    (∫ σ, F (readName (.fork (forestShapeOf T).1) σ) ∂forestKernel D μ p
      (forestShapeOf T).1 (forestShapeOf T).2 v) =
    ∫ σ, F (readName (.fork (forestShapeOf U).1) σ) ∂forestKernel D μ p
      (forestShapeOf U).1 (forestShapeOf U).2 v := by
  let t := (forestShapeOf T).1
  let u := (forestShapeOf U).1
  let q := (forestShapeOf T).2
  let r := (forestShapeOf U).2
  let M : Finset X := ⟨CompactTree.forestLabels T,hn⟩
  have ht : realizeForest t q = T := realize_forestShapeOf T
  have hu : realizeForest u r = U := realize_forestShapeOf U
  have hT : shapeLabels (.fork t) = M.val := by
    change forestShapeLabels t = CompactTree.forestLabels T
    rw [← labels_realizeForest t q,ht]
  have hU : shapeLabels (.fork u) = M.val := by
    change forestShapeLabels u = CompactTree.forestLabels T
    rw [← labels_realizeForest u r,hu,← hlabels]
  have hc (x : X) (hx : x ∈ M) : M.val.count x = 1 := Multiset.count_eq_one_of_mem M.nodup hx
  let f : Assignment (Configuration n) M → ℝ := fun a => F (Rearranged.extend a)
  let _ := forestKernel_markov D μ p t q
  let _ := forestKernel_markov D μ p u r
  have h₁ := joint_integral M f (.fork t) (forestKernel D μ p t q v) (hT ▸ hc)
  have h₂ := joint_integral M f (.fork u) (forestKernel D μ p u r v) (hU ▸ hc)
  change (∫ σ, F (readName (.fork t) σ) ∂forestKernel D μ p t q v) =
    ∫ σ, F (readName (.fork u) σ) ∂forestKernel D μ p u r v
  simp only [f, Rearranged.complete_read hT] at h₁
  simp only [f, Rearranged.complete_read hU] at h₂
  rw [← h₁, ← h₂]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change (∫ σ, forestTensor _ t σ ∂forestKernel D μ p t q v) =
    ∫ σ, forestTensor _ u σ ∂forestKernel D μ p u r v
  rw [← conditionalForestTensor_eq, ← conditionalForestTensor_eq,ht,hu]
  exact h _ v

theorem prefixForestPhysicalResponse_congr (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T U : CompactForest FourNames)
    (hn : (CompactTree.forestLabels T).Nodup) (hlabels : CompactTree.forestLabels T = CompactTree.forestLabels U)
    (h : ∀ F : FourNames → Configuration D.N → ℝ, ∀ z,
      conditionalForestTensor (trialCompleted D ht) D.profile.val F p T z =
      conditionalForestTensor (trialCompleted D ht) D.profile.val F p U z) :
    prefixForestPhysicalResponse D ht p q H T = prefixForestPhysicalResponse D ht p q H U := by
  unfold prefixForestPhysicalResponse
  exact integral_congr_ae (.of_forall fun z => congrArg (H z * ·) (forestKernel_named_congr
    (trialCompleted D ht) D.profile.val p T U (thermalSpinTest (expectedSelfOverlap D q)) hn hlabels h
      (trialState D ht p z)))

theorem prefixPhysicalNamedResponse_rearranged (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) {T U : CompactForest FourNames}
    (e : Rearranged (.fork p T) (.fork p U)) (hn : (CompactTree.forestLabels T).Nodup) :
    prefixPhysicalNamedResponse D ht p q H (.fork p T) =
      prefixPhysicalNamedResponse D ht p q H (.fork p U) := by
  apply prefixForestPhysicalResponse_congr D ht p q H T U hn e.labels
  intro F z
  have he := e.tensor (trialCompleted D ht) D.profile.val F p z
  rwa [conditionalTensor_sameClock,conditionalTensor_sameClock] at he

theorem prefixForestPhysicalResponse_append_empty (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactForest FourNames)
    (hn : (CompactTree.forestLabels T).Nodup) :
    prefixForestPhysicalResponse D ht p q H T =
      prefixForestPhysicalResponse D ht p q H (T.append (.cons (.leaf 0) .nil)) := by
  apply prefixForestPhysicalResponse_congr D ht p q H T _ hn
  · simp [Spine.append_labels,CompactTree.forestLabels,CompactTree.labels]
  · intro F z
    have he := conditionalForestTensor_prune (trialCompleted D ht) D.profile.val F p T .nil (.leaf 0)
      (fun _ hx => False.elim (Multiset.notMem_zero _ hx)) z
    simpa only [CompactForest.append_nil] using he.symm

end
end SKSharp.Thermal
