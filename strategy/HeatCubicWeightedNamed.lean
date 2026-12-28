module
public import HeatCubicWeightedAlgebra

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree MarkedNames Spine Cavity

variable {O Z : Type} (D : Trial)

theorem productMoment_weighted_prescribed (ht : 0<D.ρ) {m : ℕ} (F : Fin m→HistoryFactor Z O)
    (x : Z) (T : CompactTree (Name O)) (A : Labels) (hA : A.card=3) (j : ℕ) (hj : j∈A)
    {w : ℝ} (hw : 0<w) :
    |productMoment D ht (ordinaryHistory D F x) A T| ≤
      (w/2)*∑ i∈A.erase j,
        (Spine.weightedPair D ht w (m+1) 2 (mark j false) (mark j true) (mark i false) (mark i true)
          (T.sharedLevel (mark j false) (mark j true)) T+
        ∑ t,Spine.weightedPair D ht (F t).width (m+1) 2 (.inl (F t).left) (.inl (F t).right)
          (mark i false) (mark i true) ((F t).clock x) T) := by
  by_cases he : ∃ i∈A,T.shareLeaf (mark i false) (mark i true)
  · obtain ⟨i,hi,hi'⟩ := he
    rw [productMoment_shareLeaf_zero D ht _ T A hi hi',abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      add_nonneg (Spine.weightedPair_nonneg D ht _ _ _ _ _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => Spine.weightedPair_nonneg D ht _ _ _ _ _ _ _ _ _))
  let t := (shapeOf T).1
  let P := spinLaw (trialCompleted D ht) D.profile.val D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let ξ := readName t (S := Configuration D.N)
  let X (z : Outcome (Configuration D.N) t) (i : ℕ) := markedFluctuation D i T (ξ z)
  let H (z : Outcome (Configuration D.N) t) (i : Fin m) := HistoryFactor.value D (F i) x (old (ξ z))
  let J (z : Outcome (Configuration D.N) t) := (w/2)*∑ i∈A.erase j,
    (|X z j/w|^(m+1)*|X z i|^2+∑ r,|H z r|^(m+1)*|X z i|^2)
  change |∫ z,(∏ r,H z r)*(∏ i∈A,X z i) ∂P| ≤ _
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (show Integrable J P from Integrable.of_finite)
    (.of_forall fun _ => local_cubic_AMGM _ _ A hA j hj hw)).trans ?_)
  unfold J
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  have hxi : ¬T.shareLeaf (mark i false) (mark i true) := fun hm => he ⟨i,Finset.mem_of_mem_erase hi,hm⟩
  have hxj : ¬T.shareLeaf (mark j false) (mark j true) := fun hm => he ⟨j,hj,hm⟩
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply add_le_add
  · unfold Spine.weightedPair namedEval localPower X markedFluctuation atPair
    simp only [ite_eq_right hxi,ite_eq_right hxj,div_one]
    exact le_rfl
  · apply Finset.sum_le_sum
    intro r _
    unfold Spine.weightedPair namedEval localPower X markedFluctuation H HistoryFactor.value old atPair
    simp only [ite_eq_right hxi,div_one]
    exact le_rfl

end
end SKSharp.Heat.Sites
