module
public import ShortThermalTensorPrune
public import SpineEndpoint
public import ShortThermalRelabel

@[expose] public section

open MeasureTheory Multiset QuantitativeFollowup QuantitativePaper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type} {n : ℕ}

def CompactTree.namedEval (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (T : CompactTree X) (f : (X → Configuration n) → ℝ) : ℝ :=
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  ∫ σ, f (readName t σ) ∂spinLaw D μ s t q

theorem CompactTree.namedEval_realize (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (t : CompactShape X) (q : clocks t) (f : (X → Configuration n) → ℝ) :
    (realize t q).namedEval D μ s f = ∫ σ, f (readName t σ) ∂spinLaw D μ s t q := by
  let J (u : (t : CompactShape X) ×' clocks t) : ℝ :=
    ∫ σ, f (readName u.1 σ) ∂spinLaw D μ s u.1 u.2
  exact congrArg J (shapeOf_realize t q)

theorem CompactTree.namedEval_neg (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (T : CompactTree X) (f : (X → Configuration n) → ℝ) :
    T.namedEval D μ s (fun σ => -f σ) = -(T.namedEval D μ s f) := by
  simp only [CompactTree.namedEval,integral_neg]

theorem CompactTree.namedEval_const_mul (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (T : CompactTree X) (c : ℝ) (f : (X → Configuration n) → ℝ) :
    T.namedEval D μ s (fun σ => c*f σ) = c*T.namedEval D μ s f := by
  simp only [CompactTree.namedEval,integral_const_mul]

theorem CompactTree.namedEval_rename {Y : Type} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (e : X ≃ Y) (t : CompactShape X) (q : clocks t)
    (f : (Y → Configuration n) → ℝ) (hc : ∀ x, (shapeLabels t).count x ≤ 1) :
    (realize (rename e t) (renameClocks e t q)).namedEval D μ s f =
      (realize t q).namedEval D μ s (fun σ => f (fun y => σ (e.symm y))) := by
  rw [CompactTree.namedEval_realize, CompactTree.namedEval_realize, ← spinLaw_rename]
  let _ := outcomeSingleton (S := Configuration n) (rename e t)
  have hm : Measurable (fun σ : Outcome (Configuration n) (rename e t) =>
      f (readName (rename e t) σ)) := measurable_of_finite _
  rw [integral_map (renameOutcome (S := Configuration n) e t).measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun σ => congrArg f ?_)
  funext y
  have h := readName_rename (e : X → Y) e.injective (e.symm y) t σ (hc _)
  rwa [Equiv.apply_symm_apply] at h

theorem CompactTree.namedEval_congr (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (T U : CompactTree X) (M : Finset X) (f : Assignment (Configuration n) M → ℝ)
    (hT : ∀ x ∈ M, T.labels.count x = 1) (hU : ∀ x ∈ M, U.labels.count x = 1)
    (h : ∀ G : X → Configuration n → ℝ, ∀ z, conditionalTensor D μ G 0 T z =
      conditionalTensor D μ G 0 U z) :
    T.namedEval D μ s (fun σ => f (fun x => σ x)) =
      U.namedEval D μ s (fun σ => f (fun x => σ x)) := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let u := (shapeOf U).1
  let r := (shapeOf U).2
  have ht : realize t q = T := realize_shapeOf T
  have hu : realize u r = U := realize_shapeOf U
  have hT' (x : X) (hx : x ∈ M) : (shapeLabels t).count x = 1 := by
    rw [← labels_realize t q,ht]
    exact hT x hx
  have hU' (x : X) (hx : x ∈ M) : (shapeLabels u).count x = 1 := by
    rw [← labels_realize u r,hu]
    exact hU x hx
  exact joint_spinLaw_eq_of_conditionalTensor D μ s t u q r M f hT' hU' (by simpa only [ht,hu] using h)

theorem CompactTree.namedEval_congr_univ [Fintype X] (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T U : CompactTree X) (f : (X → Configuration n) → ℝ)
    (hT : ∀ x, T.labels.count x = 1) (hU : ∀ x, U.labels.count x = 1)
    (h : ∀ G : X → Configuration n → ℝ, ∀ z, conditionalTensor D μ G 0 T z =
      conditionalTensor D μ G 0 U z) : T.namedEval D μ s f = U.namedEval D μ s f :=
  T.namedEval_congr D μ s U Finset.univ (fun w => f fun x => w ⟨x,Finset.mem_univ x⟩)
    (fun x _ => hT x) (fun x _ => hU x) h

theorem CompactTree.namedEval_congr_of_labels (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T U : CompactTree X) (f : (X → Configuration n) → ℝ)
    (hn : T.labels.Nodup) (hlabels : T.labels = U.labels)
    (h : ∀ G : X → Configuration n → ℝ, ∀ z, conditionalTensor D μ G 0 T z =
      conditionalTensor D μ G 0 U z) : T.namedEval D μ s f = U.namedEval D μ s f := by
  let M : Finset X := ⟨T.labels,hn⟩
  have hT : shapeLabels (shapeOf T).1 = M.val := by
    rw [← labels_realize _ (shapeOf T).2,realize_shapeOf]
  have hU : shapeLabels (shapeOf U).1 = M.val := by
    rw [← labels_realize _ (shapeOf U).2,realize_shapeOf,← hlabels]
  have hc (x) (hx : x ∈ M) : M.val.count x = 1 := Multiset.count_eq_one_of_mem M.nodup hx
  have h' := T.namedEval_congr D μ s U M (fun w => f (Rearranged.extend w))
    hc (by simpa only [← hlabels] using hc) h
  simp only [CompactTree.namedEval] at h' ⊢
  simpa only [Rearranged.complete_read hT, Rearranged.complete_read hU] using h'

theorem Rearranged.namedEval_eq (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) {T U : CompactTree X} (e : Rearranged T U) (hn : T.labels.Nodup)
    (f : (X → Configuration n) → ℝ) : T.namedEval D μ s f = U.namedEval D μ s f :=
  T.namedEval_congr_of_labels D μ s U f hn e.labels (e.tensor D μ · 0 ·)

end
end SKSharp.Heat
