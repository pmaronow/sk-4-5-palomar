module
public import KScalarMask
public import SpineReady

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarForestValue_append (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (L R : CompactForest X) (x : ℝ) :
    scalarForestValue β μ a (L.append R) x = scalarForestValue β μ a L x*scalarForestValue β μ a R x := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp only [CompactForest.append,scalarForestValue,one_mul]
  | cons T tail _ ih =>
    simp only [CompactForest.append,scalarForestValue,ih,mul_assoc]

theorem scalarTreeValue_sameClock (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a p : ClockLevel) (h : p ≤ a) (cs : CompactForest X) (x : ℝ) :
    scalarTreeValue β μ a (.fork p cs) x = scalarForestValue β μ a cs x := by
  rw [scalarTreeValue,max_eq_left h]
  have he : compactTransition β μ a p (scalarForestValue β μ a cs) =
      compactTransition β μ a a (scalarForestValue β μ a cs) := by
    funext y
    unfold compactTransition
    congr 1
    exact (max_eq_left h).trans (max_self a).symm
  rw [he,compactTransition_self β hβ μ a (scalarForestValue_control β μ cs a).1.measurable]

theorem scalarTreeValue_rearranged (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {T U : CompactTree X} (h : Rearranged T U) (a : ClockLevel) (x : ℝ) :
    scalarTreeValue β μ a T x = scalarTreeValue β μ a U x := by
  induction h generalizing a x with
  | refl => rfl
  | symm _ ih => exact (ih a x).symm
  | trans _ _ ih ih' => exact (ih a x).trans (ih' a x)
  | inside p l r _ ih =>
    simp only [scalarTreeValue]
    congr 1
    funext y
    simp only [scalarForestValue_append,scalarForestValue,ih (max a p) y]
  | swap p l A B r =>
    simp only [scalarTreeValue]
    congr 1
    funext y
    simp only [scalarForestValue_append]
    ring
  | flat p l b r =>
    simp only [scalarTreeValue]
    congr 1
    funext y
    simp only [scalarForestValue_append,scalarForestValue,scalarTreeValue_sameClock β hβ μ (max a p) p (le_max_right _ _)]

theorem selectForest_append (keep : X → Bool) (L R : CompactForest X) :
    selectForestMarks keep (L.append R) = (selectForestMarks keep L).append (selectForestMarks keep R) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T tail _ ih => simp only [CompactForest.append,selectForestMarks,ih]

theorem Rearranged.selectScalarMarks {T U : CompactTree X} (h : Rearranged T U) (keep : X → Bool) :
    Rearranged (selectTreeMarks keep T) (selectTreeMarks keep U) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | inside p l r _ ih =>
    simpa only [selectTreeMarks,selectForest_append,selectForestMarks] using
      (Rearranged.inside p (selectForestMarks keep l) (selectForestMarks keep r) ih)
  | swap p l A B r =>
    simpa only [selectTreeMarks,selectForest_append] using
      (Rearranged.swap p (selectForestMarks keep l) (selectForestMarks keep A) (selectForestMarks keep B)
        (selectForestMarks keep r))
  | flat p l b r =>
    simpa only [selectTreeMarks,selectForest_append,selectForestMarks] using
      (Rearranged.flat p (selectForestMarks keep l) (selectForestMarks keep b) (selectForestMarks keep r))

theorem maskedScalarTree_rearranged (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (keep : X → Bool) {T U : CompactTree X} (h : Rearranged T U) (x : ℝ) :
    maskedScalarTree β μ a keep T x = maskedScalarTree β μ a keep U x :=
  scalarTreeValue_rearranged β hβ μ (Rearranged.selectScalarMarks h keep) a x

theorem scalarRootValue_ready (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Deletion.Ready (scalarRootValue (X := X) β μ) where
  stable := fun _ _ e => scalarTreeValue_rearranged β hβ μ e 0 0
  meas := by
    intro S
    let _ : BorelSpace (clocks S) := clockBorel S
    let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
    exact ((continuous_scalarRootValue_of_shape β μ S).comp continuous_snd).measurable
  bound _ := ⟨1,zero_le_one,fun T _ => (scalarTreeValue_control β μ T 0).2 0⟩

end
end SKSharp.Scalar
