module
public import SKUpper.Route.Marked.CubicReachableAxis
import all SKUpper.Route.Marked.CubicReachableAxis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private FactorBound FactorBound.mono inserted_bound independent_bound
  from SKUpper.Route.Marked.CubicReachableAxis

set_option backward.isDefEq.respectTransparency false

private def SplitAxisBound {D : Trial} (L : ℕ) (B : ℝ) (xs : List (SplitRawTreeTest D)) : Prop :=
  (xs.map SplitRawTreeTest.arity).sum ≤ L ∧ ∀ X ∈ xs, FactorBound B X

private abbrev AxisFactorLists (D : Trial) (L : ℕ) (B : ℝ) :=
  {xs : List (SplitRawTreeTest D) // SplitAxisBound L B xs}

private abbrev AxisCall (D : Trial) (L : ℕ) (B : ℝ) :=
  {z : List (SplitRawTreeTest D) × SplitRawTreeTest D × List (SplitRawTreeTest D) //
    SplitAxisBound L B (z.1 ++ z.2.1 :: z.2.2)}

private def activeCalls {D : Trial} {L : ℕ} {B : ℝ} (pre : List (SplitRawTreeTest D)) :
    (xs : List (SplitRawTreeTest D)) → SplitAxisBound L B (pre ++ xs) → List (AxisCall D L B)
  | [], _ => []
  | X :: post, h =>
      ⟨(pre,X,post),h⟩ :: activeCalls (pre ++ [X]) post (by simpa only [List.append_assoc, List.singleton_append] using h)

private theorem activeCalls_length {D : Trial} {L : ℕ} {B : ℝ} (pre xs : List (SplitRawTreeTest D))
    (h : SplitAxisBound L B (pre ++ xs)) : (activeCalls pre xs h).length = xs.length := by
  induction xs generalizing pre with
  | nil => rfl
  | cons X tail ih => simp [activeCalls, ih]

private theorem factorList_length_le {D : Trial} {L : ℕ} {B : ℝ} (S : AxisFactorLists D L B) : S.val.length ≤ L := by
  suffices ∀ xs : List (SplitRawTreeTest D), (∀ X ∈ xs, 0 < X.arity) → xs.length ≤ (xs.map SplitRawTreeTest.arity).sum from
    (this S.val (fun X hX => (S.property.2 X hX).1)).trans S.property.1
  intro xs
  induction xs with
  | nil => simp
  | cons X tail ih =>
    intro h
    have hp := h X (by simp)
    have hs := ih (fun Y hY => h Y (List.mem_cons_of_mem X hY))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem activeCall_factor_bound {D : Trial} {L : ℕ} {B : ℝ} (z : AxisCall D L B) :
    0 < z.val.2.1.arity ∧ z.val.2.1.arity ≤ L := by
  refine ⟨(z.property.2 _ (by simp)).1, ?_⟩
  have hp := z.property.1
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hp
  omega

private def updatedFactors {D : Trial} {L : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (A : SourceChoices D) (c : Fin 2) (z : AxisCall D L B) :
    WithinMove z.val.2.1.history.vertices z.val.2.1.arity ⊕ ℝ → AxisFactorLists D (L+2) (2*B) := by
  let pre := z.val.1
  let X := z.val.2.1
  let post := z.val.2.2
  let S := A X.arity X.history
  have h : SplitAxisBound L B (pre ++ X :: post) := z.property
  have hmono : B ≤ 2 * B := by linarith
  intro choice
  cases choice with
  | inl u =>
    let a := u.apply S
    let next := X.insert a c false
    refine ⟨pre ++ next :: post, ?_, ?_⟩
    · have hsize := h.1
      have ha := (Marked.addressedAppend_arity_bounds a).2
      change a.arity ≤ X.arity + 2 at ha
      simp only [next, SplitRawTreeTest.insert, List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hsize ⊢
      omega
    · intro Y hy
      rcases List.mem_append.mp hy with hp | ht
      · exact (h.2 Y (List.mem_append_left _ hp)).mono hmono
      · rcases List.mem_cons.mp ht with rfl | hp
        · exact inserted_bound hB (h.2 X (by simp)) a c
        · exact (h.2 Y (by simp [hp])).mono hmono
  | inr w =>
    let next := splitIndependentRawTest D (S.independent w) c false
    refine ⟨pre ++ X :: next :: post, ?_, ?_⟩
    · have hsize := h.1
      simp only [next, splitIndependentRawTest, List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hsize ⊢
      omega
    · intro Y hy
      rcases List.mem_append.mp hy with hp | ht
      · exact (h.2 Y (List.mem_append_left _ hp)).mono hmono
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | hp
        · exact (h.2 X (by simp)).mono hmono
        · exact (independent_bound (S.independent w) c).mono (by linarith)
        · exact (h.2 Y (by simp [hp])).mono hmono

private theorem updatedFactors_val {D : Trial} {L : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (A : SourceChoices D) (c : Fin 2) (z : AxisCall D L B)
    (u : WithinMove z.val.2.1.history.vertices z.val.2.1.arity ⊕ ℝ) :
    (updatedFactors hB A c z u).val = z.val.1 ++ (match u with
        | .inl m => [z.val.2.1.insert (m.apply (A _ z.val.2.1.history)) c false]
        | .inr w => [z.val.2.1, splitIndependentRawTest D ((A _ z.val.2.1.history).independent w) c false]) ++ z.val.2.2 := by
  cases u <;> simp [updatedFactors, List.append_assoc]

private theorem activeCalls_evaluate {D : Trial} {L : ℕ} {B : ℝ} (A : SourceChoices D)
    (c : Fin 2) (pre xs : List (SplitRawTreeTest D))
    (h : SplitAxisBound L B (pre ++ xs)) (receive : List (SplitRawTreeTest D) → ℝ) :
    ((activeCalls pre xs h).map (fun z =>
      let X := z.val.2.1
      splitEvaluationFor X (A X.arity X.history) c false
        (fun ys => receive (z.val.1 ++ ys ++ z.val.2.2)))).sum =
      splitSourceProduct A c false (fun ys => receive (pre ++ ys)) xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons X tail ih =>
    simp only [activeCalls, List.map_cons, List.sum_cons, splitSourceProduct]
    rw [ih]
    simp only [List.append_assoc, List.singleton_append]

end SKUpper.Route.MarkedHeat.CubicRestoration
