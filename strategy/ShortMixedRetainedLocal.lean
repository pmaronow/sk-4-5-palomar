module
public import ShortMixedRetainedSupport
public import ShortMixedNested

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal SKSharp.Scalar

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n : ℕ}

local instance : DecidableEq (Name O) := Classical.decEq _

theorem nestedRetainedRunAt (w : CompactWeights) (a q : Level) (b : Bool) (i j : ℕ) (hij : i≠j)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hi : ∀ b, mark i b∉T.labels)
    (f : CompactTree (Name O) → ℝ) :
    T.run w a (marks i++marks j) (fun V => clockGateProduct (hardClockGate q)
      [pairClockGate i b,pairClockGate j true] V * f V) =
    T.run w a (marks i) (fun U => clockGateFactor (hardClockGate q) (pairClockGate i b) U *
      U.run w a (marks j) (retainedSplitTest q (mark j false) (mark j true) f)) := by
  rw [CompactTree.run_append]
  apply run_congr (keep := fun _ => False) w (fun _ _ => id) a T ho
  intro U hU _ hL
  have hc (e : Bool) : U.labels.count (mark i e) = 1 := by
    rw [hL,Multiset.count_add,Multiset.count_eq_zero.mpr (hi e),add_zero]
    cases e <;> simp [marks,mark]
  obtain ⟨V,hV⟩ := keep_member (pairMask i) (mark i false) (Or.inl rfl) U
    (Multiset.count_pos.mp (by rw [hc false]; decide))
  rw [← run_mul]
  refine run_congr (keep := pairMask i) w (xs := marks j) ?_ a U hU _ _ ?_
  · intro x hx
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [pairMask,mark,Ne.symm hij]
  · intro W hW hTr hWL
    have hcW (e : Bool) : W.labels.count (mark i e) = 1 := by
      rw [hWL,Multiset.count_add,hc e]
      cases e <;> simp [marks,mark,hij]
    have he := (pairClockGateFactor_trim q i b hW hcW (hTr.trans hV)).trans
      (pairClockGateFactor_trim q i b hU hc hV).symm
    change ((clockGateFactor (hardClockGate q) (pairClockGate i b) W) *
      (clockGateFactor (hardClockGate q) (pairClockGate j true) W * 1))*f W = _
    rw [mul_one,he,mul_assoc,clockGate_true_mul]

theorem doubleRetained_run_local (w : CompactWeights) (p : Level) (hp₁ : p<1) (hp : w.free {p}=0)
    (S : Spine (Name O)) (hS : S.excludesClock p) (P : CompactForest (Name O))
    (ho : (S.plug (.fork p P)).orderedForks) (hO : (.fork p P : CompactTree (Name O)).orderedForks)
    (hP : CompactTree.forestAfter p P)
    (i j : ℕ) (hij : i≠j) (hi : ∀ e, mark i e∉(S.plug (.fork p P)).labels)
    (hj : ∀ e, mark j e∉(S.plug (.fork p P)).labels)
    (F : CompactTree (Name O) → ℝ) :
    (S.plug (.fork p P)).run w 0 (marks i++marks j) (fun U =>
      clockGateProduct (hardClockGate p) [pairClockGate i true,pairClockGate j true] U * F U) =
    (.fork p P : CompactTree (Name O)).run w p (marks i++marks j) (fun U =>
      clockGateProduct (hardClockGate p) [pairClockGate i true,pairClockGate j true] U * F (S.plug U)) := by
  let T := (.fork p P : CompactTree (Name O))
  let X := S.plug T
  let E (a : Level) (U : CompactTree (Name O)) (f : CompactTree (Name O) → ℝ) :=
    U.run w a (marks j) (retainedSplitTest p (mark j false) (mark j true) f)
  have hi' (b : Bool) : mark i b∉T.labels := fun he => hi b (S.mem_plug T he)
  have E₀ : X.run w 0 (marks i++marks j) (fun U =>
      clockGateProduct (hardClockGate p) [pairClockGate i true,pairClockGate j true] U * F U) =
      X.run w 0 (marks i) (retainedSplitTest p (mark i false) (mark i true) (fun U => E 0 U F)) := by
    rw [nestedRetainedRunAt w 0 p true i j hij X ho hi]
    exact congrArg (X.run w 0 (marks i)) (funext (clockGate_true_mul p i (fun U => E 0 U F)))
  have E₁ : T.run w p (marks i++marks j) (fun U =>
      clockGateProduct (hardClockGate p) [pairClockGate i true,pairClockGate j true] U * F (S.plug U)) =
      T.run w p (marks i) (retainedSplitTest p (mark i false) (mark i true) (fun U => E p U (fun V => F (S.plug V)))) := by
    rw [nestedRetainedRunAt w p p true i j hij T hO hi']
    exact congrArg (T.run w p (marks i)) (funext
      (clockGate_true_mul p i (fun U => E p U (fun V => F (S.plug V)))))
  change _ = T.run w p _ _
  rw [E₀,E₁]
  change (S.plug (.fork p P)).run w 0 [mark i false,mark i true] _ =
    (.fork p P : CompactTree (Name O)).run w p (marks i) _
  rw [S.run_retained_fork_local w 0 p hp₁ hp hS P hP _ _ (mark_distinct i) (hi false) (hi true)]
  apply CompactTree.run_fork_after_congr w (marks i) p P hP
  intro U hU hL
  have hj' (b : Bool) : mark j b∉(S.plug (.fork p U)).labels := by
    rw [Spine.plug_labels,CompactTree.labels,hL,Multiset.mem_add,Multiset.mem_add,not_or,not_or]
    have e : mark j b∉S.labels ∧ mark j b∉T.labels := by
      have e := hj b
      rw [Spine.plug_labels,Multiset.mem_add,not_or] at e
      exact e
    refine ⟨e.1,?_,e.2⟩
    cases b <;> simp [marks, mark, Ne.symm hij]
  unfold retainedSplitTest
  split_ifs
  · exact S.run_retained_fork_local w 0 p hp₁ hp hS U hU _ _ (mark_distinct j) (hj' false) (hj' true) F
  · rfl

end
end SKSharp.Heat.Sites
