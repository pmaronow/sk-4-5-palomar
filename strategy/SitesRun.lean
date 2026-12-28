module
public import SitesSupport

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open CompactTree Deletion
variable {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {keep : X → Prop}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

open Multiset

theorem choice_congr (w : CompactWeights) (hx : ¬keep x) (a : ClockLevel) (T : CompactTree X)
    (ho : T.orderedForks) (f g : CompactTree X → ℝ)
    (e : ∀ U, U.orderedForks → U.trimKeep keep = T.trimKeep keep → U.labels = x ::ₘ T.labels →
      f U = g U) :
    T.choose w x a f = T.choose w x a g := by
  let H (U : CompactTree X) := if U.labels = x ::ₘ T.labels then f U else g U
  refine (choose_congr_on_labels w x a T f H (fun U hU => (ite_eq_left hU).symm)).trans ?_
  exact choice_keep w hx a T ho H g (by
    intro U hu _ h
    unfold H
    split
    · exact e U hu h ‹_›
    · rfl)

theorem run_congr (w : CompactWeights) {xs : List X} (hx : ∀ x ∈ xs, ¬keep x)
    (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (f g : CompactTree X → ℝ)
    (e : ∀ U, U.orderedForks → U.trimKeep keep = T.trimKeep keep → U.labels = ↑xs + T.labels →
      f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact e _ ho rfl (zero_add _).symm
  | cons x xs ih =>
    rw [run,run]
    refine choice_congr w (hx _ List.mem_cons_self) a T ho _ _ ?_
    intro U hu he hl
    refine ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) U hu ?_
    intro V hv ht hm
    exact e V hv (ht.trans he) (by
      rw [hm,hl]
      change _ = (x ::ₘ ↑xs) + _
      rw [cons_add,add_cons])

theorem run_price (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
    (hw : w.Bounded b m) (hC : 0 ≤ C)
    {xs : List X} (hx : ∀ x ∈ xs, ¬keep x)
    (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (f : CompactTree X → ℝ)
    (e : ∀ U, U.orderedForks → U.trimKeep keep = T.trimKeep keep → U.labels = ↑xs + T.labels →
      ‖f U‖ ≤ C) :
    ‖T.run w a xs f‖ ≤ compactRunEnvelope (1+b+m) C xs.length T.size := by
  let F (U : CompactTree X) := if ‖f U‖ ≤ C then f U else 0
  rw [run_congr w hx a T ho f F (fun U hu h hl => (ite_eq_left (e U hu h hl)).symm)]
  apply CompactTree.run_bound w hw hC _ _ _ _ _ _ le_rfl
  intro U
  unfold F
  split
  · assumption
  · simpa

end
end SKSharp.Heat.Sites
