module
public import HeatGridLabels
public import HeatMarkedActual
public import RowTransfer

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open Signed

namespace MarkedNames

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

variable {O : Type} [Fintype O]

theorem tags_labels (A : Cavity.Labels) :
    (↑(Cavity.tags (marks (O := O)) A) : Multiset (Name O)) + (active (O := O) ∅).val = (active (O := O) A).val := by
  unfold Cavity.tags
  rw [← Multiset.coe_bind,Finset.coe_toList]
  induction A using Finset.induction_on with
  | empty => rw [Finset.empty_val,zero_bind,zero_add]
  | @insert i A hi ih =>
    have hl : mark (O := O) i false ∉ active A := fun h => hi ((active_mark A i false).mp h)
    have hr : mark (O := O) i true ∉ active A := fun h => hi ((active_mark A i true).mp h)
    have hlr : mark (O := O) i false ∉ insert (mark i true) (active A) := by simp [mark_distinct,hl]
    rw [Finset.insert_val_of_notMem hi,cons_bind,add_assoc,ih,active_insert,
      Finset.insert_val_of_notMem hlr,Finset.insert_val_of_notMem hr]
    change (mark (O := O) i false ::ₘ mark i true ::ₘ 0) + _ = mark i false ::ₘ mark i true ::ₘ _
    rw [cons_add,cons_add,zero_add]

theorem reach_labels {X : Type} {h : ℕ} {A B : Tree X h} {l : List X} (hr : Reach h l A B) :
    Signed.labels h B = (↑l : Multiset X) + Signed.labels h A := by
  induction l generalizing A with
  | nil =>
    change B=A at hr
    simp [hr]
  | cons x xs ih =>
    obtain ⟨C,hC,hB⟩ := hr
    rw [ih hB,hC.marked]
    change _ = (x ::ₘ ↑xs) + _
    rw [cons_add,add_cons]

theorem reach_valid {h : ℕ} {t u : Tree (Name O) h} {A : Cavity.Labels} (ht : valid h ∅ t)
    (hr : Reach h (Cavity.tags (marks (O := O)) A) t u) : valid h A u := by
  unfold valid
  rw [reach_labels hr,ht,tags_labels]

end MarkedNames

namespace GridTree

variable {X : Type}

abbrev expLabels {h : ℕ} (t : GridTree X h) : Multiset X := Signed.labels h t.expand

abbrev expForestLabels {h : ℕ} (ts : GridForest X h) : Multiset X :=
  (↑(expandForest ts) : Multiset (Tree X h)).bind (Signed.labels h)

theorem expLabels_delay {h : ℕ} (t : GridTree X h) (k : ℕ) : expLabels (.delay t k) = expLabels t :=
  labels_pad h (expand t) k

theorem expLabels_twig (x : X) (h : ℕ) : expLabels (twig x h) = x ::ₘ 0 := by
  change Signed.labels h (expand (twig x h)) = _
  rw [expand_twig,Signed.labels_twig]

theorem expLabels_fork {h : ℕ} (ts : GridForest X h) : expLabels (.fork ts) = expForestLabels ts := rfl

theorem expForestLabels_cons {h : ℕ} (t : GridTree X h) (ts : GridForest X h) :
    expForestLabels (.cons t ts) = expLabels t + expForestLabels ts := by
  change (t.expand ::ₘ ↑(expandForest ts)).bind _ = _
  rw [cons_bind]

private theorem birthAlong_labels (a : ℕ → ℝ) (x : X) {h : ℕ} (t : GridTree X h) (k : ℕ) :
    Supported (birthAlong a x t k) (fun u => expLabels u = x ::ₘ expLabels t) := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro f g he
    rw [birthAlong,birthAlong]
    refine congrArg₂ (· + ·) (ih _ _ (fun u hu => he (.delay u 1) ((expLabels_delay u 1).trans hu))) ?_
    apply congrArg _
    apply he
    rw [expLabels_fork,expForestLabels_cons,expForestLabels_cons,expLabels_delay]
    change expLabels t + (expLabels (twig x (h+k)) + 0) = x ::ₘ expLabels t
    rw [expLabels_twig x (h+k),add_zero,add_cons,add_zero]

set_option maxHeartbeats 800000 in
mutual
  theorem choose_labels (a : ℕ → ℝ) (x : X) : {h : ℕ} → (t : GridTree X h) →
      Supported (choose a x t) (fun u => expLabels u = x ::ₘ expLabels t)
    | _, .leaf A => by
      intro f g h
      exact congrArg (fun v => a 0*v) (h (.leaf (x ::ₘ A)) rfl)
    | _, @GridTree.fork _ h ts => by
      intro f g he
      rw [choose,choose]
      refine congrArg₂ (· + ·) (chooseForest_labels a x ts _ _ (fun us hu => he (.fork us) hu)) ?_
      apply congrArg _
      apply he
      change expForestLabels (.cons (twig x h) ts) = x ::ₘ expForestLabels ts
      rw [expForestLabels_cons,expLabels_twig,cons_add,zero_add]
    | _, @GridTree.delay _ h t k => by
      intro f g he
      rw [choose,choose]
      refine congrArg₂ (· + ·) (choose_labels a x t _ _ (fun u hu => he (.delay u k) ?_)) ?_
      · change expLabels (.delay u k) = x ::ₘ expLabels (.delay t k)
        rw [expLabels_delay,expLabels_delay]
        exact hu
      · exact birthAlong_labels a x t k _ _ (fun u hu => he u (by
          change expLabels u = x ::ₘ expLabels (.delay t k)
          rw [expLabels_delay]
          exact hu))
  theorem chooseForest_labels (a : ℕ → ℝ) (x : X) : {h : ℕ} → (ts : GridForest X h) →
      Supported (chooseForest a x ts) (fun us => expForestLabels us = x ::ₘ expForestLabels ts)
    | _, .nil => by intro _ _ _; rfl
    | _, .cons t ts => by
      intro f g he
      rw [chooseForest,chooseForest]
      refine congrArg₂ (· + ·) (choose_labels a x t _ _ (fun u hu => he (.cons u ts) ?_))
        (chooseForest_labels a x ts _ _ (fun us hu => he (.cons t us) ?_))
      · change expForestLabels (.cons u ts) = x ::ₘ expForestLabels (.cons t ts)
        change expLabels u = x ::ₘ expLabels t at hu
        rw [expForestLabels_cons,expForestLabels_cons,hu,cons_add]
      · change expForestLabels (.cons t us) = x ::ₘ expForestLabels (.cons t ts)
        change expForestLabels us = x ::ₘ expForestLabels ts at hu
        rw [expForestLabels_cons,expForestLabels_cons,hu,add_cons]
end

theorem run_labels (a : ℕ → ℝ) {h : ℕ} (xs : List X) (t : GridTree X h) :
    Supported (run a xs t) (fun u => expLabels u = (↑xs : Multiset X) + expLabels t) := by
  induction xs generalizing t with
  | nil => exact fun _ _ he => he t (zero_add _).symm
  | cons x xs ih =>
    intro f g he
    apply choose_labels
    intro u hu
    apply ih
    intro v hv
    apply he v
    rw [hv,hu]
    change _ = (x ::ₘ ↑xs) + expLabels t
    rw [add_cons,cons_add]

open MarkedNames

theorem run_valid {O : Type} [Fintype O] (a : ℕ → ℝ) {h : ℕ} (A : Cavity.Labels) (t : GridTree (Name O) h)
    (ht : valid h ∅ t.expand) :
    Supported (run a (Cavity.tags marks A) t) (fun u => valid h A u.expand) := by
  refine (run_labels a _ t).mono ?_
  intro u hu
  change expLabels u = (active A).val
  have he : expLabels t = (active (O := O) ∅).val := ht
  exact hu.trans (by rw [he]; exact tags_labels (O := O) A)

end GridTree
end
end SKSharp.Heat
