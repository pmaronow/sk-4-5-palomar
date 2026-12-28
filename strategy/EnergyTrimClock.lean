module
public import HeatPruneCompact

@[expose] public section

open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

abbrev CompactTree.forward (a : ClockLevel) (T : CompactTree X) : Prop :=
  clockOrdered a (shapeOf T).1 (shapeOf T).2

abbrev CompactForest.forward (a : ClockLevel) (P : CompactForest X) : Prop :=
  forestClockOrdered a (forestShapeOf P).1 (forestShapeOf P).2

theorem CompactTree.forward_mono {a b : ClockLevel} (h : a ≤ b) {T : CompactTree X} (hT : T.forward b) :
    T.forward a := by
  cases T with
  | leaf => trivial
  | fork q P => exact ⟨h.trans hT.1,hT.2⟩

mutual
  theorem CompactTree.trimKeep_forward (keep : X → Prop) (a : ClockLevel)
      (T : CompactTree X) (hT : T.forward a) {U : CompactTree X} (hU : T.trimKeep keep = some U) :
      U.forward a := by
    cases T with
    | leaf A =>
      unfold CompactTree.trimKeep at hU
      dsimp only at hU
      split_ifs at hU
      cases hU
      trivial
    | fork q P =>
      change a ≤ q ∧ P.forward q at hT
      have hP := CompactForest.trimKeep_forward keep q P hT.2
      rw [CompactTree.trimKeep] at hU
      cases h : P.trimKeep keep with
      | nil => rw [h] at hU; contradiction
      | cons V Q =>
        rw [h] at hU hP
        cases Q with
        | nil =>
          cases hU
          exact CompactTree.forward_mono hT.1 hP.1
        | cons W R =>
          cases hU
          exact ⟨hT.1,hP⟩
  theorem CompactForest.trimKeep_forward (keep : X → Prop) (a : ClockLevel) (P : CompactForest X)
      (hP : P.forward a) : (P.trimKeep keep).forward a := by
    cases P with
    | nil => trivial
    | cons T P =>
      change T.forward a ∧ P.forward a at hP
      rw [CompactForest.trimKeep]
      cases h : T.trimKeep keep with
      | none => exact CompactForest.trimKeep_forward keep a P hP.2
      | some U =>
        exact ⟨CompactTree.trimKeep_forward keep a T hP.1 h,
          CompactForest.trimKeep_forward keep a P hP.2⟩
end

mutual
  theorem CompactTree.trimKeep_labels (keep : X → Prop) (T : CompactTree X) :
      (T.trimKeep keep).elim 0 CompactTree.labels = T.labels.filter keep := by
    cases T with
    | leaf A =>
      change (if A.filter keep = 0 then none else some (CompactTree.leaf (A.filter keep))).elim 0 CompactTree.labels =
        A.filter keep
      split_ifs with h
      · exact h.symm
      · rfl
    | fork q P =>
      rw [CompactTree.trimKeep]
      have h := CompactForest.trimKeep_labels keep P
      cases hP : P.trimKeep keep with
      | nil => simpa only [hP, CompactTree.forestLabels, CompactTree.labels, Option.elim] using h
      | cons U R =>
        rw [hP] at h
        cases R with
        | nil => simpa only [CompactTree.forestLabels, CompactTree.labels, add_zero, Option.elim] using h
        | cons V R => exact h
  theorem CompactForest.trimKeep_labels (keep : X → Prop) (P : CompactForest X) :
      CompactTree.forestLabels (P.trimKeep keep) = (CompactTree.forestLabels P).filter keep := by
    cases P with
    | nil => rfl
    | cons T P =>
      rw [CompactForest.trimKeep, CompactTree.forestLabels, Multiset.filter_add]
      have hT := CompactTree.trimKeep_labels keep T
      have hP := CompactForest.trimKeep_labels keep P
      cases h : T.trimKeep keep with
      | none =>
        rw [h] at hT
        change 0 = T.labels.filter keep at hT
        change CompactTree.forestLabels (P.trimKeep keep) =
          T.labels.filter keep + (CompactTree.forestLabels P).filter keep
        rw [← hT, zero_add]
        exact hP
      | some U =>
        rw [h] at hT
        rw [CompactTree.forestLabels, hP]
        exact congrArg (fun A => A + (CompactTree.forestLabels P).filter keep) hT
end

end
end SKSharp.Heat
