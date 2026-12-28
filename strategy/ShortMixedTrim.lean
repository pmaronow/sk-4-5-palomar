module
public import SpinePrune
public import KScalarTrim

@[expose] public section

open MeasureTheory Set SKSharp.Heat
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem Deletion.trim_contract (q : ClockLevel) (P : CompactForest X) (keep : X → Prop) :
    (Deletion.contract q P).bind (CompactTree.trimKeep keep) = Deletion.contract q (P.trimKeep keep) := by
  cases P with
  | nil => rfl
  | cons T P =>
    cases P with
    | nil =>
      cases he : T.trimKeep keep <;> simp [Deletion.contract,CompactForest.trimKeep,he]
    | cons U P => rw [Deletion.contract,Option.bind,Deletion.trim_fork]

mutual
  theorem CompactTree.trimKeep_subset (keep big : X → Prop) (h : ∀ x, keep x → big x)
      (T : CompactTree X) :
      (T.trimKeep big).bind (CompactTree.trimKeep keep) = T.trimKeep keep := by
    cases T with
    | leaf A =>
      let b := A.filter big
      let c := A.filter keep
      have hf : b.filter keep = c := by
        ext x
        simp only [b,c,Multiset.count_filter]
        by_cases hk : keep x
        · simp [hk,h x hk]
        · simp [hk]
      by_cases hb : b=0
      · have hc : c=0 := by rw [← hf,hb,Multiset.filter_zero]
        have h₁ : (CompactTree.leaf A).trimKeep big = none := ite_eq_left hb
        have h₂ : (CompactTree.leaf A).trimKeep keep = none := ite_eq_left hc
        rw [h₁,h₂]
        rfl
      · have h₁ : (CompactTree.leaf A).trimKeep big = some (.leaf b) := ite_eq_right hb
        rw [h₁,Option.bind]
        change (if b.filter keep=0 then none else some (CompactTree.leaf (b.filter keep))) =
          (if c=0 then none else some (CompactTree.leaf c))
        rw [hf]
    | fork q cs =>
      rw [Deletion.trim_fork,Deletion.trim_contract,CompactForest.trimKeep_subset keep big h cs,Deletion.trim_fork]
  termination_by structural T

  theorem CompactForest.trimKeep_subset (keep big : X → Prop) (h : ∀ x, keep x → big x)
      (P : CompactForest X) :
      (P.trimKeep big).trimKeep keep = P.trimKeep keep := by
    cases P with
    | nil => rfl
    | cons T P =>
      have hT := CompactTree.trimKeep_subset keep big h T
      simp only [CompactForest.trimKeep]
      cases he : T.trimKeep big with
      | none =>
        rw [he,Option.bind] at hT
        rw [← hT,CompactForest.trimKeep_subset keep big h P]
      | some U =>
        rw [he,Option.bind] at hT
        simp only [CompactForest.trimKeep,CompactForest.trimKeep_subset keep big h P,← hT]
  termination_by structural P
end

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem maskedScalarTree_trim_larger (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (big : X → Prop) (hkeep : ∀ z, keep z=true → big z) (a : ClockLevel) (T U : CompactTree X)
    (hT : Deletion.Ordered a T) (hU : T.trimKeep big=some U) (z : ℝ) :
    maskedScalarTree β μ a keep T z=maskedScalarTree β μ a keep U z := by
  have hUo : Deletion.Ordered a U := Deletion.trimOrder big a T hT U hU
  have he := CompactTree.trimKeep_subset (fun y => keep y=true) big hkeep T
  rw [hU,Option.bind] at he
  rw [maskedScalarTree_trim β hβ μ keep a T hT,maskedScalarTree_trim β hβ μ keep a U hUo,he]

end
end SKSharp.Scalar
