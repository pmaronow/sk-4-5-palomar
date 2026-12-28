module
public import KScalarSpineLift
public import SpineContract

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem filterDecEq (p : X → Prop) (dp dq : DecidablePred p) (A : Multiset X) :
    @Multiset.filter X p dp A = @Multiset.filter X p dq A := by
  have h : dp = dq := funext fun z => Subsingleton.elim _ _
  rw [h]

mutual
  theorem maskedScalarTree_trim (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
      (a : ClockLevel) (T : CompactTree X) (hT : Deletion.Ordered a T) (x : ℝ) :
      maskedScalarTree β μ a keep T x = match T.trimKeep (fun z => keep z = true) with
        | none => 1
        | some U => scalarTreeValue β μ a U x := by
    cases T with
    | leaf A =>
      simp only [maskedScalarTree,selectTreeMarks,CompactTree.trimKeep]
      split_ifs with h
      · have ht : scalarTreeValue β μ a (.leaf (0 : Multiset X)) x = 1 := by simp [scalarTreeValue]
        convert ht using 2
        congr 1
        exact (filterDecEq (fun z => keep z = true) _ _ A).trans h
      · congr 2
        exact filterDecEq (fun z => keep z = true) _ _ A
    | fork q cs =>
      have haq : a ≤ q := hT.1
      have hcs : Deletion.OrderedForest q cs := hT.2
      have he := funext (maskedScalarForest_trim β hβ μ keep q cs hcs)
      change scalarTreeValue β μ a (.fork q (selectForestMarks keep cs)) x = _
      simp only [scalarTreeValue,max_eq_right haq]
      change compactTransition β μ a q (maskedScalarForest β μ q keep cs) x = _
      rw [he,Deletion.trim_fork]
      have hO := Deletion.trimForestOrder (fun z => keep z = true) q cs hcs
      cases H : cs.trimKeep (fun z => keep z = true) with
      | nil => simp [Deletion.contract,scalarForestValue]
      | cons U us =>
        cases us with
        | nil =>
          have hU : Deletion.Ordered q U := (H ▸ hO).1
          simp only [Deletion.contract,scalarForestValue,mul_one]
          apply scalarTree_compactTransition β hβ μ a q haq U _ x
          intro r ds e
          rw [e] at hU
          exact hU.1
        | cons V vs => simp only [Deletion.contract,scalarTreeValue,max_eq_right haq]
  termination_by structural T

  theorem maskedScalarForest_trim (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
      (a : ClockLevel) (cs : CompactForest X) (hcs : Deletion.OrderedForest a cs) (x : ℝ) :
      maskedScalarForest β μ a keep cs x =
        scalarForestValue β μ a (cs.trimKeep (fun z => keep z = true)) x := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      change maskedScalarTree β μ a keep T x*maskedScalarForest β μ a keep ts x = _
      rw [maskedScalarTree_trim β hβ μ keep a T hcs.1,maskedScalarForest_trim β hβ μ keep a ts hcs.2,
        CompactForest.trimKeep]
      cases H : T.trimKeep (fun z => keep z = true) with
      | none => simp only [one_mul]
      | some U => rfl
  termination_by structural cs
end

theorem maskedScalarTree_trim_some (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (T U : CompactTree X) (hT : Deletion.Ordered a T)
    (hU : T.trimKeep (fun z => keep z = true) = some U) (x : ℝ) :
    maskedScalarTree β μ a keep T x = scalarTreeValue β μ a U x := by
  rw [maskedScalarTree_trim β hβ μ keep a T hT,hU]

end
end SKSharp.Scalar
