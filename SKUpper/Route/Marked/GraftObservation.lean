module
public import SKUpper.Route.Marked.RetainedContactTable
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.SourceConstruction
open MeasureTheory Set
open private appendLabel appendixRelabel appendixRelabel_apply appendLabel_surjective
 relabelOriginal rowTestValue_eq_of_meets rowTestValue_relabel from SKUpper.MarkedAdapters.RoundedRankLawV4

namespace SKUpper.Route.MarkedHeat

@[expose] public def labeledGraftObservation (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (B : AddressedAppend H) (G : OriginalTree B.arity)
    (T : ((Fin k ⊕ Bool) → SourceSpin D) → ℝ) : ℝ :=
  rowTestValue D R G (fun σ => T (σ ∘ testedLabel B))

private theorem label_private {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (u : Fin k ⊕ Bool) : appendLabel B u = testedLabel B u := by
  rcases u with i | ( _ | _ ) <;> rfl

public theorem labeledGraftObservation_eq (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (A B : AddressedAppend H) (G : OriginalTree A.arity) (J : OriginalTree B.arity)
    (T : ((Fin k ⊕ Bool) → SourceSpin D) → ℝ)
    (sameLabels : ∀ i l, testedLabel A i = testedLabel A l ↔ testedLabel B i = testedLabel B l)
    (meet : ∀ i l, meetLevel G.level (G.labels (testedLabel A i)) (G.labels (testedLabel A l)) =
        meetLevel J.level (J.labels (testedLabel B i)) (J.labels (testedLabel B l))) :
    labeledGraftObservation D R A G T = labeledGraftObservation D R B J T := by
  have h (i l : Fin k ⊕ Bool) : appendLabel A i = appendLabel A l ↔ appendLabel B i = appendLabel B l := by
    simpa only [label_private] using sameLabels i l
  let e := appendixRelabel A B h
  have role (i : Fin k ⊕ Bool) : e (testedLabel A i) = testedLabel B i := by
    simpa only [label_private] using appendixRelabel_apply A B h i
  have hm (i l : Fin A.arity) :
      meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel (relabelOriginal J e).level ((relabelOriginal J e).labels i) ((relabelOriginal J e).labels l) := by
    obtain ⟨u, rfl⟩ := appendLabel_surjective A i
    obtain ⟨v, rfl⟩ := appendLabel_surjective A l
    change meetLevel G.level (G.labels (appendLabel A u)) (G.labels (appendLabel A v)) =
      meetLevel J.level (J.labels (e (appendLabel A u))) (J.labels (e (appendLabel A v)))
    simp only [label_private,role]
    exact meet u v
  unfold labeledGraftObservation
  rw [rowTestValue_eq_of_meets D hr G (relabelOriginal J e) hm, rowTestValue_relabel]
  congr 1
  funext σ
  apply congrArg T
  funext i
  exact congrArg σ (role i)

public theorem retainedGraftObservation_eq (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (A B : AddressedAppend H) (j : ℕ) (J : OriginalTree B.arity)
    (T : ((Fin k ⊕ Bool) → SourceSpin D) → ℝ)
    (sameLabels : ∀ i l, testedLabel A i = testedLabel A l ↔ testedLabel B i = testedLabel B l)
    (meet : ∀ i l, retainedTestedMeet A j i l =
        meetLevel J.level (J.labels (testedLabel B i)) (J.labels (testedLabel B l))) :
    labeledGraftObservation D R A ((sourceMesh H.original).tree A.after.original j) T =
    labeledGraftObservation D R B J T :=
  labeledGraftObservation_eq D R hr A B _ J T sameLabels meet

end SKUpper.Route.MarkedHeat
