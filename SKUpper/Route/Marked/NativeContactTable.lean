module
public import SKUpper.Route.Marked.RetainedContactTable
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.ClockRetainedScoresV5
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.SourceConstruction
open Filter Set
open scoped Topology
open private oldTerminal contactTable roundedAppendMeet appendLabel oldFresh_contactTable
  twoExit_contactTable future_contactTable choice_legalAddress from SKUpper.MarkedAdapters.RoundedRankLawV4
open private tendsto_retained_level from SKUpper.MarkedAdapters.ClockRetainedScoresV5

namespace SKUpper.Route.MarkedHeat

@[expose] public def nativeTestedMeet {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (u v : Fin k ⊕ Bool) : Level :=
  meetLevel B.after.original.level (B.after.original.labels (testedLabel B u))
    (B.after.original.labels (testedLabel B v))

private theorem recover_meet {k : ℕ} (H : HistoryTree k) {a b : Level}
    (h : ∀ j, (sourceMesh H.original).round j a = (sourceMesh H.original).round j b) : a = b :=
  tendsto_nhds_unique (tendsto_retained_level _ a)
    ((tendsto_retained_level (sourceMesh H.original) b).congr fun j => (h j).symm)

private theorem tested_eq {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (u : Fin k ⊕ Bool) :
    testedLabel B u = appendLabel B u := by rcases u with i | ( _ | _ ) <;> rfl

private theorem table_eq {k : ℕ} (H : HistoryTree k) (p q : TreeAddress H.vertices)
    (pq qp : Level) (u v : Fin k ⊕ Bool) :
    contactTable H p q pq qp (u,v) = pairedContactTable H p q pq qp u v := by
  rcases u with i | ( _ | _ ) <;> rcases v with l | ( _ | _ ) <;> rfl

private theorem raw_of_table {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (p q : TreeAddress H.vertices) (pq qp : Level) (u v : Fin k ⊕ Bool)
    (h : ∀ j, roundedAppendMeet B (sourceMesh H.original) j u v =
      (sourceMesh H.original).round j (contactTable H p q pq qp (u,v))) :
    nativeTestedMeet B u v = pairedContactTable H p q pq qp u v := by
  apply recover_meet H
  intro j
  rw [← table_eq]
  unfold nativeTestedMeet
  simp only [tested_eq]
  exact h j

public theorem separate_native_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (a b : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b)
    (u v : Fin k ⊕ Bool) :
    let p := choiceAddress D H.skeleton a
    let q := choiceAddress D H.skeleton b
    nativeTestedMeet (A.separate a b) u v =
      pairedContactTable H p q (addressMeet H.skeleton p q) (addressMeet H.skeleton q p) u v := by
  obtain ⟨_,_,la,lb,e₁,e₂,distinct,_,_⟩ := geo.2.2.1 a b ha hb
  apply raw_of_table
  exact fun j => twoExit_contactTable _ (choice_legalAddress ha) (choice_legalAddress hb)
    la lb e₁ e₂ distinct _ j u v

public theorem same_native_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (u v : Fin k ⊕ Bool) :
    let p := choiceAddress D H.skeleton a
    nativeTestedMeet (A.same a) u v =
      pairedContactTable H p p (addressMeet H.skeleton p p) (addressMeet H.skeleton p p) u v := by
  obtain ⟨_,la,e₁,e₂,distinct,_,_⟩ := geo.2.2.2.1 a ha
  apply raw_of_table
  exact fun j => twoExit_contactTable _ (choice_legalAddress ha) (choice_legalAddress ha)
    la la e₁ e₂ distinct _ j u v

public theorem oldFresh_native_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (i : Fin k) (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (u v : Fin k ⊕ Bool) :
    let p := choiceAddress D H.skeleton a
    let o : TreeAddress H.vertices := (H.skeleton.terminal i,1)
    nativeTestedMeet (A.oldFresh i a) u v =
      pairedContactTable H o p (addressMeet H.skeleton o p) (addressMeet H.skeleton p o) u v := by
  apply raw_of_table
  exact fun j => oldFresh_contactTable D _ i a ha (geo.2.1 i a ha) _ j u v

public theorem future_native_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (a : AddressChoice H.vertices) (w : ℝ) (ha : legalChoice D H.skeleton a) (hw : w ∈ Ioo 0 (1-D.s))
    (active : (choiceAddress D H.skeleton a).2 < freeQuantile D w)
    (u v : Fin k ⊕ Bool) :
    let p := choiceAddress D H.skeleton a
    nativeTestedMeet (A.branch a w) u v =
      pairedContactTable H p p (freeQuantile D w) (freeQuantile D w) u v := by
  apply raw_of_table
  exact fun j => future_contactTable D _ a w ha (geo.2.2.2.2.1 a w ha hw active) _ j u v

open private vertexMeet_old_pair nativeMeet_eq_vertexMeet from SKUpper.MarkedAdapters.RoundedRankGeometryV4

public theorem oldPair_native_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (i l : Fin k) (ne : i ≠ l) (u v : Fin k ⊕ Bool) :
    let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
    nativeTestedMeet (A.oldPair i l ne) u v =
      addressMeet H.skeleton (H.skeleton.terminal (owner u),1) (H.skeleton.terminal (owner v),1) := by
  let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
  let B := A.oldPair i l ne
  have role (w : Fin k ⊕ Bool) : testedLabel B w = B.keep.spin (owner w) := by
    cases w with
    | inl w => rfl
    | inr b => cases b
               · exact (geo.1 i l ne).1
               · exact (geo.1 i l ne).2.1
  unfold nativeTestedMeet
  rw [nativeMeet_eq_vertexMeet,role,role,vertexMeet_old_pair]

end SKUpper.Route.MarkedHeat
