module
public import SKUpper.Route.Marked.FiniteContactMeasures
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import SKUpper.Marked.SubdivisionAncestry
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.SourceConstruction
open MeasureTheory Set
open private sourceMesh_fixes_vertex from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private oldTerminal contactTable roundedAppendMeet appendLabel oldFresh_contactTable
  twoExit_contactTable future_contactTable choice_legalAddress from SKUpper.MarkedAdapters.RoundedRankLawV4

namespace SKUpper.Route.MarkedHeat

@[expose] public def retainedAddress {k : ℕ} (H : HistoryTree k) (j : ℕ)
    (a : TreeAddress H.vertices) : TreeAddress H.vertices :=
  (a.1,(sourceMesh H.original).round j a.2)

public theorem retainedAddress_meet {k : ℕ} (H : HistoryTree k) (j : ℕ)
    (a b : TreeAddress H.vertices) :
    (sourceMesh H.original).round j (addressMeet H.skeleton a b) =
      addressMeet H.skeleton (retainedAddress H j a) (retainedAddress H j b) := by
  let T := H.skeleton
  let M := sourceMesh H.original
  let U : Set ℝ := {r | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)}
  have hn : U.Nonempty := ⟨T.level 0,0,Subdivision.ancestry_root T _,Subdivision.ancestry_root T _,rfl⟩
  have hf : U.Finite := (Set.finite_range fun i => (T.level i : ℝ)).subset (by
    rintro _ ⟨i,_,_,rfl⟩; exact ⟨i,rfl⟩)
  obtain ⟨v,_,_,hv⟩ := hn.csSup_mem hf
  have hs : M.round j (projIcc 0 1 (by norm_num) (sSup U)) = projIcc 0 1 (by norm_num) (sSup U) := by
    rw [hv,projIcc_val]
    exact sourceMesh_fixes_vertex H v j
  by_cases he : a.1 = b.1
  · simpa only [addressMeet,retainedAddress,he,ite_true] using (show M.round j (min a.2 b.2) = min (M.round j a.2) (M.round j b.2) from (M.monotone j).map_min)
  by_cases hab : onAncestry H.skeleton a.1 b.1
  · simp only [addressMeet,retainedAddress,he,hab,ite_false,ite_true]
  by_cases hba : onAncestry H.skeleton b.1 a.1
  · simp only [addressMeet,retainedAddress,he,hab,hba,ite_false,ite_true]
  · simpa only [addressMeet,retainedAddress,he,hab,hba,ite_false] using hs

private theorem terminal_fixed {k : ℕ} (H : HistoryTree k) (j : ℕ) (i : Fin k) :
    retainedAddress H j (oldTerminal H i) = oldTerminal H i := by
  simp [retainedAddress,oldTerminal,RetainedMesh.one]

@[expose] public def pairedContactTable {k : ℕ} (H : HistoryTree k)
    (a b : TreeAddress H.vertices) (ab ba : Level) (u v : Fin k ⊕ Bool) : Level :=
  match u,v with
  | .inl i,.inl l => addressMeet H.skeleton (H.skeleton.terminal i,1) (H.skeleton.terminal l,1)
  | .inl i,.inr false => addressMeet H.skeleton (H.skeleton.terminal i,1) a
  | .inl i,.inr true => addressMeet H.skeleton (H.skeleton.terminal i,1) b
  | .inr false,.inl l => addressMeet H.skeleton a (H.skeleton.terminal l,1)
  | .inr true,.inl l => addressMeet H.skeleton b (H.skeleton.terminal l,1)
  | .inr false,.inr true => ab
  | .inr true,.inr false => ba
  | _,_ => 1

private theorem project_table {k : ℕ} (H : HistoryTree k) (j : ℕ)
    (a b : TreeAddress H.vertices) (ab ba : Level) (u v : Fin k ⊕ Bool) :
    (sourceMesh H.original).round j (contactTable H a b ab ba (u,v)) =
      pairedContactTable H (retainedAddress H j a) (retainedAddress H j b)
        ((sourceMesh H.original).round j ab) ((sourceMesh H.original).round j ba) u v := by
  rcases u with i | ( _ | _ ) <;> rcases v with l | ( _ | _ ) <;>
    simp only [contactTable,pairedContactTable,retainedAddress_meet,oldTerminal,RetainedMesh.one] <;> simp only [retainedAddress,RetainedMesh.one]

@[expose] public def testedLabel {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) :
    Fin k ⊕ Bool → Fin B.arity
  | .inl i => B.keep.spin i
  | .inr false => B.first
  | .inr true => B.second

@[expose] public def retainedTestedMeet {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (j : ℕ) (u v : Fin k ⊕ Bool) : Level :=
  let G := (sourceMesh H.original).tree B.after.original j
  meetLevel G.level (G.labels (testedLabel B u)) (G.labels (testedLabel B v))

private theorem label_eq {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (u : Fin k ⊕ Bool) :
    testedLabel B u = appendLabel B u := by rcases u with i | ( _ | _ ) <;> rfl

private theorem meet_eq {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (j : ℕ)
    (u v : Fin k ⊕ Bool) :
    retainedTestedMeet B j u v = roundedAppendMeet B (sourceMesh H.original) j u v := by
  simp only [retainedTestedMeet,roundedAppendMeet,label_eq]

public theorem separate_retained_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (j : ℕ)
    (a b : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b)
    (u v : Fin k ⊕ Bool) :
    let ra := retainedAddress H j (choiceAddress D H.skeleton a)
    let rb := retainedAddress H j (choiceAddress D H.skeleton b)
    retainedTestedMeet (A.separate a b) j u v =
      pairedContactTable H ra rb (addressMeet H.skeleton ra rb) (addressMeet H.skeleton rb ra) u v := by
  obtain ⟨_,_,la,lb,e₁,e₂,distinct,_,_⟩ := geo.2.2.1 a b ha hb
  rw [meet_eq,twoExit_contactTable _ (choice_legalAddress ha) (choice_legalAddress hb) la lb e₁ e₂ distinct,
    project_table,retainedAddress_meet,retainedAddress_meet]

public theorem future_retained_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (j : ℕ)
    (a : AddressChoice H.vertices) (w : ℝ) (ha : legalChoice D H.skeleton a) (hw : w ∈ Ioo 0 (1-D.s))
    (active : (retainedAddress H j (choiceAddress D H.skeleton a)).2 < (sourceMesh H.original).round j (freeQuantile D w))
    (u v : Fin k ⊕ Bool) :
    let ra := retainedAddress H j (choiceAddress D H.skeleton a)
    let q := (sourceMesh H.original).round j (freeQuantile D w)
    retainedTestedMeet (A.branch a w) j u v = pairedContactTable H ra ra q q u v := by
  have lt := ((sourceMesh H.original).monotone j).reflect_lt active
  rw [meet_eq,future_contactTable D _ a w ha (geo.2.2.2.2.1 a w ha hw lt),project_table]

public theorem same_retained_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (j : ℕ)
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (u v : Fin k ⊕ Bool) :
    let ra := retainedAddress H j (choiceAddress D H.skeleton a)
    retainedTestedMeet (A.same a) j u v =
      pairedContactTable H ra ra (addressMeet H.skeleton ra ra) (addressMeet H.skeleton ra ra) u v := by
  obtain ⟨_,la,e₁,e₂,distinct,_,_⟩ := geo.2.2.2.1 a ha
  rw [meet_eq,twoExit_contactTable _ (choice_legalAddress ha) (choice_legalAddress ha) la la e₁ e₂ distinct,
    project_table,retainedAddress_meet]

public theorem oldFresh_retained_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (j : ℕ)
    (i : Fin k) (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (u v : Fin k ⊕ Bool) :
    let ra := retainedAddress H j (choiceAddress D H.skeleton a)
    let o : TreeAddress H.vertices := (H.skeleton.terminal i,1)
    retainedTestedMeet (A.oldFresh i a) j u v =
      pairedContactTable H o ra (addressMeet H.skeleton o ra) (addressMeet H.skeleton ra o) u v := by
  rw [meet_eq,oldFresh_contactTable D _ i a ha (geo.2.1 i a ha),project_table,
    retainedAddress_meet,retainedAddress_meet,terminal_fixed]
  rfl

open private vertexMeet_old_pair nativeMeet_eq_vertexMeet from SKUpper.MarkedAdapters.RoundedRankGeometryV4

public theorem oldPair_retained_contacts (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (j : ℕ)
    (i l : Fin k) (ne : i ≠ l) (u v : Fin k ⊕ Bool) :
    let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
    retainedTestedMeet (A.oldPair i l ne) j u v =
      addressMeet H.skeleton (H.skeleton.terminal (owner u),1) (H.skeleton.terminal (owner v),1) := by
  let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
  let B := A.oldPair i l ne
  have role (w : Fin k ⊕ Bool) : appendLabel B w = B.keep.spin (owner w) := by
    cases w with
    | inl w => rfl
    | inr b => cases b
               · exact (geo.1 i l ne).1
               · exact (geo.1 i l ne).2.1
  rw [meet_eq]
  change (sourceMesh H.original).round j (meetLevel B.after.original.level
    (B.after.original.labels (appendLabel B u)) (B.after.original.labels (appendLabel B v))) = _
  rw [nativeMeet_eq_vertexMeet,role u,role v,vertexMeet_old_pair]
  change (sourceMesh H.original).round j (addressMeet H.skeleton (oldTerminal H (owner u))
    (oldTerminal H (owner v))) = _
  rw [retainedAddress_meet,terminal_fixed,terminal_fixed]
  rfl

end SKUpper.Route.MarkedHeat
