module
public import SKUpper.Route.Marked.ThirdNativeExtraContacts
import SKUpper.Assemblies.VI.ReservedCanonicalAttachmentSitesV12

@[expose] public section
noncomputable section
open FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

open SKUpper.Route (NativeThermalContacts nativeThermalMoveContacts readNativeThermalContacts_eq_move)

def WithinExtraChildPayment {D : Trial} {k : ℕ} (H : HistoryTree k)
    (z : Level) : WithinMove H.vertices k → Prop :=
  let hit := fun b => (choiceAddress D H.skeleton b).2 = z
  fun move => match move with
  | .oldPair .. => False
  | .oldFresh _ b | .branch b _ => HasOldMeet H z ∧ hit b
  | .same b => hit b
  | .separate b c => (HasOldMeet H z ∧ (hit b ∨ hit c)) ∨ (hit b ∧ hit c)

set_option maxHeartbeats 900000 in

theorem tripleMeet_after_within {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    {z : Level} (hz : z < 1) (h : HasTripleMeet (u.apply A).after.original z) :
    HasTripleMeet H.original z ∨ WithinExtraChildPayment (D := D) H z u := by
  let B := u.apply A
  let C := nativeThermalMoveContacts (D := D) H
  have left (i : Fin k) : pairMeet B.after.original (B.keep.spin i,B.first) = (C i u).first :=
    congrArg NativeThermalContacts.first (readNativeThermalContacts_eq_move A geo u hu i)
  have right (i : Fin k) : pairMeet B.after.original (B.keep.spin i,B.second) = (C i u).second :=
    congrArg NativeThermalContacts.second (readNativeThermalContacts_eq_move A geo u hu i)
  have fork (i : Fin k) : pairMeet B.after.original (B.first,B.second) = (C i u).fork :=
    congrArg NativeThermalContacts.fork (readNativeThermalContacts_eq_move A geo u hu i)
  have former (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (i j : Fin k)
      (hij : pairMeet H.original (i,j) = z)
      (hi : addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b) = z)
      (hj : addressMeet H.skeleton (H.skeleton.terminal j,1) (choiceAddress D H.skeleton b) = z) :
      HasTripleMeet H.original z ∨ (HasOldMeet H z ∧ (choiceAddress D H.skeleton b).2 = z) :=
    (tripleMeet_one_oldAnchor H (reservedLegalChoice_addressV9 D H.skeleton b hb) i j hij hi hj).imp_right
      (fun hit => ⟨⟨i,j,hij⟩,hit⟩)
  rcases tripleMeet_after_cases B hz h with old | ⟨i,j,hij,hside⟩ | ⟨i,hl,hr,hf⟩
  · exact Or.inl old
  · rcases hside with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rw [left i] at hl
      rw [left j] at hr
      cases u with
      | oldPair a b ne => exact Or.inl ⟨i,j,a,hij,hl,hr⟩
      | oldFresh a b => exact Or.inl ⟨i,j,a,hij,hl,hr⟩
      | separate b c =>
        exact (former b hu.1 i j hij hl hr).imp_right (fun hh => Or.inl ⟨hh.1,Or.inl hh.2⟩)
      | same b => exact (former b hu i j hij hl hr).imp_right And.right
      | branch b w => exact former b hu.1 i j hij hl hr
    · rw [right i] at hl
      rw [right j] at hr
      cases u with
      | oldPair a b ne => exact Or.inl ⟨i,j,b,hij,hl,hr⟩
      | oldFresh a b => exact former b hu i j hij hl hr
      | separate b c =>
        exact (former c hu.2 i j hij hl hr).imp_right (fun hh => Or.inl ⟨hh.1,Or.inr hh.2⟩)
      | same b => exact (former b hu i j hij hl hr).imp_right And.right
      | branch b w => exact former b hu.1 i j hij hl hr
  · rw [left i] at hl
    rw [right i] at hr
    rw [fork i] at hf
    cases u with
    | oldPair a b ne => exact Or.inl ⟨i,a,b,hl,hr,hf⟩
    | oldFresh a b => exact former b hu i a hl hr hf
    | separate b c =>
      exact tripleMeet_two_oldAnchors H (reservedLegalChoice_addressV9 D H.skeleton b hu.1)
        (reservedLegalChoice_addressV9 D H.skeleton c hu.2) i hl hr hf
    | same b => exact Or.inr hf
    | branch b w =>
      have strict := (SKUpper.Route.branch_nativeThermalContacts_strict b w hu i).1
      change (C i (.branch b w)).first < (C i (.branch b w)).fork at strict
      rw [hl,hf] at strict
      exact (lt_irrefl _ strict).elim

theorem no_tripleMeet_of_originals_higher {k : ℕ} {G : OriginalTree k} {z : Level}
    (higher : ∀ i j, z < pairMeet G (i,j)) : ¬ HasTripleMeet G z := by
  rintro ⟨i,j,_,h,_,_⟩
  exact (higher i j).ne h.symm

theorem tripleMeet_first_payment {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geoA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (B : AddressedSource D (u.apply A).after) (geoB : CanonicalAppendGeometry B)
    (v : WithinMove (u.apply A).after.vertices (u.apply A).arity)
    (hv : legalMove D (u.apply A).after.skeleton v)
    (C : AddressedSource D (v.apply B).after) (geoC : CanonicalAppendGeometry C)
    (w : WithinMove (v.apply B).after.vertices (v.apply B).arity)
    (hw : legalMove D (v.apply B).after.skeleton w)
    {z : Level} (hz : z < 1) (h0 : ¬ HasTripleMeet H.original z)
    (h : HasTripleMeet (w.apply C).after.original z) :
    WithinExtraChildPayment (D := D) H z u ∨
      WithinExtraChildPayment (D := D) (u.apply A).after z v ∨
      WithinExtraChildPayment (D := D) (v.apply B).after z w := by
  rcases tripleMeet_after_within C geoC w hw hz h with h2 | h2
  · rcases tripleMeet_after_within B geoB v hv hz h2 with h1 | h1
    · exact Or.inl ((tripleMeet_after_within A geoA u hu hz h1).resolve_left h0)
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

end SKUpper.Route.MarkedHeat.ThirdNative
