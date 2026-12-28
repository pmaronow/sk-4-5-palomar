module
public import SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1
import SKUpper.Route.Marked.ClockAddressPairGeometry
import SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

open private SKUpper.terminalAbove from SKUpper.Assemblies.III.CrossedReuseRanks
open private SKUpper.Route.pairMeet_keepAppend SKUpper.Route.legalAddress_lower
  SKUpper.Route.legalAddress_upper SKUpper.Route.terminalTop_legal
  from SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1

def HasTripleMeet {k : ℕ} (G : OriginalTree k) (z : Level) : Prop :=
  ∃ a b c, pairMeet G (a,b) = z ∧ pairMeet G (a,c) = z ∧ pairMeet G (b,c) = z

def HasOldMeet {k : ℕ} (H : HistoryTree k) (z : Level) : Prop :=
  ∃ a b, pairMeet H.original (a,b) = z

private theorem pairMeet_flip {k : ℕ} (G : OriginalTree k) (a b : Fin k) :
    pairMeet G (a,b) = pairMeet G (b,a) := Marked.meetLevel_commV3 _ _ _ _

private theorem pairMeet_diag {k : ℕ} (G : OriginalTree k) (a : Fin k) :
    pairMeet G (a,a) = 1 := by
  rw [pairMeet, meetLevel, observationCommonLevel_self, G.schedule.2.1]

theorem tripleMeet_after_cases {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {z : Level} (hz : z < 1) (h : HasTripleMeet B.after.original z) :
    HasTripleMeet H.original z ∨
      (∃ i j, pairMeet H.original (i,j) = z ∧
        ((pairMeet B.after.original (B.keep.spin i,B.first) = z ∧
          pairMeet B.after.original (B.keep.spin j,B.first) = z) ∨
         (pairMeet B.after.original (B.keep.spin i,B.second) = z ∧
          pairMeet B.after.original (B.keep.spin j,B.second) = z))) ∨
      (∃ i, pairMeet B.after.original (B.keep.spin i,B.first) = z ∧
        pairMeet B.after.original (B.keep.spin i,B.second) = z ∧
        pairMeet B.after.original (B.first,B.second) = z) := by
  obtain ⟨a,b,c,hab,hac,hbc⟩ := h
  have flip (i j : Fin B.arity) (h : pairMeet B.after.original (i,j) = z) :
      pairMeet B.after.original (j,i) = z := (pairMeet_flip _ _ _).trans h
  rcases B.exhaustive a with ⟨i,rfl⟩ | rfl | rfl <;>
    rcases B.exhaustive b with ⟨j,rfl⟩ | rfl | rfl <;>
    rcases B.exhaustive c with ⟨l,rfl⟩ | rfl | rfl <;>
    try simp only [pairMeet_keepAppend] at hab hac hbc
  all_goals
    first
    | exact (hz.ne (show (1 : Level) = z by simpa only [pairMeet_diag] using hab).symm).elim
    | exact (hz.ne (show (1 : Level) = z by simpa only [pairMeet_diag] using hac).symm).elim
    | exact (hz.ne (show (1 : Level) = z by simpa only [pairMeet_diag] using hbc).symm).elim
    | exact Or.inl ⟨_,_,_,hab,hac,hbc⟩
    | exact Or.inr (Or.inl ⟨_,_,hab,Or.inl ⟨hac,hbc⟩⟩)
    | exact Or.inr (Or.inl ⟨_,_,hab,Or.inr ⟨hac,hbc⟩⟩)
    | exact Or.inr (Or.inl ⟨_,_,hac,Or.inl ⟨hab,flip _ _ hbc⟩⟩)
    | exact Or.inr (Or.inl ⟨_,_,hac,Or.inr ⟨hab,flip _ _ hbc⟩⟩)
    | exact Or.inr (Or.inl ⟨_,_,hbc,Or.inl ⟨flip _ _ hab,flip _ _ hac⟩⟩)
    | exact Or.inr (Or.inl ⟨_,_,hbc,Or.inr ⟨flip _ _ hab,flip _ _ hac⟩⟩)
    | exact Or.inr (Or.inr ⟨_,hab,hac,hbc⟩)
    | exact Or.inr (Or.inr ⟨_,hac,hab,flip _ _ hbc⟩)
    | exact Or.inr (Or.inr ⟨_,flip _ _ hab,hbc,hac⟩)
    | exact Or.inr (Or.inr ⟨_,hbc,flip _ _ hab,flip _ _ hac⟩)
    | exact Or.inr (Or.inr ⟨_,flip _ _ hac,flip _ _ hbc,hab⟩)
    | exact Or.inr (Or.inr ⟨_,flip _ _ hbc,flip _ _ hac,flip _ _ hab⟩)

private theorem clipAnchors {k : ℕ} (H : HistoryTree k) {a b : TreeAddress H.vertices}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b) {i j : Fin k}
    (hi : onAncestry H.skeleton a.1 (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton b.1 (H.skeleton.terminal j)) :
    addressMeet H.skeleton a b = min (min a.2 b.2) (pairMeet H.original (i,j)) := by
  rw [addressMeet_eq_clip_descendant_contact H.skeleton a b _ _ hi hj
      (legalAddress_lower ha) (legalAddress_upper ha) (legalAddress_lower hb) (legalAddress_upper hb),
    H.skeleton.ends i, H.skeleton.ends j]
  rw [show pairMeet H.original (i,j) = addressMeet H.skeleton
      (H.skeleton.terminal i,1) (H.skeleton.terminal j,1) from
    sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j]

private theorem terminalClip {k : ℕ} (H : HistoryTree k) {a : TreeAddress H.vertices}
    (ha : legalAddress H.skeleton a) (i : Fin k) {j : Fin k}
    (hj : onAncestry H.skeleton a.1 (H.skeleton.terminal j)) :
    addressMeet H.skeleton (H.skeleton.terminal i,1) a = min a.2 (pairMeet H.original (i,j)) := by
  rw [clipAnchors H (terminalTop_legal H.skeleton i) ha (Subdivision.ancestry_refl _ _) hj]
  rw [min_eq_right (show a.2 ≤ (1 : Level) from a.2.property.2)]

private theorem meet_of_highClip {x y z : Level} (hx : z < x) (h : min x y = z) : y = z := by
  rcases le_total x y with hxy | hyx
  · exact (hx.ne' ((min_eq_left hxy).symm.trans h)).elim
  · exact (min_eq_right hyx).symm.trans h

theorem tripleMeet_one_oldAnchor {k : ℕ} (H : HistoryTree k)
    {a : TreeAddress H.vertices} (ha : legalAddress H.skeleton a) (i j : Fin k) {z : Level}
    (ij : pairMeet H.original (i,j) = z)
    (ia : addressMeet H.skeleton (H.skeleton.terminal i,1) a = z)
    (ja : addressMeet H.skeleton (H.skeleton.terminal j,1) a = z) :
    HasTripleMeet H.original z ∨ a.2 = z := by
  obtain ⟨l, hl⟩ := terminalAbove H.skeleton a.1
  rw [terminalClip H ha i hl] at ia
  rw [terminalClip H ha j hl] at ja
  have hz : z ≤ a.2 := ia ▸ min_le_left _ _
  rcases hz.lt_or_eq with hh | hh
  · exact Or.inl ⟨i,j,l,ij,meet_of_highClip hh ia,meet_of_highClip hh ja⟩
  · exact Or.inr hh.symm

theorem tripleMeet_two_oldAnchors {k : ℕ} (H : HistoryTree k)
    {a b : TreeAddress H.vertices} (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (i : Fin k) {z : Level}
    (ia : addressMeet H.skeleton (H.skeleton.terminal i,1) a = z)
    (ib : addressMeet H.skeleton (H.skeleton.terminal i,1) b = z)
    (ab : addressMeet H.skeleton a b = z) :
    HasTripleMeet H.original z ∨
      (HasOldMeet H z ∧ (a.2 = z ∨ b.2 = z)) ∨ (a.2 = z ∧ b.2 = z) := by
  obtain ⟨j, hj⟩ := terminalAbove H.skeleton a.1
  obtain ⟨l, hl⟩ := terminalAbove H.skeleton b.1
  rw [terminalClip H ha i hj] at ia
  rw [terminalClip H hb i hl] at ib
  rw [clipAnchors H ha hb hj hl] at ab
  have hza : z ≤ a.2 := ia ▸ min_le_left _ _
  have hzb : z ≤ b.2 := ib ▸ min_le_left _ _
  rcases hza.lt_or_eq with sa | ea <;> rcases hzb.lt_or_eq with sb | eb
  · exact Or.inl ⟨i,j,l,meet_of_highClip sa ia,meet_of_highClip sb ib,
      meet_of_highClip (lt_min sa sb) ab⟩
  · exact Or.inr (Or.inl ⟨⟨i,j,meet_of_highClip sa ia⟩,Or.inr eb.symm⟩)
  · exact Or.inr (Or.inl ⟨⟨i,l,meet_of_highClip sb ib⟩,Or.inl ea.symm⟩)
  · exact Or.inr (Or.inr ⟨ea.symm,eb.symm⟩)

end SKUpper.Route.MarkedHeat.ThirdNative
