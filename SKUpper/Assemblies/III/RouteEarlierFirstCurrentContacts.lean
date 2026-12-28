module
public import SKUpper.Assemblies.III.RouteEarlierFirstEndpointContacts
import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked FourPapersCommon
open scoped Classical

namespace SKUpper.Route.EarlierFirstCurrentContacts

open EarlierFirstLaterSubtree (KeptLaterSubtree)
open EarlierFirstLaterRankLaw (laterRanks keepRank)
open EarlierFirstLaterSignedRows (laterNames keptMove onLaterRows)
open EarlierFirstEndpointContacts (keptRank_legal_point oldFresh_contact freshFresh_contact)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

def OnLaterCurrent {D : Trial} {k : ℕ} (H : HistoryTree k) (t : Fin (H.vertices+1)) :
    WithinMove H.vertices k → Prop
  | .oldPair i j _ => onAncestry H.skeleton t (H.skeleton.terminal i) ∧ onAncestry H.skeleton t (H.skeleton.terminal j)
  | .oldFresh i b => onAncestry H.skeleton t (H.skeleton.terminal i) ∧ b ∈ laterRanks D H.skeleton t
  | .separate a b => a ∈ laterRanks D H.skeleton t ∧ b ∈ laterRanks D H.skeleton t
  | .same a => a ∈ laterRanks D H.skeleton t
  | .branch _ _ => False

theorem onLaterRows_eq_if {D : Trial} {k : ℕ} (H : HistoryTree k) (t : Fin (H.vertices+1))
    (F : WithinMove H.vertices k → ℝ) (v : WithinMove H.vertices k) :
    onLaterRows (D := D) H t F v = if OnLaterCurrent (D := D) H t v then F v else 0 := by
  cases v <;> simp [onLaterRows,OnLaterCurrent,laterNames]

theorem legal_keptMove_of_laterCurrent {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {t : Fin (H.vertices+1)} (h : KeptLaterSubtree B t)
    (v : WithinMove H.vertices k) (hv : legalMove D H.skeleton v)
    (hLater : OnLaterCurrent (D := D) H t v) :
    legalMove D B.after.skeleton (keptMove B v) := by
  cases v with
  | oldPair _ _ _ => trivial
  | oldFresh i b => exact (keptRank_legal_point h b hv hLater.2).1
  | separate a b => exact ⟨(keptRank_legal_point h a hv.1 hLater.1).1,(keptRank_legal_point h b hv.2 hLater.2).1⟩
  | same a => exact (keptRank_legal_point h a hv hLater).1
  | branch _ _ => exact hLater.elim

structure SameContacts {k l : ℕ} (G : OriginalTree k) (J : OriginalTree l)
    {I : Type*} (f : I → Fin k) (g : I → Fin l) : Prop where
  sameLabel : ∀ i j, f i = f j ↔ g i = g j
  sameMeet : ∀ i j, pairMeet G (f i,f j) = pairMeet J (g i,g j)

theorem SameContacts.comp {k l : ℕ} {G : OriginalTree k} {J : OriginalTree l}
    {I E : Type*} {f : I → Fin k} {g : I → Fin l} (h : SameContacts G J f g)
    (e : E → I) : SameContacts G J (f ∘ e) (g ∘ e) :=
  ⟨fun i j => h.sameLabel (e i) (e j),fun i j => h.sameMeet (e i) (e j)⟩

def addLabel {k : ℕ} {I : Type*} (f : I → Fin k) (a : Fin k) : Option I → Fin k
  | some i => f i
  | none => a

private theorem pairMeet_self {k : ℕ} (G : OriginalTree k) (i : Fin k) :
    pairMeet G (i,i) = 1 := by
  rw [pairMeet,meetLevel,observationCommonLevel_self,G.schedule.2.1]

theorem SameContacts.extend {k l : ℕ} {G : OriginalTree k} {J : OriginalTree l}
    {I : Type*} {f : I → Fin k} {g : I → Fin l} (h : SameContacts G J f g)
    (a : Fin k) (b : Fin l) (h₁ : ∀ i, f i ≠ a) (h₂ : ∀ i, g i ≠ b)
    (h₃ : ∀ i, pairMeet G (a,f i) = pairMeet J (b,g i)) :
    SameContacts G J (addLabel f a) (addLabel g b) := by
  constructor
  · intro i j
    cases i <;> cases j
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    · simp only [addLabel,Ne.symm (h₁ _),Ne.symm (h₂ _)]
    · simp only [addLabel,h₁,h₂]
    · exact h.sameLabel _ _
  · intro i j
    cases i <;> cases j
    · simp only [addLabel,pairMeet_self]
    · exact h₃ _
    · exact (Marked.meetLevel_commV3 _ _ _ _).trans
        ((h₃ _).trans (Marked.meetLevel_commV3 _ _ _ _))
    · exact h.sameMeet _ _

def currentNames {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (Z : AddressedAppend B.after) : Sum (Fin k) Bool → Fin Z.arity
  | .inl i => Z.keep.spin (B.keep.spin i)
  | .inr false => Z.first
  | .inr true => Z.second

private theorem coreOldContacts {k : ℕ} {H : HistoryTree k} (B C : AddressedAppend H)
    (X : AddressedAppend B.after) (Y : AddressedAppend C.after) :
    SameContacts X.after.original Y.after.original
      (X.keep.spin ∘ B.keep.spin) (Y.keep.spin ∘ C.keep.spin) := by
  constructor
  · intro i j
    exact (((X.keep.spin_injective.comp B.keep.spin_injective).eq_iff)).trans
      ((Y.keep.spin_injective.comp C.keep.spin_injective).eq_iff).symm
  · intro i j
    exact (pairMeet_keep X _ _).trans ((pairMeet_keep B _ _).trans
      ((pairMeet_keep Y _ _).trans (pairMeet_keep C _ _)).symm)

private theorem freshSiteContacts {k : ℕ} {H : HistoryTree k} (B C : AddressedAppend H)
    (X : AddressedAppend B.after) (Y : AddressedAppend C.after)
    (a : TreeAddress H.vertices) (ha : legalAddress H.skeleton a)
    {x : Fin X.arity} {y : Fin Y.arity} {u : Fin (X.after.vertices+1)} {v : Fin (Y.after.vertices+1)}
    (hx : Located X (B.keep.point a) u) (hy : Located Y (C.keep.point a) v)
    (ex : FreshExit X u x) (ey : FreshExit Y v y) (i : Fin k) :
    pairMeet X.after.original (x,X.keep.spin (B.keep.spin i)) =
      pairMeet Y.after.original (y,Y.keep.spin (C.keep.spin i)) := by
  rw [oldFresh_contact X (B.keep.legality a ha) hx ex,
    oldFresh_contact Y (C.keep.legality a ha) hy ey]
  change addressMeet B.after.skeleton (B.keep.point a) (atVertex B.after.skeleton (B.after.skeleton.terminal (B.keep.spin i))) =
    addressMeet C.after.skeleton (C.keep.point a) (atVertex C.after.skeleton (C.after.skeleton.terminal (C.keep.spin i)))
  have keepOldPoint (E : AddressedAppend H) :
      E.keep.point (atVertex H.skeleton (H.skeleton.terminal i)) =
        atVertex E.after.skeleton (E.after.skeleton.terminal (E.keep.spin i)) := by
    unfold atVertex
    rw [E.keep.keep_vertex,E.keep.terminals]
  rw [← keepOldPoint B,← keepOldPoint C,B.keep.ancestry _ _ ha (vertex_legal _ _),
    C.keep.ancestry _ _ ha (vertex_legal _ _)]

private theorem oneFreshContacts {k : ℕ} {H : HistoryTree k} (B C : AddressedAppend H)
    (X : AddressedAppend B.after) (Y : AddressedAppend C.after)
    (a : TreeAddress H.vertices) (ha : legalAddress H.skeleton a)
    {u : Fin (X.after.vertices+1)} {v : Fin (Y.after.vertices+1)}
    (hx : Located X (B.keep.point a) u) (hy : Located Y (C.keep.point a) v)
    (ex : FreshExit X u X.second) (ey : FreshExit Y v Y.second) (i : Fin k)
    (ox : X.first = X.keep.spin (B.keep.spin i)) (oy : Y.first = Y.keep.spin (C.keep.spin i)) :
    SameContacts X.after.original Y.after.original (currentNames B X) (currentNames C Y) := by
  let e : Sum (Fin k) Bool → Option (Fin k)
    | .inl j => some j
    | .inr false => some i
    | .inr true => none
  have h := ((coreOldContacts B C X Y).extend X.second Y.second
    (fun j => ex.1 (B.keep.spin j)) (fun j => ey.1 (C.keep.spin j))
    (freshSiteContacts B C X Y a ha hx hy ex ey)).comp e
  have hX : addLabel (X.keep.spin ∘ B.keep.spin) X.second ∘ e = currentNames B X := by
    funext j
    rcases j with j | (_ | _)
    · rfl
    · exact ox.symm
    · rfl
  have hY : addLabel (Y.keep.spin ∘ C.keep.spin) Y.second ∘ e = currentNames C Y := by
    funext j
    rcases j with j | (_ | _)
    · rfl
    · exact oy.symm
    · rfl
  rwa [hX,hY] at h

private theorem twoFreshContacts {k : ℕ} {H : HistoryTree k} (B C : AddressedAppend H)
    (X : AddressedAppend B.after) (Y : AddressedAppend C.after)
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    {u₀ u₁ : Fin (X.after.vertices+1)} {v₀ v₁ : Fin (Y.after.vertices+1)}
    (hx₀ : Located X (B.keep.point a) u₀) (hy₀ : Located Y (C.keep.point a) v₀)
    (hx₁ : Located X (B.keep.point b) u₁) (hy₁ : Located Y (C.keep.point b) v₁)
    (ex₀ : FreshExit X u₀ X.first) (ey₀ : FreshExit Y v₀ Y.first)
    (ex₁ : FreshExit X u₁ X.second) (ey₁ : FreshExit Y v₁ Y.second)
    (dfX : DistinctExitFields X u₀ u₁) (dfY : DistinctExitFields Y v₀ v₁) :
    SameContacts X.after.original Y.after.original (currentNames B X) (currentNames C Y) := by
  let f := X.keep.spin ∘ B.keep.spin
  let g := Y.keep.spin ∘ C.keep.spin
  have hOne : SameContacts X.after.original Y.after.original (addLabel f X.first) (addLabel g Y.first) :=
    (coreOldContacts B C X Y).extend X.first Y.first
      (fun j => ex₀.1 (B.keep.spin j)) (fun j => ey₀.1 (C.keep.spin j))
      (freshSiteContacts B C X Y a ha hx₀ hy₀ ex₀ ey₀)
  have hx (i : Option (Fin k)) : addLabel f X.first i ≠ X.second := by
    cases i with
    | none => exact X.distinct
    | some j => exact ex₁.1 (B.keep.spin j)
  have hy (i : Option (Fin k)) : addLabel g Y.first i ≠ Y.second := by
    cases i with
    | none => exact Y.distinct
    | some j => exact ey₁.1 (C.keep.spin j)
  have hm (i : Option (Fin k)) :
      pairMeet X.after.original (X.second,addLabel f X.first i) =
        pairMeet Y.after.original (Y.second,addLabel g Y.first i) := by
    cases i with
    | some j => exact freshSiteContacts B C X Y b hb hx₁ hy₁ ex₁ ey₁ j
    | none =>
      change pairMeet X.after.original (X.second,X.first) = pairMeet Y.after.original (Y.second,Y.first)
      rw [show pairMeet X.after.original (X.second,X.first) =
        pairMeet X.after.original (X.first,X.second) from Marked.meetLevel_commV3 _ _ _ _,
        show pairMeet Y.after.original (Y.second,Y.first) =
        pairMeet Y.after.original (Y.first,Y.second) from Marked.meetLevel_commV3 _ _ _ _,
        freshFresh_contact X (B.keep.legality a ha) (B.keep.legality b hb) hx₀ hx₁ ex₀ ex₁ dfX,
        freshFresh_contact Y (C.keep.legality a ha) (C.keep.legality b hb) hy₀ hy₁ ey₀ ey₁ dfY,
        B.keep.ancestry _ _ ha hb,C.keep.ancestry _ _ ha hb]
  let e : Sum (Fin k) Bool → Option (Option (Fin k))
    | .inl j => some (some j)
    | .inr false => some none
    | .inr true => none
  have hX : addLabel (addLabel f X.first) X.second ∘ e = currentNames B X := by
    funext j
    rcases j with j | (_ | _) <;> rfl
  have hY : addLabel (addLabel g Y.first) Y.second ∘ e = currentNames C Y := by
    funext j
    rcases j with j | (_ | _) <;> rfl
  simpa only [hX,hY] using (hOne.extend X.second Y.second hx hy hm).comp e

theorem retainedCurrent_contacts {D : Trial} {k : ℕ} {H : HistoryTree k} {t : Fin (H.vertices+1)}
    {B C : AddressedAppend H} (hB : KeptLaterSubtree B t) (hC : KeptLaterSubtree C t)
    {S : AddressedSource D B.after} {T : AddressedSource D C.after}
    (gS : CanonicalAppendGeometry S) (gT : CanonicalAppendGeometry T)
    (v : WithinMove H.vertices k) (hv : legalMove D H.skeleton v)
    (ht : OnLaterCurrent (D := D) H t v) :
    let X := (keptMove B v).apply S
    let Y := (keptMove C v).apply T
    SameContacts X.after.original Y.after.original (currentNames B X) (currentNames C Y) := by
  intro X Y
  cases v with
  | branch _ _ => exact ht.elim
  | oldPair i j hij =>
    have hX := gS.1 (B.keep.spin i) (B.keep.spin j) (fun e => hij (B.keep.spin_injective e))
    have hY := gT.1 (C.keep.spin i) (C.keep.spin j) (fun e => hij (C.keep.spin_injective e))
    let e : Sum (Fin k) Bool → Fin k
      | .inl r => r
      | .inr false => i
      | .inr true => j
    have eqX : (X.keep.spin ∘ B.keep.spin) ∘ e = currentNames B X := by
      funext r
      rcases r with r | (_ | _)
      · rfl
      · exact hX.1.symm
      · exact hX.2.1.symm
    have eqY : (Y.keep.spin ∘ C.keep.spin) ∘ e = currentNames C Y := by
      funext r
      rcases r with r | (_ | _)
      · rfl
      · exact hY.1.symm
      · exact hY.2.1.symm
    simpa only [eqX,eqY] using (coreOldContacts B C X Y).comp e
  | oldFresh i a =>
    obtain ⟨hx,eX⟩ := keptRank_legal_point hB a hv ht.2
    obtain ⟨hy,eY⟩ := keptRank_legal_point hC a hv ht.2
    obtain ⟨u,hu,ox,ex,_,_⟩ := gS.2.1 (B.keep.spin i) (keepRank B a) hx
    obtain ⟨v,hv',oy,ey,_,_⟩ := gT.2.1 (C.keep.spin i) (keepRank C a) hy
    exact oneFreshContacts B C X Y _ (legal_choice_addr hv) (eX ▸ hu) (eY ▸ hv') ex ey i ox oy
  | separate a b =>
    obtain ⟨hx₀,eX₀⟩ := keptRank_legal_point hB a hv.1 ht.1
    obtain ⟨hy₀,eY₀⟩ := keptRank_legal_point hC a hv.1 ht.1
    obtain ⟨hx₁,eX₁⟩ := keptRank_legal_point hB b hv.2 ht.2
    obtain ⟨hy₁,eY₁⟩ := keptRank_legal_point hC b hv.2 ht.2
    obtain ⟨u₀,u₁,hu₀,hu₁,ex₀,ex₁,dfX,_,_⟩ := gS.2.2.1 (keepRank B a) (keepRank B b) hx₀ hx₁
    obtain ⟨v₀,v₁,hv₀,hv₁,ey₀,ey₁,dfY,_,_⟩ := gT.2.2.1 (keepRank C a) (keepRank C b) hy₀ hy₁
    exact twoFreshContacts B C X Y _ _ (legal_choice_addr hv.1) (legal_choice_addr hv.2)
      (eX₀ ▸ hu₀) (eY₀ ▸ hv₀) (eX₁ ▸ hu₁) (eY₁ ▸ hv₁) ex₀ ey₀ ex₁ ey₁ dfX dfY
  | same a =>
    obtain ⟨hx,eX⟩ := keptRank_legal_point hB a hv ht
    obtain ⟨hy,eY⟩ := keptRank_legal_point hC a hv ht
    obtain ⟨u,hu,ex₀,ex₁,dfX,_,_⟩ := gS.2.2.2.1 (keepRank B a) hx
    obtain ⟨v,hv',ey₀,ey₁,dfY,_,_⟩ := gT.2.2.2.1 (keepRank C a) hy
    exact twoFreshContacts B C X Y _ _ (legal_choice_addr hv) (legal_choice_addr hv)
      (eX ▸ hu) (eY ▸ hv') (eX ▸ hu) (eY ▸ hv') ex₀ ey₀ ex₁ ey₁ dfX dfY

end SKUpper.Route.EarlierFirstCurrentContacts
