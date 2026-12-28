module
public import SKUpper.Route.Marked.SingleSeparateFirstChildren
public import SKUpper.Route.Marked.SingleSeparateCurrentCut
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Assemblies.III.RouteEarlierFirstCurrentContacts
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

namespace SKUpper.Route.SingleSeparatePlacement

open private taggedCutPairs_mem taggedCutPartSet_some taggedCutPartSet_none taggedInCutPart_unique
  from SKUpper.Route.TaggedMixedChildPlacement
open private through_child meet_gt anc_refl anc_levels legal_choice_addr
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
open private keptPairMeet terminalMeets_of_contraction from SKUpper.Assemblies.III.TaggedEarlierV3
open private EarlierFirstCurrentContacts.pairMeet_self from SKUpper.Assemblies.III.RouteEarlierFirstCurrentContacts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

inductive Endpoint (D : Trial) {k : ℕ} (H : HistoryTree k) (V : AddressedAppend H)
  | old (j : Fin k)
  | fresh (b : AddressChoice H.vertices) (legal : legalChoice D H.skeleton b)
      (z : Fin (V.after.vertices+1)) (located : Located V (choiceAddress D H.skeleton b) z)
      (f : Fin V.arity) (exit : FreshExit V z f)

namespace Endpoint

variable {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}

def address : Endpoint D H V → TreeAddress H.vertices
  | .old j => (H.skeleton.terminal j,1)
  | .fresh b _ _ _ _ _ => choiceAddress D H.skeleton b

def label : Endpoint D H V → Fin V.arity
  | .old j => V.keep.spin j
  | .fresh _ _ _ _ f _ => f

theorem legalAddress (E : Endpoint D H V) : SKUpper.legalAddress H.skeleton E.address := by
  cases E with
  | old j => exact Or.inl (H.skeleton.ends j).symm
  | fresh b legal _ _ _ _ => exact legal_choice_addr legal

theorem meet_old (E : Endpoint D H V) (j : Fin k) :
    pairMeet V.after.original (V.keep.spin j,E.label) =
      addressMeet H.skeleton (H.skeleton.terminal j,1) E.address := by
  cases E with
  | old i =>
    exact (keptPairMeet V j i).trans (terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ j i)
  | fresh b legal z loc f exit =>
    exact freshExit_old_pairMeet sameOriginalTerminal_of_contraction V _ (legal_choice_addr legal) z loc f exit j

def read (old : Fin (H.vertices+1) → Fin k → ℝ)
    (rank : Fin (H.vertices+1) → AddressChoice H.vertices → ℝ)
    (q : Fin (H.vertices+1)) : Endpoint D H V → Option (Fin (H.vertices+1)) → ℝ
  | .old j => currentOldEnds old j
  | .fresh b _ _ _ _ _ => currentRankEnds (D := D) H.skeleton q rank b

end Endpoint

private theorem through_of_part {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (s : Option (Fin (v+1))) (a : TreeAddress v) (hs : s ∈ taggedCutPartSet T q)
    (legal : legalAddress T a) (part : taggedInCutPart T q s a) :
    through T q a := by
  cases s with
  | none =>
    change a = (q,T.level q) at part
    rw [part]
    exact ⟨anc_refl T q,le_rfl⟩
  | some j => exact (through_child T legal ((taggedCutPartSet_some T q j).mp hs) part).1

theorem sourceMeet_gt_iff_child {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (a b : TreeAddress v) (s t : Option (Fin (v+1)))
    (as : s ∈ taggedCutPartSet T q) (bt : t ∈ taggedCutPartSet T q)
    (ha : legalAddress T a) (hb : legalAddress T b)
    (pa : taggedInCutPart T q s a) (pb : taggedInCutPart T q t b) :
    T.level q < addressMeet T a b ↔ ∃ i, s = some i ∧ t = some i := by
  rw [meet_gt T q ha hb (through_of_part T q s a as ha pa) (through_of_part T q t b bt hb pb)]
  constructor
  · rintro ⟨i,hi,hA,hB⟩
    have hs := (taggedCutPartSet_some T q i).mpr hi
    exact ⟨i,taggedInCutPart_unique T q as hs pa hA,taggedInCutPart_unique T q bt hs pb hB⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,(taggedCutPartSet_some T q i).mp as,pa,pb⟩

def placementKey {v : ℕ} (i : Fin 2) : Option (Fin (v+1)) → (Fin (v+1) ⊕ Fin 2)
  | none => .inr i
  | some c => .inl c

abbrev Role (k : ℕ) := Fin k ⊕ Fin 2

def roleLabel {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
    (E : Fin 2 → Endpoint D H V) : Role k → Fin V.arity
  | .inl j => V.keep.spin j
  | .inr r => (E r).label

def roleKey {k : ℕ} {H : HistoryTree k} {q : Fin (H.vertices+1)}
    (R : SingleFirstSeparateChildRoster H.skeleton q) (s : Fin 2 → Option (Fin (H.vertices+1))) :
    Role k → Fin (H.vertices+1) ⊕ Fin 2
  | .inl j => .inl (R.owner j).val
  | .inr r => placementKey r (s r)

private theorem pairMeet_self {k : ℕ} (G : OriginalTree k) (j : Fin k) :
    pairMeet G (j,j) = 1 := EarlierFirstCurrentContacts.pairMeet_self G j

private theorem placeKeys_ne {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (s t : Option (Fin (v+1))) (hp : (s,t) ∈ taggedCutPairs T q) :
    placementKey 0 s ≠ placementKey 1 t := by
  have h := ((taggedCutPairs_mem T q (s,t)).mp hp).2.2
  cases s <;> cases t <;> simp_all [placementKey]

theorem roleKey_eq_iff_strict
    {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
    (q : Fin (H.vertices+1)) (R : SingleFirstSeparateChildRoster H.skeleton q)
    (E : Fin 2 → Endpoint D H V) (s : Fin 2 → Option (Fin (H.vertices+1)))
    (hp : (s 0,s 1) ∈ taggedCutPairs H.skeleton q)
    (atPart : ∀ r, taggedInCutPart H.skeleton q (s r) (E r).address)
    (pair : pairMeet V.after.original ((E 0).label,(E 1).label) = H.skeleton.level q)
    (interior : H.skeleton.level q < 1) :
    ∀ i j, roleKey R s i = roleKey R s j ↔
      H.skeleton.level q < pairMeet V.after.original (roleLabel E i,roleLabel E j) := by
  let T := H.skeleton
  have partMem (r : Fin 2) : s r ∈ taggedCutPartSet T q := by
    have h := (taggedCutPairs_mem T q (s 0,s 1)).mp hp
    fin_cases r
    · exact h.1
    · exact h.2.1
  have oldMem (i : Fin k) : some (R.owner i).val ∈ taggedCutPartSet T q :=
    (taggedCutPartSet_some T q _).mpr (R.owner i).property
  have oldPart (i : Fin k) : taggedInCutPart T q (some (R.owner i).val) (T.terminal i,1) := R.reaches i
  have oldLegal (i : Fin k) : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have oldOld (i j : Fin k) :
      roleKey R s (.inl i) = roleKey R s (.inl j) ↔
        T.level q < pairMeet V.after.original (V.keep.spin i,V.keep.spin j) := by
    have e : pairMeet V.after.original (V.keep.spin i,V.keep.spin j) =
        addressMeet T (T.terminal i,1) (T.terminal j,1) :=
      (Endpoint.old j : Endpoint D H V).meet_old i
    rw [e]
    rw [sourceMeet_gt_iff_child T q _ _ _ _ (oldMem i) (oldMem j) (oldLegal i) (oldLegal j)
      (oldPart i) (oldPart j)]
    simp only [roleKey,Sum.inl.injEq,Option.some.injEq]
    exact ⟨fun e => ⟨(R.owner j).val,e,rfl⟩,fun ⟨l,hi,hj⟩ => hi.trans hj.symm⟩
  have oldNew (i : Fin k) (r : Fin 2) :
      roleKey R s (.inl i) = roleKey R s (.inr r) ↔
        T.level q < pairMeet V.after.original (V.keep.spin i,(E r).label) := by
    rw [(E r).meet_old i,sourceMeet_gt_iff_child T q _ _ _ _ (oldMem i) (partMem r)
      (oldLegal i) (E r).legalAddress (oldPart i) (atPart r)]
    cases h : s r with
    | none => simp [roleKey,h,placementKey]
    | some c =>
      simp only [roleKey,h,placementKey,Sum.inl.injEq,Option.some.injEq]
      exact ⟨fun e => ⟨c,e,rfl⟩,fun ⟨l,hi,hj⟩ => hi.trans hj.symm⟩
  have freshFresh (i j : Fin 2) :
      roleKey R s (.inr i) = roleKey R s (.inr j) ↔
        T.level q < pairMeet V.after.original ((E i).label,(E j).label) := by
    fin_cases i <;> fin_cases j
    · rw [pairMeet_self]
      exact iff_of_true rfl interior
    · change _ ↔ T.level q < pairMeet V.after.original ((E 0).label,(E 1).label)
      rw [pair]
      exact iff_of_false (placeKeys_ne T q _ _ hp) (lt_irrefl _)
    · change _ ↔ T.level q < pairMeet V.after.original ((E 1).label,(E 0).label)
      rw [show pairMeet V.after.original ((E 1).label,(E 0).label) =
          pairMeet V.after.original ((E 0).label,(E 1).label) from meetLevel_commV3 _ _ _ _,pair]
      exact iff_of_false (placeKeys_ne T q _ _ hp).symm (lt_irrefl _)
    · rw [pairMeet_self]
      exact iff_of_true rfl interior
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact oldOld i j
    | inr j => exact oldNew i j
  | inr i =>
    cases j with
    | inl j =>
      have meet : pairMeet V.after.original ((E i).label,V.keep.spin j) =
          pairMeet V.after.original (V.keep.spin j,(E i).label) := meetLevel_commV3 _ _ _ _
      change _ ↔ T.level q < pairMeet V.after.original ((E i).label,V.keep.spin j)
      rw [meet,← oldNew j i]
      exact eq_comm
    | inr j => exact freshFresh i j

end SKUpper.Route.SingleSeparatePlacement
