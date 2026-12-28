module
public import SKUpper.Route.TaggedTiedFourFirstJetPrice
public import SKUpper.Route.TaggedTiedFourRankRoster
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route.TiedFirstRank

open TaggedEarlierV3 EarlierFirstLaterRankLaw
open private measurableSet_laterRanks from SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {D : Trial} {p : Level}

abbrev originalTag (A : protectedAppendsChoice D p p) : Fin (A.val.base.vertices+1) :=
  (A.val.base.contraction.point [.advance]).1

abbrev tagChoice (A : protectedAppendsChoice D p p) : AddressChoice A.val.base.vertices :=
  Sum.inl (originalTag A)

abbrev rankChoice (A : protectedAppendsChoice D p p) (i : Fin 4) (w : ℝ) :
    AddressChoice A.val.base.vertices :=
  Sum.inr (A.val.base.skeleton.terminal i,w)

abbrev cone (A : protectedAppendsChoice D p p) : Set (AddressChoice A.val.base.vertices) :=
  laterRanks D A.val.base.skeleton (originalTag A)

theorem measurableSet_cone (A : protectedAppendsChoice D p p) : MeasurableSet (cone A) :=
  measurableSet_laterRanks D A.val.base.skeleton (by decide : 0 < (4 : ℕ)) (originalTag A)

private theorem terminal_level (A : protectedAppendsChoice D p p) (i : Fin 4) :
    A.val.base.skeleton.level (A.val.base.skeleton.terminal i) = 1 :=
  A.val.base.skeleton.ends i

private theorem terminal_ne_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) : A.val.base.skeleton.terminal i ≠ originalTag A := by
  intro h
  have ht : A.val.base.skeleton.level (originalTag A) = p := (protectedTie_fourOriginalStar hp A).level
  rw [← h, terminal_level] at ht
  exact hp.2.ne (congrArg Subtype.val ht.symm)

private theorem tag_ancestor_terminal (A : protectedAppendsChoice D p p)
    (hp : p ∈ physicalInterior) (i : Fin 4) :
    onAncestry A.val.base.skeleton (originalTag A) (A.val.base.skeleton.terminal i) := by
  have h := Subdivision.ancestry_parent A.val.base.skeleton (A.val.base.skeleton.terminal i)
  rw [show A.val.base.skeleton.parent (A.val.base.skeleton.terminal i) = originalTag A
    from (protectedTie_fourOriginalStar hp A).parent i] at h
  exact h

private theorem terminal_not_ancestor_tag (A : protectedAppendsChoice D p p)
    (hp : p ∈ physicalInterior) (i : Fin 4) :
    ¬onAncestry A.val.base.skeleton (A.val.base.skeleton.terminal i) (originalTag A) := by
  intro h
  have hle := ancestry_level_le h
  rw [terminal_level, (protectedTie_fourOriginalStar hp A).level] at hle
  exact hp.2.not_ge hle

theorem tag_address (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior) :
    choiceAddress D A.val.base.skeleton (tagChoice A) = (originalTag A,p) :=
  congrArg (fun q => (originalTag A,q)) (protectedTie_fourOriginalStar hp A).level

theorem tag_in_cone (A : protectedAppendsChoice D p p) :
    tagChoice A ∈ cone A :=
  ⟨Subdivision.ancestry_refl _ _, le_rfl⟩

theorem rank_in_cone (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    rankChoice A i w ∈ cone A :=
  ⟨tag_ancestor_terminal A hp i, (protectedTie_fourOriginalStar hp A).level.symm ▸ hw.le⟩

theorem tag_endpoint (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior) :
    tiedFourFirstFreshEndpoint A (tagChoice A) = some .vertex := by
  simp only [tiedFourFirstFreshEndpoint,tag_address A hp,ite_true]

theorem rank_endpoint (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    tiedFourFirstFreshEndpoint A (rankChoice A i w) = some (.rank i w) := by
  have hge : choiceAddress D A.val.base.skeleton (rankChoice A i w) ≠ (originalTag A,p) :=
    fun e => hw.ne' (congrArg Prod.snd e)
  have hex : ∃ j, A.val.base.skeleton.terminal j = A.val.base.skeleton.terminal i := ⟨i,rfl⟩
  have hei : Classical.choose hex = i :=
    (show Function.Injective A.val.base.skeleton.terminal from (protectedTie_fourOriginalStar hp A).distinct)
      (Classical.choose_spec hex)
  unfold tiedFourFirstFreshEndpoint
  dsimp only
  rw [ite_eq_right hge]
  change (if h : ∃ j, A.val.base.skeleton.terminal j = A.val.base.skeleton.terminal i
    then some (TiedFourFirstEndpoint.rank (Classical.choose h) w) else none) = _
  rw [dite_eq_left hex,hei]

private theorem addressMeet_tag_arm (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) (q r : Level) :
    addressMeet A.val.base.skeleton (originalTag A,q) (A.val.base.skeleton.terminal i,r) = q := by
  simp only [addressMeet,(terminal_ne_tag A hp i).symm,
    tag_ancestor_terminal A hp i,ite_false,ite_true]

private theorem addressMeet_arm_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) (q r : Level) :
    addressMeet A.val.base.skeleton (A.val.base.skeleton.terminal i,r) (originalTag A,q) = q := by
  simp only [addressMeet,terminal_ne_tag A hp i,
    terminal_not_ancestor_tag A hp i,tag_ancestor_terminal A hp i,ite_false,ite_true]

theorem gate_oldFresh_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) : taggedTiedFirstBeforeGate A (.oldFresh i (tagChoice A)) := by
  change addressMeet _ (_ ,1) (choiceAddress D _ (tagChoice A)) = p
  rw [tag_address A hp,addressMeet_arm_tag A hp]

theorem gate_oldFresh_rank (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i j : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    taggedTiedFirstBeforeGate A (.oldFresh i (rankChoice A j w)) ↔ i ≠ j := by
  change addressMeet A.val.base.skeleton (A.val.base.skeleton.terminal i,1)
    (A.val.base.skeleton.terminal j,freeQuantile D w) = p ↔ _
  by_cases e : i = j
  · subst j
    rw [show addressMeet A.val.base.skeleton (A.val.base.skeleton.terminal i,1)
      (A.val.base.skeleton.terminal i,freeQuantile D w) = freeQuantile D w by
        simp only [addressMeet,ite_true]
        exact min_eq_right (freeQuantile D w).property.2]
    simp [hw.ne']
  · exact iff_of_true ((protectedTie_fourOriginalStar hp A).addressMeet e 1 (freeQuantile D w)) e

theorem gate_separate_tag_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior) :
    taggedTiedFirstBeforeGate A (.separate (tagChoice A) (tagChoice A)) := by
  refine ⟨?_,tag_in_cone A,tag_in_cone A⟩
  rw [tag_address A hp]
  simp only [addressMeet,ite_true,min_self]

theorem gate_separate_tag_rank (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    taggedTiedFirstBeforeGate A (.separate (tagChoice A) (rankChoice A i w)) := by
  refine ⟨?_,tag_in_cone A,rank_in_cone A hp i hw⟩
  rw [tag_address A hp]
  exact addressMeet_tag_arm A hp i p _

theorem gate_separate_rank_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    taggedTiedFirstBeforeGate A (.separate (rankChoice A i w) (tagChoice A)) := by
  refine ⟨?_,rank_in_cone A hp i hw,tag_in_cone A⟩
  rw [tag_address A hp]
  exact addressMeet_arm_tag A hp i p _

theorem gate_separate_rank_rank (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i j : Fin 4) {w z : ℝ} (hw : p < freeQuantile D w) (hz : p < freeQuantile D z) :
    taggedTiedFirstBeforeGate A (.separate (rankChoice A i w) (rankChoice A j z)) ↔ i ≠ j := by
  change addressMeet A.val.base.skeleton (A.val.base.skeleton.terminal i,freeQuantile D w)
    (A.val.base.skeleton.terminal j,freeQuantile D z) = p ∧ _ ∧ _ ↔ _
  rw [and_iff_left (show _ from ⟨rank_in_cone A hp i hw,rank_in_cone A hp j hz⟩)]
  by_cases e : i = j
  · subst j
    have h := lt_min hw hz
    simp only [addressMeet,ite_true,h.ne',ne_eq,not_true_eq_false]
  · exact iff_of_true ((protectedTie_fourOriginalStar hp A).addressMeet e (freeQuantile D w) (freeQuantile D z)) e

theorem gate_same_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior) :
    taggedTiedFirstBeforeGate A (.same (tagChoice A)) := tag_address A hp

theorem gate_same_rank (A : protectedAppendsChoice D p p) (i : Fin 4) {w : ℝ}
    (hw : p < freeQuantile D w) :
    ¬taggedTiedFirstBeforeGate A (.same (rankChoice A i w)) :=
  fun eq => hw.ne' (congrArg Prod.snd eq)

theorem gate_same_in_cone (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (a : AddressChoice A.val.base.vertices) (h : taggedTiedFirstBeforeGate A (.same a)) :
    a ∈ cone A := by
  change choiceAddress D A.val.base.skeleton a = (originalTag A,p) at h
  change onAncestry A.val.base.skeleton (originalTag A) (choiceAddress D _ a).1 ∧
    A.val.base.skeleton.level (originalTag A) ≤ (choiceAddress D _ a).2
  rw [h,(protectedTie_fourOriginalStar hp A).level]
  exact ⟨Subdivision.ancestry_refl _ _,le_rfl⟩

theorem gate_oldFresh_in_cone (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (i : Fin 4) (a : AddressChoice A.val.base.vertices)
    (ha : legalChoice D A.val.base.skeleton a)
    (h : taggedTiedFirstBeforeGate A (.oldFresh i a)) : a ∈ cone A := by
  let H := A.val.base
  let T := H.skeleton
  let t := originalTag A
  obtain ⟨z,_,_,_,hz,exhaust⟩ :=
    reservedProtectedTied_verticesV8 hp.1 hp.2 H A.property.1 A.property.2.1
  have star := protectedTie_fourOriginalStar hp A
  have hzt : z = t := (hz 0).symm.trans (star.parent 0)
  have hl := reservedLegalChoice_addressV9 D T a ha
  generalize hAddr : choiceAddress D T a = y
  rcases y with ⟨b,q⟩
  change legalAddress T (choiceAddress D T a) at hl
  change addressMeet T (T.terminal i,1) (choiceAddress D T a) = p at h
  change onAncestry T t (choiceAddress D T a).1 ∧ T.level t ≤ (choiceAddress D T a).2
  rw [hAddr] at hl h ⊢
  change onAncestry T t b ∧ T.level t ≤ q
  rcases exhaust b with rfl|hb|⟨j,rfl⟩
  · have hq : q = 0 := by
      change q = T.level 0 ∨ q ∈ Ioo (T.level (T.parent 0)) (T.level 0) at hl
      rw [T.rootLevel] at hl
      exact hl.elim id fun k => (k.2.not_ge q.property.1).elim
    have ne : T.terminal i ≠ 0 := by
      intro e
      have h1 := T.ends i
      rw [e,T.rootLevel] at h1
      have hc : (0 : ℝ) = 1 := congrArg Subtype.val h1
      norm_num at hc
    have na : ¬onAncestry T (T.terminal i) 0 := by
      intro g
      have k := ancestry_level_le g
      rw [T.ends,T.rootLevel] at k
      change (1 : ℝ) ≤ 0 at k
      norm_num at k
    rw [show addressMeet T (T.terminal i,1) (0,q) = q by
      simp only [addressMeet,ne,na,Subdivision.ancestry_root,ite_false,ite_true],hq] at h
    exact (hp.1.ne (congrArg Subtype.val h)).elim
  · have e : b = t := hb.trans hzt
    rw [e] at h ⊢
    change addressMeet A.val.base.skeleton (A.val.base.skeleton.terminal i,1) (originalTag A,q) = p at h
    rw [addressMeet_arm_tag A hp i q 1] at h
    exact ⟨Subdivision.ancestry_refl _ _,(star.level.trans h.symm).le⟩
  · have hq : p ≤ q := by
      change q = T.level (T.terminal j) ∨
        q ∈ Ioo (T.level (T.parent (T.terminal j))) (T.level (T.terminal j)) at hl
      rw [show T.parent (T.terminal j) = t from star.parent j,
        show T.level t = p from star.level,T.ends] at hl
      exact hl.elim (fun e => e ▸ hp.2.le) (fun e => e.1.le)
    exact ⟨tag_ancestor_terminal A hp j,star.level.symm ▸ hq⟩

end SKUpper.Route.TiedFirstRank
