module
public import SKUpper.Assemblies.VI.ReservedInvertibleClassTransportV14
public import SKUpper.Assemblies.VI.ReservedProtectedStrictBaseTransportV10
public import SKUpper.Marked.NativeSourceGeometry
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.Assemblies.VI.ReservedProtectedInitialMarkMatchV11

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

def ReservedInvertibleSinglePaddingTransportV15Statement : Prop :=
  ∀ {D : Trial} (A B : ConnectedAppends D 4) (a : TreeAddress B.base.vertices)
    (lo : B.base.skeleton.level (B.base.skeleton.parent a.1) < a.2)
    (hi : a.2 < B.base.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 A.base.skeleton (Subdivision.nativePromotion B.base a lo hi).after.skeleton)
    (_names : ∀ i, pre.spin i = i) (strict : Bool) (c : Fin 13)
    (_prior : ReservedMatchedMarksV11 strict pre) (_next : A.base.nextMark = B.base.nextMark),
    Nonempty (ReservedInvertibleClassTransportV14 D strict c A B)

private structure StrictStageMarks (H : HistoryTree 4) (early late : Fin (H.vertices+1)) : Prop where
  exactMarks : H.marks = [⟨0,none,early⟩,⟨1,none,late⟩] ∨
    H.marks = [⟨1,none,late⟩,⟨0,none,early⟩]
  next : H.nextMark = 2

private theorem StrictStageMarks.find {H : HistoryTree 4} {early late : Fin (H.vertices+1)}
    (M : StrictStageMarks H early late) (distinct : early ≠ late) (i : Fin (H.vertices+1)) :
    reservedMarkFindV11 true H.marks i =
      if early = i then some .earlier else if late = i then some .later else none := by
  rw [twoMarkFindV11 true _ ⟨0,none,early⟩ ⟨1,none,late⟩ M.exactMarks
    (fun e => (distinct e).elim)]
  rfl

private theorem StrictStageMarks.matchRelabel {H J : HistoryTree 4}
    {a b : Fin (H.vertices+1)} {c d : Fin (J.vertices+1)}
    (M : StrictStageMarks H a b) (N : StrictStageMarks J c d)
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (distinct : a ≠ b) (he : R.vertex a = c) (hl : R.vertex b = d) :
    ReservedMatchedMarksV11 true R := by
  have other : c ≠ d := fun e => distinct (R.vertex.injective (he.trans (e.trans hl.symm)))
  intro i
  rw [M.find distinct, N.find other, ← he, ← hl]
  simp only [R.vertex.apply_eq_iff_eq]

private theorem protectedStrict_marksV15 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (S : ReservedProtectedStrictShapeV10 A.val.base p q) :
    StrictStageMarks A.val.base S.early S.late := by
  obtain ⟨a,ha,an,ar,ap⟩ := A.property.2.1
  obtain ⟨b,hb,bn,br,bp⟩ := A.property.2.2.1
  have ea : a = ⟨0,none,S.early⟩ := by
    have hv : a.vertex = S.early := congrArg Prod.fst (ap.symm.trans S.earlyPoint)
    cases a
    simp_all
  have eb : b = ⟨1,none,S.late⟩ := by
    have hv : b.vertex = S.late := congrArg Prod.fst (bp.symm.trans S.latePoint)
    cases b
    simp_all
  refine ⟨?_,A.property.2.2.2⟩
  rw [← ea,← eb]
  apply list_two_namedV11 a b
    (fun e => (by decide : (0 : ℕ) ≠ 1) (an.symm.trans ((congrArg HistoryMark.name e).trans bn)))
    _ _ ha hb A.val.base.marksNodup
  intro x hx
  have h := A.val.base.marksBelow x hx
  rw [A.property.2.2.2] at h
  have name : x.name = 0 ∨ x.name = 1 := by omega
  exact name.imp (fun e => A.val.base.marksNamed x hx a ha (e.trans an.symm))
    (fun e => A.val.base.marksNamed x hx b hb (e.trans bn.symm))

private def identityRelabel {v k : ℕ} (T : MarkedSkeleton v k) : ReservedSkeletonRelabelV7 T T :=
  ⟨Equiv.refl _,Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private def stageAppends {D : Trial} {p q : Level} {hq : 0 < q} {hqp : q < p} {hp : p < 1}
    (R : ReservedStrictReferenceV10 D hq hqp hp) : ConnectedAppends D 4 :=
  SourceConstruction.connectedNative D R.history (by decide)

private structure StrictClassStage (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) where
  reference : ReservedStrictReferenceV10 D hq hqp hp
  marked : StrictStageMarks reference.history reference.graph.early reference.graph.late
  toBare : ∀ c : Fin 13, Nonempty (ReservedInvertibleClassTransportV14 D true c
    (stageAppends reference) (stageAppends (ReservedStrictReferenceV10.initial D hq hqp hp)))

namespace StrictClassStage

private def initial (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    StrictClassStage D hq hqp hp := by
  let R := ReservedStrictReferenceV10.initial D hq hqp hp
  let A := stageAppends R
  let E := identityRelabel A.base.skeleton
  have hm : StrictStageMarks R.history R.graph.early R.graph.late := ⟨Or.inl rfl,rfl⟩
  refine ⟨R,hm,fun c => ?_⟩
  exact ⟨reservedInvertibleClassTransport_of_canonicalV14 A A E (fun _ => rfl) true c
    (reservedCanonicalConnectedTestLaws_of_marksV11 A A E (fun _ => rfl) true c (fun _ => rfl) rfl)⟩

private def pad (single : ReservedInvertibleSinglePaddingTransportV15Statement)
    {D : Trial} {p q : Level} {hq : 0 < q} {hqp : q < p} {hp : p < 1}
    (S : StrictClassStage D hq hqp hp) (j : Fin 2) (bare : S.reference.graph.bare j) :
    StrictClassStage D hq hqp hp := by
  let R := S.reference
  let a : TreeAddress R.history.vertices := (R.history.skeleton.terminal (protectedStrictRightSpinV10 j),p)
  let lo := R.graph.pad_lower j bare hqp
  let hi := R.graph.pad_upper j hp
  let promotion := Subdivision.nativePromotion R.history a lo hi
  let padded := R.pad j bare
  let E := identityRelabel promotion.after.skeleton
  have hm : StrictStageMarks padded.history padded.graph.early padded.graph.late := by
    have hmark := promotion.marks
    have hnext := promotion.nextMark.trans S.marked.next
    refine ⟨?_,hnext⟩
    change promotion.after.marks = _ ∨ promotion.after.marks = _
    rw [hmark]
    rcases S.marked.exactMarks with marks | marks
    · rw [marks]
      exact Or.inl rfl
    · rw [marks]
      exact Or.inr rfl
  refine ⟨padded,hm,fun c => ?_⟩
  obtain ⟨P⟩ := single (stageAppends padded) (stageAppends R) a lo hi E (fun _ => rfl)
    true c (fun _ => rfl) promotion.nextMark
  obtain ⟨T⟩ := S.toBare c
  exact ⟨P.trans T⟩

end StrictClassStage

private theorem protectedStrict_toBareV15 (single : ReservedInvertibleSinglePaddingTransportV15Statement)
    {D : Trial} {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (A : protectedAppendsChoice D p q) (c : Fin 13) :
    Nonempty (ReservedInvertibleClassTransportV14 D true c A.val
      (stageAppends (ReservedStrictReferenceV10.initial D hq hqp hp))) := by
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp A.val.base
    A.property.1 A.property.2.1 A.property.2.2.1
  let initial := StrictClassStage.initial D hq hqp hp
  have initBare (j : Fin 2) : initial.reference.graph.bare j := rfl
  let left := if bare : S.reduced.bare 0 then initial else initial.pad single 0 (initBare 0)
  have left0 : left.reference.graph.bare 0 ↔ S.reduced.bare 0 := by
    by_cases hb : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left hb]
      exact ⟨fun _ => hb,fun _ => initBare 0⟩
    · rw [show left = initial.pad single 0 (initBare 0) from dite_eq_right hb]
      change (initial.reference.pad 0 (initBare 0)).graph.bare 0 ↔ _
      rw [initial.reference.pad_bare_iff 0 0 (initBare 0)]
      exact ⟨fun e => (e.1 rfl).elim,fun e => (hb e).elim⟩
  have left1 : left.reference.graph.bare 1 := by
    by_cases hb : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left hb]
      exact initBare 1
    · rw [show left = initial.pad single 0 (initBare 0) from dite_eq_right hb]
      change (initial.reference.pad 0 (initBare 0)).graph.bare 1
      rw [initial.reference.pad_bare_iff 0 1 (initBare 0)]
      exact ⟨by decide,initBare 1⟩
  let both := if bare : S.reduced.bare 1 then left else left.pad single 1 left1
  have matchSides (j : Fin 2) : S.reduced.bare j ↔ both.reference.graph.bare j := by
    by_cases hb : S.reduced.bare 1
    · rw [show both = left from dite_eq_left hb]
      fin_cases j
      · exact left0.symm
      · exact ⟨fun _ => left1,fun _ => hb⟩
    · rw [show both = left.pad single 1 left1 from dite_eq_right hb]
      change _ ↔ (left.reference.pad 1 left1).graph.bare j
      rw [left.reference.pad_bare_iff 1 j left1]
      fin_cases j
      · exact ⟨fun he => ⟨by decide,left0.mpr he⟩,fun he => left0.mp he.2⟩
      · exact ⟨fun e => (hb e).elim,fun e => (e.1 rfl).elim⟩
  obtain ⟨E,names,early,late,_⟩ := S.reduced.related both.reference.graph hq hqp hp matchSides
  have markA := protectedStrict_marksV15 A S
  have distinct : S.early ≠ S.late := by
    intro h
    exact hqp.ne (S.earlyLevel.symm.trans ((congrArg A.val.base.skeleton.level h).trans S.lateLevel))
  have hmark := markA.matchRelabel both.marked E distinct early late
  let R := reservedInvertibleClassTransport_of_canonicalV14 A.val (stageAppends both.reference) E names
    true c (reservedCanonicalConnectedTestLaws_of_marksV11 A.val (stageAppends both.reference) E names
      true c hmark (markA.next.trans both.marked.next.symm))
  obtain ⟨T⟩ := both.toBare c
  exact ⟨R.trans T⟩

theorem reservedStrictClassTransportSpanV14_of_singlePaddingV15
    (single : ReservedInvertibleSinglePaddingTransportV15Statement) :
    ReservedStrictClassTransportSpanV14Statement := by
  intro D p q hq hqp hp A B c
  obtain ⟨R⟩ := protectedStrict_toBareV15 single hq hqp hp A c
  obtain ⟨S⟩ := protectedStrict_toBareV15 single hq hqp hp B c
  exact ⟨⟨stageAppends (ReservedStrictReferenceV10.initial D hq hqp hp),R,S⟩⟩

end SKUpper
