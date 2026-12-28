module
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
public import SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
import SKUpper.Assemblies.III.OriginalThermalRankSumsV6
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSignedRows
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import all SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical BigOperators

namespace SKUpper.Route.EarlierFirstLaterTagCrop

open EarlierFirstLaterSubtree (kept_ancestry)
open EarlierFirstLaterRankLaw (laterRanks)
open EarlierFirstLaterSignedRows (onLaterRows laterNames)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem base_later_named {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    {t : Fin (A.val.base.vertices+1)} (ht : A.val.base.skeleton.level t = p)
    (hm : originalMark A.val.base t) : t = A.val.base.testedVertex (0,1) := by
  obtain ⟨M, _, _, _, hUnique⟩ := TaggedLaterV3.protected_laterMark A
  obtain ⟨m, hm, _⟩ := hm
  have hmt : m.vertex = t := of_decide_eq_true
    (List.find?_some (p := fun m : HistoryMark A.val.base.vertices => decide (m.vertex = t)) hm)
  have he := (hUnique m (List.mem_of_find?_eq_some hm) (hmt.symm ▸ ht))
  obtain ⟨L, hL, _, _, point⟩ := A.property.2.2.1
  obtain ⟨_, hG⟩ := A.property.1
  have hPath : commonFieldPath A.val.base.original.tree
      (A.val.base.original.labels 0) (A.val.base.original.labels 1) = [.advance,.left,.advance] := by
    rw [hG]
    rfl
  have hVertex : A.val.base.testedVertex (0,1) = L.vertex := by
    unfold HistoryTree.testedVertex
    rw [hPath]
    exact congrArg Prod.fst point
  have hLevel : A.val.base.skeleton.level L.vertex = p := by
    rw [← hVertex, testedVertex_level, pairMeet, hG]
    rfl
  exact hmt.symm.trans (he.trans ((hUnique L hL hLevel).symm.trans hVertex.symm))

private theorem rankedAppendMarks {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u) :
    ∃ extra, AppendMarks (u.apply S) extra ∧ ∀ m ∈ extra, m.rank ≠ none := by
  cases u with
  | oldPair i j h => exact ⟨[],(hS.1 i j h).2.2.2,by simp⟩
  | oldFresh i a =>
    obtain ⟨j, _, _, _, _, hm⟩ := hS.2.1 i a hu
    exact ⟨_,hm,newChoiceMark_rank _ j a⟩
  | separate a b =>
    obtain ⟨i, j, _, _, _, _, _, _, hm⟩ := hS.2.2.1 a b hu.1 hu.2
    exact ⟨_,hm,fun m hx => (List.mem_append.1 hx).elim
      (newChoiceMark_rank _ i a m) (newChoiceMark_rank _ j b m)⟩
  | same a =>
    obtain ⟨i, _, _, _, _, _, hm⟩ := hS.2.2.2.1 a hu
    exact ⟨_,hm,newChoiceMark_rank _ i a⟩
  | branch a w =>
    obtain ⟨i, j, _, _, _, _, _, _, _, _, _, hm⟩ := hS.2.2.2.2.1 a w hu.1 hu.2.1 hu.2.2
    refine ⟨_,hm,fun m hx => (List.mem_append.1 hx).elim (newChoiceMark_rank _ i a m) ?_⟩
    rintro e
    obtain rfl := List.mem_singleton.1 e
    simp

private theorem laterTag_exact_vertex {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u) (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (hTag : let X := A.val.summand u v; atOriginalTag X.history X.second p) :
    let B := u.apply A.val.first
    let V := v.apply (A.val.second u)
    V.after.testedVertex (V.first,V.second) = V.keep.vertex (B.keep.vertex (A.val.base.testedVertex (0,1))) := by
  intro B V
  let t := V.after.testedVertex (V.first,V.second)
  have hTag' : atOriginalTag V.after (V.first,V.second) p := hTag
  have ht : V.after.skeleton.level t = p := (testedVertex_level _ _).trans hTag'.1
  have hor : originalMark V.after t := (isOriginal_iff V.after V.first V.second).1 hTag'.2
  obtain ⟨_,hVm,rV⟩ := rankedAppendMarks (A.val.secondGeometry u) v hv
  obtain ⟨j,hj,mj⟩ := (mark_transport V hVm rV t).1 hor
  obtain ⟨_,hBm,rB⟩ := rankedAppendMarks A.val.firstGeometry u hu
  obtain ⟨a,ha,ma⟩ := (mark_transport B hBm rB j).1 mj
  have hap : A.val.base.skeleton.level a = p := by
    rw [← keep_level B.keep a, ha, ← keep_level V.keep j, hj]
    exact ht
  exact hj.symm.trans (congrArg V.keep.vertex (ha.symm.trans (congrArg B.keep.vertex (base_later_named A hap ma))))

private theorem oldName_of_ancestry {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
    {t : Fin (H.vertices+1)} {i : Fin k}
    (h : onAncestry V.after.skeleton (V.keep.vertex t) (V.after.skeleton.terminal (V.keep.spin i))) :
    i ∈ laterNames H.skeleton t := by
  rw [← V.keep.terminals] at h
  simpa only [laterNames,Finset.mem_filter,Finset.mem_univ,true_and] using (kept_ancestry V t _).1 h

private theorem freshRank_of_ancestry {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
    {t : Fin (H.vertices+1)} {a : AddressChoice H.vertices} {j : Fin (V.after.vertices+1)} {i : Fin V.arity}
    (ht : H.skeleton.level t < 1) (ha : legalChoice D H.skeleton a)
    (hLoc : Located V (choiceAddress D H.skeleton a) j) (hExit : FreshExit V j i)
    (h : onAncestry V.after.skeleton (V.keep.vertex t) (V.after.skeleton.terminal i)) :
    a ∈ laterRanks D H.skeleton t := by
  have hAddr : legalAddress H.skeleton (choiceAddress D H.skeleton a) := by
    cases a with
    | inl j => exact Or.inl rfl
    | inr j => exact ha.2
  have hn : V.keep.vertex t ≠ V.after.skeleton.terminal i := by
    intro he
    apply ht.ne
    rw [← keep_level V.keep t,he,V.after.skeleton.ends]
  refine (located_ancestry (Or.inl rfl) hAddr (V.keep.keep_vertex t) hLoc).1 ?_
  obtain ⟨_,hE⟩ := hExit
  split at hE
  · exact hE ▸ h
  · exact hE.2.1 ▸ ancestry_to_parent h hn

private theorem onLaterRows_of_exactTag {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S)
    (v : WithinMove H.vertices k) (hv : legalMove D H.skeleton v)
    (t : Fin (H.vertices+1)) (ht : H.skeleton.level t < 1) (p : Level)
    (hTag : let V := v.apply S; atOriginalTag V.after (V.first,V.second) p)
    (hVertex : let V := v.apply S; V.after.testedVertex (V.first,V.second) = V.keep.vertex t)
    (F : WithinMove H.vertices k → ℝ) : onLaterRows (D := D) H t F v = F v := by
  let V := v.apply S
  have hAnc : onAncestry V.after.skeleton (V.keep.vertex t) (V.after.skeleton.terminal V.first) ∧
      onAncestry V.after.skeleton (V.keep.vertex t) (V.after.skeleton.terminal V.second) := by
    rw [← hVertex]
    exact commonPoint_ancestry V.after V.first V.second
  cases v with
  | oldPair i j hij =>
    obtain ⟨hi,hj,_,_⟩ := hS.1 i j hij
    change V.first = V.keep.spin i at hi
    change V.second = V.keep.spin j at hj
    have h₁ := oldName_of_ancestry (hi ▸ hAnc.1)
    have h₂ := oldName_of_ancestry (hj ▸ hAnc.2)
    simp [onLaterRows,h₁,h₂]
  | oldFresh i a =>
    obtain ⟨j,hLoc,hi,hExit,_,_⟩ := hS.2.1 i a hv
    change V.first = V.keep.spin i at hi
    have h₁ := oldName_of_ancestry (hi ▸ hAnc.1)
    have h₂ := freshRank_of_ancestry ht hv hLoc hExit hAnc.2
    simp [onLaterRows,h₁,h₂]
  | separate a b =>
    obtain ⟨i,j,hi,hj,hLeft,hRight,_,_,_⟩ := hS.2.2.1 a b hv.1 hv.2
    have h₁ := freshRank_of_ancestry ht hv.1 hi hLeft hAnc.1
    have h₂ := freshRank_of_ancestry ht hv.2 hj hRight hAnc.2
    simp [onLaterRows,h₁,h₂]
  | same a =>
    obtain ⟨i,hi,hExit,_,_,_,_⟩ := hS.2.2.2.1 a hv
    have h₁ := freshRank_of_ancestry ht hv hi hExit hAnc.1
    simp [onLaterRows,h₁]
  | branch a w =>
    have hZero := tag_branch hS p hv.1 hv.2.1 hv.2.2
    change atOriginalTag (S.branch a w).after ((S.branch a w).first,(S.branch a w).second) p at hTag
    simp [tagValue,hTag] at hZero

private theorem classTwoParts (O P : TestedOrigin) (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ProtectedReuseChoiceV2.classifiedParts true O P f 2 =
      (if O = .earlier ∧ P = .later then f .thermal .prefix .projected else
        if O = .later ∧ P = .earlier then f .prefix .thermal .projected else 0) := by
  cases O <;> cases P <;> simp [ProtectedReuseChoiceV2.classifiedParts,componentClass]

theorem classTwo_inner_eq_laterRows {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (hqp : q < p) (hp : p < 1) (u : A.val.FirstChoice) (hu : legalMove D A.val.base.skeleton u)
    (he : let B := u.apply A.val.first; pairMeet B.after.original (B.first,B.second) = q) :
    let B := u.apply A.val.first
    let t := B.keep.vertex (A.val.base.testedVertex (0,1))
    let F := fun v => strictOriginalThermalPayoffV6 D q 2 (A.val.summand u v)
    withinMoveIntegral (D := D) B.after F =
      withinMoveIntegral (D := D) B.after (onLaterRows (D := D) B.after t F) := by
  intro B t F
  apply withinMoveIntegral_congr_legalV6 (H := B.after) (Nat.zero_lt_of_lt B.first.isLt)
  intro v hv
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  have firstMeet : pairMeet X.history.original X.first = q :=
    (pairMeet_keep V B.first B.second).trans he
  have orig := protectedAppend_originalMeetLevelsV6 A u v hu hv
  have firstNotLater : X.history.testedOrigin X.first ≠ .later :=
    fun e => hqp.ne (firstMeet.symm.trans ((orig X.first).2 e))
  by_cases hLate : X.history.testedOrigin X.second = .later
  · have hTag : atOriginalTag X.history X.second p :=
      ⟨(orig X.second).2 hLate,Or.inr hLate⟩
    have ht : B.after.skeleton.level t < 1 := by
      change B.after.skeleton.level (B.keep.vertex (A.val.base.testedVertex (0,1))) < 1
      rw [keep_level B.keep, testedVertex_level]
      obtain ⟨_,hG⟩ := A.property.1
      rw [pairMeet,hG]
      exact hp
    exact (onLaterRows_of_exactTag (A.val.secondGeometry u) v hv t ht p hTag
      (laterTag_exact_vertex A u v hu hv hTag) F).symm
  · have hZero : F v = 0 := by
      change scalarSourceCumulant D X 0 1 *
        ProtectedReuseChoiceV2.classifiedParts true (X.history.testedOrigin X.first)
          (X.history.testedOrigin X.second) (physicalComponentMoment (D := D) q X) 2 = 0
      simp [classTwoParts,firstNotLater,hLate]
    rw [hZero]
    cases v <;> simp [onLaterRows,hZero]

theorem oldFresh_oldPair_classTwo_of_laterRows {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i j : Fin 4) (hne : i ≠ j) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let H := A.base
    let late := C.collapse.late
    ∀ a : AddressChoice H.vertices, legalChoice D H.skeleton a →
      outsideRankWeightV6 D H.skeleton C.collapse.early late a ≠ 0 →
    let U := A.first.oldFresh i a
    let V := A.first.oldPair i j hne
    let F := fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand (.oldFresh i a) v)
    let G := fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand (.oldPair i j hne) v)
    pairMeet U.after.original (U.first,U.second) = q →
    pairMeet V.after.original (V.first,V.second) = q →
    onLaterRows (D := D) H late (F ∘ EarlierFirstLaterSignedRows.keptMove U) =
      onLaterRows (D := D) H late (G ∘ EarlierFirstLaterSignedRows.keptMove V) →
    withinMoveIntegral (D := D) U.after F = withinMoveIntegral (D := D) V.after G := by
  intro C A H late a ha hPaid U V F G hU hV hRows
  have hLate : H.testedVertex (0,1) = late := rfl
  have hLeft := classTwo_inner_eq_laterRows C.strict hqp hp (.oldFresh i a) ha hU
  have hRight := classTwo_inner_eq_laterRows C.strict hqp hp (.oldPair i j hne) trivial hV
  change withinMoveIntegral (D := D) U.after F =
    withinMoveIntegral (D := D) U.after (onLaterRows (D := D) U.after (U.keep.vertex (H.testedVertex (0,1))) F) at hLeft
  change withinMoveIntegral (D := D) V.after G =
    withinMoveIntegral (D := D) V.after (onLaterRows (D := D) V.after (V.keep.vertex (H.testedVertex (0,1))) G) at hRight
  rw [hLate] at hLeft hRight
  rw [hLeft,hRight]
  exact EarlierFirstLaterSignedRows.oldFresh_oldPair_signedLaterRows_eq realized hq hqp hp i j hne a ha hPaid F G hRows

end SKUpper.Route.EarlierFirstLaterTagCrop
