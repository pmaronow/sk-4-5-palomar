module
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarChart
public import SKUpper.Assemblies.III.RouteSingleForkNativeJointVariation
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import all SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ProbabilityTheory

namespace SKUpper.Route
open Marked Marked.NativeSchedule NativeCut
open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem singleForkStrictNativeScalarVariation {D : Trial} {choices : SourceChoices D}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (hpay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i, a.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let S : Set Level := Subtype.val '' singleForkScheduledClockCell J w v
    (∀ q ∈ S, |singleForkFinalScalarOnLevel J w v q| ≤ 6) ∧
      eVariationOn (singleForkFinalScalarOnLevel J w v) S ≤ 78 := by
  intro w v S
  let T := singleForkChartTree J
  let p := singleForkChartClock J w v
  let s := singleForkChartScalarClock J w v
  let R := responseScalarRow D
  let X (q : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let cell := singleForkScheduledClockCell J w v
  have hR : AdmissibleRow R := responseScalarRow_admissibleV5 D clock mass
  have mono := clock.2.2.2.2.1.monotone
  have anti (q : SingleForkExterior) : Antitone (s q) := mono.comp_antitone (X q).history.original.schedule.1
  obtain ⟨ho,ha,_⟩ := singleForkFinal_payingMeetLevels J g x y a hpay
  have occupied : J.occupied.Nonempty := ⟨_,ho⟩
  have haFlat : shapePoint a J.shapeKey.1 J.shapeKey.2 (reservedRankAppendV4 _ _ (x,y)) ∈ J.occupied :=
    (shapePoint_append _ _ _ _ _).symm ▸ ho
  have unique := singleForkFinal_unique_clock_vertex J g x y a haFlat strict
  obtain ⟨d,C,U,u,h,hPath,cut⟩ := singleForkChart_has_nativeCut J w v ha
  let e := observedLabels T C U h
  have hClock : ∀ q ∈ cell, p q d = q.val := fun q hq => (cut q hq).1
  have hSide := (cut a ha).2.1
  obtain ⟨slots,hSlots⟩ := singleForkFinal_fourChildSlotsOn J g x y a hpay strict
  let label (i : SpinAddress U) := e.symm (C.suffixLeaf U i)
  have label_in (i : SpinAddress U) : continuesAtOriginalFork (X a) a.val (label i) := by
    unfold continuesAtOriginalFork
    exact (cut a ha).2.2.1 i
  have contact (i j : SpinAddress U) :
      pairMeet (X a).history.original (label i,label j) = meetLevel (p a) i j := by
    let G := (X a).history.original
    have hG := originalTree_eq_cut G C U h
    change pairMeet G (label i,label j) = _
    rw [hG,pairMeet]
    change meetLevel (p a) (e (label i)) (e (label j)) = _
    simp only [label,Equiv.apply_symm_apply,meetLevel,C.suffixLeaf_commonDepth]
  have separate (i j : SpinAddress U) (hm : meetLevel (p a) i j = p a d) :
      slots (label i) ≠ slots (label j) := by
    intro eq
    have hc := ((hSlots a ha).2 _ _ (label_in i) (label_in j)).1 eq
    unfold sameContinuingChild at hc
    change a.val < pairMeet (X a).history.original (label i,label j) at hc
    rw [contact i j,hm,hClock a ha] at hc
    exact (lt_irrefl _ hc)
  have pAnti : Antitone (p a) := (X a).history.original.schedule.1
  let L := childBlocks (p a) pAnti U
  have cap : L.length ≤ 4 := childBlocks_length_le U (p a) pAnti (slots ∘ label) separate
  have tail : ∃ (c : ℕ) (B : NativeCut c T.depth) (P : UnaryTail d c),
      C = B.withTail P ∧ (c = T.depth ∨ c ∈ C.sideDepths) := by
    rcases C.exists_lastSide with ⟨P,hP⟩ | ⟨c,B,P,hP,hMem,_⟩
    · exact ⟨T.depth,.here,P,hP,Or.inl rfl⟩
    · exact ⟨c,B,P,hP,Or.inr hMem⟩
  obtain ⟨c,B,P,hC,hLast⟩ := tail
  have eqTree : T.tree = B.plug (P.plug U) :=
    h.trans ((congrArg (fun C : NativeCut d T.depth => C.plug U) hC).trans (B.withTail_plug P U))
  let eB := observedLabels T B (P.plug U) eqTree
  let Q (q : Level) : SingleForkExterior := if hq : q ∈ physicalInterior then ⟨q,hq⟩ else a
  have Q_id (r : SingleForkExterior) : Q r.val = r := by
    have hi : r.val ∈ physicalInterior := r.property
    unfold Q
    rw [dite_eq_left hi]
  have on (q : Level) (hq : q ∈ S) : (Q q).val = q ∧ Q q ∈ cell := by
    obtain ⟨r,hr,rfl⟩ := hq
    rw [Q_id r]
    exact ⟨rfl,hr⟩
  let moments (block : Finset (Fin 3)) (q : Level) := scalarPairMoment D (X (Q q)) 0 1 block
  have estimates (block : Finset (Fin 3)) :
      (∀ q ∈ S, |moments block q| ≤ 1) ∧ eVariationOn (moments block) S ≤ 6 := by
    let names := (scalarBlockOccurrences (X a) 0 1 block).map (scalarSideOrSuffix B P U eB)
    let side := labeledScalarProduct (leftMarks names)
    let μ (q : Level) := chartEntranceLaw B P U R (s (Q q))
    let f (q : Level) (i : Fin L.length) (z : RowEntrance 1) :=
      childScalarMean R (s (Q q)) (rightMarks names) z (L.get i)
    have prob (q : Level) (_ : q ∈ S) : IsProbabilityMeasure (μ q) := by
      let z := Q q
      have hz₀ : s z 0 = 1 := (congrArg (varianceMap D) (X z).history.original.schedule.2.1).trans
        clock.2.2.2.2.2.2.1
      have hz₁ : s z T.depth = 0 := (congrArg (varianceMap D) (X z).history.original.schedule.2.2).trans
        clock.2.2.2.2.2.1
      let _ : IsProbabilityMeasure (rawLaw R (s z) (B.plug (P.plug U))) :=
        (normalizedRowLawsV3.1 _ R hR).2.2.2.2.2.2.2 _ _ _ hz₀ (anti z) hz₁
      unfold μ chartEntranceLaw
      exact (Measure.isProbabilityMeasure_map_iff
        (B.tailRawRead_measurable P U R (s z)).fst.aemeasurable).2 inferInstance
    have transport : ∀ q ∈ S, ∀ r ∈ S, q ≤ r → ∃ κ : Kernel (RowEntrance 1) (RowEntrance 1),
      IsMarkovKernel κ ∧ μ r = ((Kernel.id : Kernel (B.SideSpins 1) (B.SideSpins 1)) ∥ₖ κ) ∘ₘ μ q ∧
      ∀ i z, f q i z = ∫ v, f r i v ∂κ z := by
      intro q hq r hr hqr
      obtain ⟨eqQ,inQ⟩ := on q hq
      obtain ⟨eqR,inR⟩ := on r hr
      have leQR : (Q q).val ≤ (Q r).val := by rw [eqQ,eqR]; exact hqr
      let κ := rowFieldEndpointV3 R (varianceMap D (Q q).val) (varianceMap D (Q r).val)
      obtain ⟨_,law⟩ := singleForkChartScalarEntrance_transport clock mass g J w v occupied ha unique C U h
        u hPath hSide hClock B P hC hLast inQ inR leQR
      refine ⟨κ,nativeEndpoint_markov R hR _ _ (mono leQR),law,?_⟩
      intro i z
      exact singleForkChartScalarChild_meanTransport J w v clock mass g occupied ha inQ inR leQR C U h hClock
        (L.get i) (rightMarks names) z
    have same (q : Level) (hq : q ∈ S) : moments block q =
        ∫ z, side z.1 * ∏ i, f q i z.2 ∂μ q := by
      let b := Q q
      have hRaw := scalarPairMoment_eq_nativeFactors (X b) 0 1 block B P U eqTree hR
        clock.2.2.2.2.1 clock.2.2.2.2.2.1 clock.2.2.2.2.2.2.1 (p a) pAnti
        (fun i => singleForkChartClock_levelEq J w v a b (i+1) i)
      have exactNames : scalarBlockOccurrences (X b) 0 1 block = scalarBlockOccurrences (X a) 0 1 block := rfl
      dsimp only at hRaw
      rw [exactNames] at hRaw
      change moments block q = _ at hRaw
      rw [hRaw]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      let take := childScalarMean (anchor := p a) (U := U) R (s (Q q)) (rightMarks names) z.2
      change side z.1 * (L.map take).prod = side z.1 * ∏ i, take (L.get i)
      apply congrArg (side z.1 * ·)
      have mapped : L.map take = List.ofFn (fun i : Fin L.length => take (L.get i)) := by
        change L.map take = List.ofFn (take ∘ L.get)
        rw [← List.map_ofFn,List.ofFn_get]
      rw [mapped,List.prod_ofFn]
    have h := scalarProductMoment_variation_atMostFour cap S μ prob side (labeledScalarProduct_measurable _)
      (fun σ => labeledScalarProduct_abs_le _ σ) f
      (fun q _ i => childScalarMean_measurable R hR _ (anti (Q q)) _ (L.get i))
      (fun q _ i z => childScalarMean_abs_le R hR _ (anti (Q q)) _ (L.get i) z) transport
    exact ⟨fun q hq => (same q hq).symm ▸ h.1 q hq,
      (eVariationOn.congr same).trans_le h.2⟩
  have capκ := scalarCumulant_variation_of_blocks S moments
    (fun A => (estimates A).1) (fun A => (estimates A).2)
  let κ (q : Level) := moments {0,1,2} q - moments {0} q * moments {1,2} q -
    moments {1} q * moments {0,2} q - moments {2} q * moments {0,1} q +
    2 * moments {0} q * moments {1} q * moments {2} q
  have eq : EqOn (singleForkFinalScalarOnLevel J w v) κ S := by
    rintro _ ⟨q,hq,rfl⟩
    have hi : q.val ∈ physicalInterior := q.property
    rw [singleForkFinalScalarOnLevel,dite_eq_left hi]
    unfold κ moments
    rw [Q_id q]
    rfl
  exact ⟨fun q hq => (eq hq).symm ▸ capκ.1 q hq,(eVariationOn.congr eq).trans_le capκ.2⟩

end SKUpper.Route
