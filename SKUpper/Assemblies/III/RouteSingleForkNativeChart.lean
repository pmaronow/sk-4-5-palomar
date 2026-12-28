module
public import SKUpper.Assemblies.III.RouteSingleForkNativeCut
public import SKUpper.Assemblies.III.RouteSingleForkContinuingChildren

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route

open Marked.NativeSchedule

set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {choices : SourceChoices D}
variable (J : RowIndex choices singleForkFamily) (w v : ℝ × ℝ)

theorem singleForkFinalLabelMeet_clock (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    (i j : Fin J.secondCell.template.arity) :
    SingleForkClockLevelOn (singleForkScheduledClockCell J w v)
      (fun q => pairMeet (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)).history.original
        (i,j)) := by
  let H := J.secondCell.template.after
  let t := H.testedVertex (i,j)
  have h := singleForkFinalVertex_clock J w v g nonempty t
  have he (q : SingleForkExterior) :
      (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).skeleton.level t =
        pairMeet (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)).history.original (i,j) := by
    let p := singleForkFinalFiberAt J w v q
    change J.secondCell.relevel p (H.skeleton.level t) =
      J.secondCell.relevel p (pairMeet H.original (i,j))
    exact congrArg (J.secondCell.relevel p) (testedVertex_level H (i,j))
  rcases h with hvar | ⟨b,hb⟩
  · exact Or.inl fun q hq => (he q).symm.trans (hvar hq)
  · exact Or.inr ⟨b,fun q hq => (he q).symm.trans (hb hq)⟩

theorem singleForkFinalLabelMeet_eq_of_ne (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    {a b : SingleForkExterior} (ha : a ∈ singleForkScheduledClockCell J w v)
    (hb : b ∈ singleForkScheduledClockCell J w v) (i j : Fin J.secondCell.template.arity)
    (h : pairMeet (singleForkFinalSummand J (singleForkFinalFiberAt J w v a)).history.original
      (i,j) ≠ a.val) :
    pairMeet (singleForkFinalSummand J (singleForkFinalFiberAt J w v a)).history.original (i,j) =
      pairMeet (singleForkFinalSummand J (singleForkFinalFiberAt J w v b)).history.original (i,j) := by
  rcases singleForkFinalLabelMeet_clock J w v g nonempty i j with hm | ⟨c,hc⟩
  · exact (h (hm ha)).elim
  · exact (hc ha).trans (hc hb).symm

abbrev singleForkChartTree : OriginalTree J.secondCell.template.arity :=
  J.secondCell.template.after.original

abbrev singleForkChartClock (q : SingleForkExterior) : ℕ → Level :=
  (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)).history.original.level

theorem singleForkChartClock_eq_relevel (q : SingleForkExterior) :
    singleForkChartClock J w v q =
      J.secondCell.relevel (singleForkFinalFiberAt J w v q) ∘ (singleForkChartTree J).level := rfl

theorem singleForkChart_has_nativeCut {a : SingleForkExterior}
    (ha : a ∈ singleForkScheduledClockCell J w v) :
    ∃ (d : ℕ) (C : NativeCut d (singleForkChartTree J).depth) (U : FiniteTerminalGenealogy d)
      (u : SpinAddress U) (h : (singleForkChartTree J).tree = C.plug U),
      let e := NativeCut.observedLabels (singleForkChartTree J) C U h
      e (singleForkChartRoles J 0) = C.suffixLeaf U u ∧
      ∀ q ∈ singleForkScheduledClockCell J w v,
        let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
        let clock := singleForkChartClock J w v q
        clock d = q.val ∧
        (∀ s : C.SideLabel, pairMeet X.history.original (e.symm (C.sideLeaf U s),X.original 0) < q.val) ∧
        (∀ b : SpinAddress U, q.val ≤ pairMeet X.history.original (e.symm (C.suffixLeaf U b),X.original 0)) ∧
        (physicalSummandLaw D X 0 1).map (C.observedRead U e 0) =
          (rawLaw (physicalRow D) clock C.stem).map (C.stemRead (physicalRow D) clock) ⊗ₘ
            Kernel.prodMkLeft (C.SideSpins D.N)
              ((NativeCut.clockChildProduct (physicalRow D) clock U).map
                (NativeCut.labelTerminalSamples U)) := by
  let X (q : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let T := singleForkChartTree J
  let clock := singleForkChartClock J w v
  have haMeet : pairMeet (X a).history.original ((X a).original 0,(X a).original 1) = a.val :=
    singleForkFinal_originalMeet J w v ha
  obtain ⟨d,C,U,u,h,hPath,hClock,hSide,hSuffix,_⟩ :=
    NativeCut.physicalSummandLaw_has_clockChildProduct D (X a) 0 1
  let e := NativeCut.observedLabels T C U h
  have h₀ : e (singleForkChartRoles J 0) = C.suffixLeaf U u := hPath
  have hDepth : T.level d =
      T.level (observationCommonLevel T.tree (T.labels (singleForkChartRoles J 0))
        (T.labels (singleForkChartRoles J 1))) := by
    let i := singleForkChartRoles J 0
    let j := singleForkChartRoles J 1
    change clock a d = meetLevel (clock a) (T.labels i) (T.labels j) at hClock
    exact (J.secondCell.relevel (singleForkFinalFiberAt J w v a)).injective hClock
  refine ⟨d,C,U,u,h,h₀,?_⟩
  intro q hq
  have hqMeet : pairMeet (X q).history.original ((X q).original 0,(X q).original 1) = q.val :=
    singleForkFinal_originalMeet J w v hq
  have hD : clock q d = q.val := by
    change J.secondCell.relevel (singleForkFinalFiberAt J w v q) (T.level d) = q.val
    rw [hDepth]
    exact hqMeet
  let move := (J.secondCell.relevel (singleForkFinalFiberAt J w v a)).symm.trans
    (J.secondCell.relevel (singleForkFinalFiberAt J w v q))
  have hRet (b : ℕ) : move (clock a b) = clock q b := by
    change (J.secondCell.relevel (singleForkFinalFiberAt J w v q))
      ((J.secondCell.relevel (singleForkFinalFiberAt J w v a)).symm
        ((J.secondCell.relevel (singleForkFinalFiberAt J w v a)) (T.level b))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  have hMove (i j : Fin J.secondCell.template.arity) :
      move (pairMeet (X a).history.original (i,j)) = pairMeet (X q).history.original (i,j) :=
    hRet (observationCommonLevel T.tree (T.labels i) (T.labels j))
  have hMoveQ : move a.val = q.val := by
    rw [← haMeet,hMove]
    exact hqMeet
  refine ⟨hD,?_,?_,?_⟩
  · intro s
    have hn := move.strictMono (hSide s)
    rw [haMeet,hMove,hMoveQ] at hn
    exact hn
  · intro b
    have hn := move.monotone (hSuffix b)
    rw [haMeet,hMove,hMoveQ] at hn
    exact hn
  · exact NativeCut.physicalSummandLaw_eq_clockChildProduct D (X q) 0 1 C U h u h₀
      (hD.trans hqMeet.symm)

end SKUpper.Route
