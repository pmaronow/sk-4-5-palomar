module
public import SKUpper.Route.Marked.ClockSupportingRefinement
public import SKUpper.Marked.SubdivisionObservedLaw
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.Marked.SubdivisionObservedLaw
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked SKUpper.Subdivision

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private observePaths_fork from SKUpper.Marked.SubdivisionObservedLaw

private def collapseAdvanceSchedule (q : ℕ → Level) (d e : ℕ) (j : ℕ) : Level :=
  if j ≤ d then q j else q e

private theorem collapseAdvanceSchedule_antitone {q : ℕ → Level} (hq : Antitone q) {d e : ℕ}
    (hde : d ≤ e) : Antitone (collapseAdvanceSchedule q d e) := by
  intro i j hij
  by_cases hj : j ≤ d
  · simp only [collapseAdvanceSchedule,ite_eq_left hj,ite_eq_left (hij.trans hj)]
    exact hq hij
  · by_cases hi : i ≤ d
    · simp only [collapseAdvanceSchedule,ite_eq_right hj,ite_eq_left hi]
      exact hq (hi.trans hde)
    · simp [collapseAdvanceSchedule,hj,hi]

private theorem observePaths_padAdvance {m d : ℕ} {I : Type} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (T : FiniteTerminalGenealogy d) (label : I → SpinAddress T) (x : Fin m → ℝ)
    (n : ℕ) (q : ℕ → Level) (hq : Antitone q) :
    let p := collapseAdvanceSchedule q d (d+n+1)
    (treeContinuation R g q (.advance (observationTreePad T n)) x).map
      (observePaths R q (.advance (observationTreePad T n)) (observationPadLeafEmbed T n ∘ label) x) =
      (treeContinuation R g p (.advance T) x).map (observePaths R p (.advance T) label x) := by
  induction n generalizing q with
  | zero =>
    dsimp only [observationTreePad,observationPadLeafEmbed,Function.id_comp,Nat.add_zero]
    let p := collapseAdvanceSchedule q d (d+1)
    have h (i : ℕ) (hi : i ≤ d+1) : q i = p i := by
      by_cases hid : i ≤ d
      · simp [p,collapseAdvanceSchedule,hid]
      · have he : i = d+1 := by omega
        simp [p,collapseAdvanceSchedule,he]
    rw [treeContinuation_congr_levels R g q p (.advance T) h x]
    exact congrArg (fun f => (treeContinuation R g p (.advance T) x).map f)
      (funext (observePaths_congr_levels R q p (.advance T) h label x))
  | succ n ih =>
    let r := collapseAdvanceSchedule q (d+n) (d+n+2)
    have hr : Antitone r := collapseAdvanceSchedule_antitone hq (by omega)
    have he (j : ℕ) (hj : j ≤ d+n) : q j = r j := by simp [r,collapseAdvanceSchedule,hj]
    have htop : q (d+n+2) = r (d+n+1) := by simp [r,collapseAdvanceSchedule]
    have hs := observePaths_doubleAdvance rowPathCompositionV3 R hR g r q hr hq
      (observationTreePad T n) (observationPadLeafEmbed T n ∘ label) x he htop
    have hEq : collapseAdvanceSchedule r d (d+n+1) = collapseAdvanceSchedule q d (d+(n+1)+1) := by
      funext j
      by_cases hj : j ≤ d
      · simp only [collapseAdvanceSchedule,ite_eq_left hj]
        exact (he j (by omega)).symm
      · simp only [collapseAdvanceSchedule,ite_eq_right hj]
        exact htop.symm
    dsimp only
    rw [← hEq]
    exact hs.trans (ih r hr)

theorem refinedTree_observePaths {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (pad : ℕ → ℕ) (q p : ℕ → Level) (hq : Antitone q) (hp : Antitone p) (T : FiniteTerminalGenealogy d)
    (hMatch : ∀ j ≤ d, p (observationRefinementDepth pad j) = q j) (x : Fin m → ℝ) :
    (treeContinuation R g p (observationRefineTree pad T) x).map
      (observePaths R p (observationRefineTree pad T) (observationRefinementLeafEmbed pad T) x) =
      (treeContinuation R g q T x).map (observePaths R q T id x) := by
  induction T generalizing x with
  | leaf => rfl
  | @fork d T U ihT ihU =>
    have hId : Sum.map (id : SpinAddress T → SpinAddress T)
        (id : SpinAddress U → SpinAddress U) = id := by
      funext a
      cases a <;> rfl
    change (treeContinuation R g p (.fork (observationRefineTree pad T) (observationRefineTree pad U)) x).map
        (observePaths R p (.fork (observationRefineTree pad T) (observationRefineTree pad U))
          (Sum.map (observationRefinementLeafEmbed pad T) (observationRefinementLeafEmbed pad U)) x) =
      (treeContinuation R g q (.fork T U) x).map (observePaths R q (.fork T U) id x)
    rw [← hId,observePaths_fork R hR g p hp,observePaths_fork R hR g q hq,ihT hMatch x,ihU hMatch x]
  | @advance d T ih =>
    let e := observationRefinementDepth pad d
    let r := collapseAdvanceSchedule p e (e+pad d+1)
    let label := observationRefinementLeafEmbed pad T
    have hr : Antitone r := collapseAdvanceSchedule_antitone hp (by omega)
    have hTop : r (e+1) = q (d+1) := by
      simp only [r,collapseAdvanceSchedule,ite_eq_right (show ¬ e+1 ≤ e by omega)]
      exact hMatch (d+1) le_rfl
    have hBottom : r e = q d := by
      simp only [r,collapseAdvanceSchedule,ite_eq_left le_rfl]
      exact hMatch d (Nat.le_succ _)
    have hSame (i : ℕ) (hi : i ≤ e) : r i = p i := by simp [r,collapseAdvanceSchedule,hi]
    have hChild (y : Fin m → ℝ) :
        (treeContinuation R g r (observationRefineTree pad T) y).map (observePaths R r (observationRefineTree pad T) label y) =
          (treeContinuation R g q T y).map (observePaths R q T id y) := by
      rw [treeContinuation_congr_levels R g r p (observationRefineTree pad T) hSame y]
      have hh := (funext (observePaths_congr_levels R r p (observationRefineTree pad T) hSame label y))
      rw [hh]
      exact ih (fun i hi => hMatch i (hi.trans (Nat.le_succ d))) y
    have hFirst := observePaths_padAdvance R hR g (observationRefineTree pad T) label x (pad d) p hp
    have hSecond := observePaths_advance_congr R hR g q r hq hr T (observationRefineTree pad T) id label hTop hBottom
      (fun y => (hChild y).symm) x
    exact hFirst.trans hSecond.symm

theorem sourceClockRefinement_observePaths {m k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (j : ℕ) :
    let C := sourceClockRefinement G j
    let J := C.refine G
    let e := observationRefinementLeafEmbed C.padding G.tree
    (rawLaw R J.level J.tree).map (fun z => (z.1,observePaths R J.level J.tree e 0 z.2)) =
      (rawLaw R G.level G.tree).map (fun z => (z.1,observePaths R G.level G.tree id 0 z.2)) := by
  intro C J e
  let Old := observePaths R G.level G.tree id 0
  let New := observePaths R J.level J.tree e 0
  have hOld : Measurable Old :=
    (measurable_observePaths R G.level G.tree id).comp (measurable_const.prodMk measurable_id)
  have hNew : Measurable New :=
    (measurable_observePaths R J.level J.tree e).comp (measurable_const.prodMk measurable_id)
  have hMatch (i : ℕ) (_hi : i ≤ G.depth) : J.level (observationRefinementDepth C.padding i) = G.level i := by
    change C.refinedLevel G.level (observationRefinementDepth C.padding i) = G.level i
    rw [C.refinementDepth,C.oldLevel]
  have hChild (g : Couplings m) : (treeContinuation R g J.level J.tree 0).map New =
      (treeContinuation R g G.level G.tree 0).map Old :=
    refinedTree_observePaths R hR g C.padding G.level J.level G.schedule.1 J.schedule.1 G.tree hMatch 0
  have : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 m R hR).1
  have := rowRecordKernel_markov_admissible R hR J.level J.schedule.1 J.tree
  have := rowRecordKernel_markov_admissible R hR G.level G.schedule.1 G.tree
  have : IsMarkovKernel (rowRootRecordKernel R J.level (rowScheduleKernel R J.level) J.tree) := by
    unfold rowRootRecordKernel
    infer_instance
  have : IsMarkovKernel (rowRootRecordKernel R G.level (rowScheduleKernel R G.level) G.tree) := by
    unfold rowRootRecordKernel
    infer_instance
  let f := Prod.map (id : Couplings m → Couplings m) New
  let u := Prod.map (id : Couplings m → Couplings m) Old
  have hf : Measurable f := measurable_id.prodMap hNew
  have hu : Measurable u := measurable_id.prodMap hOld
  change (rawLaw R J.level J.tree).map f = (rawLaw R G.level G.tree).map u
  rw [rawLaw_eq_compProd R J.level (rowScheduleKernel R J.level)
      (rowScheduleKernel_markov_admissible R hR J.level J.schedule.1)
      (rowScheduleKernel_apply_admissible R hR J.level) J.tree,
    rawLaw_eq_compProd R G.level (rowScheduleKernel R G.level)
      (rowScheduleKernel_markov_admissible R hR G.level G.schedule.1)
      (rowScheduleKernel_apply_admissible R hR G.level) G.tree]
  ext S hS
  rw [Measure.map_apply hf hS,Measure.map_apply hu hS,
    Measure.compProd_apply (hf hS),Measure.compProd_apply (hu hS)]
  apply lintegral_congr
  intro g
  let event := (Prod.mk g) ⁻¹' S
  have hEvent : MeasurableSet event := measurable_prodMk_left hS
  change (rowRecordKernel R J.level (rowScheduleKernel R J.level) J.tree (g,0)) (New ⁻¹' event) =
    (rowRecordKernel R G.level (rowScheduleKernel R G.level) G.tree (g,0)) (Old ⁻¹' event)
  rw [rowRecordKernel_apply_admissible R hR J.level J.schedule.1,
    rowRecordKernel_apply_admissible R hR G.level G.schedule.1,
    ← Measure.map_apply hNew hEvent,← Measure.map_apply hOld hEvent,hChild g]

end SKUpper.Route.MarkedHeat
