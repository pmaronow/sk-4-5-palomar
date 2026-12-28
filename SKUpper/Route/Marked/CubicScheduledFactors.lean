module
public import SKUpper.Route.Marked.CubicRankHistory
public import SKUpper.Route.RestorationSlopeReadouts
import SKUpper.Marked.RankedSchedule
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat
open Marked.NativeSchedule
open private measurable_expectedSelfOverlapV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
set_option maxHeartbeats 1500000

structure ScheduledSplitFactor (D : Trial) (I : Type) [MeasurableSpace I] where
  arity : ℕ
  history : HistoryFamily I arity
  payoff : RestorationSlope.SplitTestOn D history

namespace ScheduledSplitFactor

variable {D : Trial} {I : Type} [MeasurableSpace I]

def test (X : ScheduledSplitFactor D I) (x : I) : SplitRawTreeTest D := X.payoff.test x

theorem value_measurable {K : Constants D.β} {tag : TrialClass}
    (X : ScheduledSplitFactor D I) (dom : sourceTestDomain D K tag) (t : ℝ) :
    Measurable (fun x => (X.test x).value t) :=
  X.payoff.value_measurable dom t

def comap (X : ScheduledSplitFactor D I) {J : Type} [MeasurableSpace J]
    (f : J → I) (hf : Measurable f) : ScheduledSplitFactor D J where
  arity := X.arity
  history :=
    ⟨X.history.ref, X.history.relevel ∘ f,
      fun l => (X.history.measurable_relevel l).comp hf,
      X.history.ranks ∘ f, fun n => (X.history.measurable_ranks n).comp hf⟩
  payoff :=
    ⟨fun p => X.payoff.scalar (f p.1,p.2), fun p => X.payoff.rest (f p.1,p.2),
      X.payoff.scalar_borel.comp ((hf.comp measurable_fst).prodMk measurable_snd),
      X.payoff.rest_borel.comp ((hf.comp measurable_fst).prodMk measurable_snd)⟩

@[simp] theorem test_comap (X : ScheduledSplitFactor D I) {J : Type} [MeasurableSpace J]
    (f : J → I) (hf : Measurable f) (j : J) :
    (X.comap f hf).test j = X.test (f j) := rfl

namespace Cell

variable {k : ℕ} {F : HistoryFamily I k}

variable {s : MoveSlot F.ref.vertices k} {c : Patterns D F s}
  (C : @MoveCell I _ k D F s c)

abbrev CellSpins := PatternFiber c × (Fin C.template.arity → SourceSpin D)

def kept (z : CellSpins C) : I × (Fin k → SourceSpin D) :=
  (z.1.val.1,z.2 ∘ C.template.keep.spin)

def insertedPair (z : CellSpins C) : SourceSpin D × SourceSpin D :=
  (z.2 C.template.first,z.2 C.template.second)

def insertedMeet (z : CellSpins C) : Level :=
  C.relevel z.1 (pairMeet C.template.after.original (C.template.first,C.template.second))

theorem kept_measurable : Measurable (kept C) := by
  exact (measurable_subtype_coe.fst.comp measurable_fst).prodMk
    ((measurable_of_finite fun σ : Fin C.template.arity → SourceSpin D =>
      σ ∘ C.template.keep.spin).comp measurable_snd)

theorem insertedPair_measurable : Measurable (insertedPair C) :=
  (measurable_of_finite fun σ : Fin C.template.arity → SourceSpin D =>
    (σ C.template.first,σ C.template.second)).comp measurable_snd

theorem insertedMeet_measurable : Measurable (insertedMeet C) :=
  (C.measured _).comp measurable_fst

def scalarInsert (color : Fin 2) (z : CellSpins C) : ℝ :=
  sourcePairTest D color (fun _ _ _ => 1) 0 (insertedPair C z).1 (insertedPair C z).2

def restInsert (full : Bool) (z : CellSpins C) : ℝ :=
  restoredDefect D full (insertedMeet C z) (insertedPair C z).1 (insertedPair C z).2

theorem scalarInsert_measurable (color : Fin 2) : Measurable (scalarInsert C color) :=
  (measurable_of_finite fun z : SourceSpin D × SourceSpin D =>
    sourcePairTest D color (fun _ _ _ => 1) 0 z.1 z.2).comp (insertedPair_measurable C)

theorem restInsert_measurable (full : Bool) : Measurable (restInsert C full) := by
  cases full
  · change Measurable (fun z : CellSpins C =>
      sourceRestOverlap D (insertedPair C z).1 (insertedPair C z).2 - extendedMean D (insertedMeet C z))
    exact ((measurable_of_finite fun a : SourceSpin D × SourceSpin D =>
      sourceRestOverlap D a.1 a.2).comp (insertedPair_measurable C)).sub
        ((measurable_extendedMean D).comp (insertedMeet_measurable C))
  · change Measurable (fun z : CellSpins C =>
      sourceFullOverlap D 1 (insertedPair C z).1 (insertedPair C z).2 -
        expectedSelfOverlap D (insertedMeet C z))
    exact ((measurable_of_finite fun a : SourceSpin D × SourceSpin D =>
      sourceFullOverlap D 1 a.1 a.2).comp (insertedPair_measurable C)).sub
        ((measurable_expectedSelfOverlapV6 D).comp (insertedMeet_measurable C))

def payoff (Q : RestorationSlope.SplitTestOn D F) (color : Fin 2) (full : Bool) :
    @RestorationSlope.SplitTestOn (PatternFiber c) _ C.template.arity D C.output :=
  { scalar := fun z => Q.scalar (kept C z) * scalarInsert C color z
    rest := fun z => Q.rest (kept C z) * restInsert C full z
    scalar_borel := (Q.scalar_borel.comp (kept_measurable C)).mul (scalarInsert_measurable C color)
    rest_borel := (Q.rest_borel.comp (kept_measurable C)).mul (restInsert_measurable C full) }

end Cell

def insertCell (X : ScheduledSplitFactor D I)
    {s : MoveSlot X.history.ref.vertices X.arity} {c : Patterns D X.history s}
    (C : MoveCell c) (color : Fin 2) (full : Bool) :
    ScheduledSplitFactor D (PatternFiber c) :=
  ⟨C.template.arity, C.output, Cell.payoff C X.payoff color full⟩

@[simp] theorem test_insertCell (X : ScheduledSplitFactor D I)
    {s : MoveSlot X.history.ref.vertices X.arity} {c : Patterns D X.history s}
    (C : MoveCell c) (color : Fin 2) (full : Bool) (p : PatternFiber c) :
    (X.insertCell C color full).test p = (X.test p.val.1).insert (C.append p) color full := rfl

end ScheduledSplitFactor

variable {D : Trial} {I : Type} [MeasurableSpace I]

def appendCellFactors (before : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (after : List (ScheduledSplitFactor D I))
    {s : MoveSlot X.history.ref.vertices X.arity} {c : Patterns D X.history s}
    (C : MoveCell c) (color : Fin 2) (full : Bool) :
    List (ScheduledSplitFactor D (PatternFiber c)) :=
  let pull := fun Y : ScheduledSplitFactor D I => Y.comap (fun p : PatternFiber c => p.val.1)
    measurable_subtype_coe.fst
  before.map pull ++ [X.insertCell C color full] ++ after.map pull

@[simp] theorem appendCellFactors_test (before : List (ScheduledSplitFactor D I))
    (X : ScheduledSplitFactor D I) (after : List (ScheduledSplitFactor D I))
    {s : MoveSlot X.history.ref.vertices X.arity} {c : Patterns D X.history s}
    (C : MoveCell c) (color : Fin 2) (full : Bool) (p : PatternFiber c) :
    (appendCellFactors before X after C color full).map (fun Y => Y.test p) =
      before.map (fun Y => Y.test p.val.1) ++ [(X.test p.val.1).insert (C.append p) color full] ++
        after.map (fun Y => Y.test p.val.1) := by
  simp [appendCellFactors, Function.comp_def]

def connectedSplitPayoff (A : SourceChoices D) (t : ℝ) (full : Bool) (suffix : List (Fin 2))
    (before : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (after : List (ScheduledSplitFactor D I)) (color : Fin 2)
    (x : I) (B : AddressedAppend (X.history.history x)) : ℝ :=
  splitSourceJet A t full suffix
    (before.map (fun Y => Y.test x) ++ [(X.test x).insert B color full] ++
      after.map (fun Y => Y.test x))

theorem measurable_connectedSplitPayoff_integral (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (full : Bool) (suffix : List (Fin 2))
    (before : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (after : List (ScheduledSplitFactor D I)) (color : Fin 2) (hk : 0 < X.arity)
    (hCell : ∀ (s : MoveSlot X.history.ref.vertices X.arity) (c : Patterns D X.history s),
      Measurable (fun p : PatternFiber c => splitSourceJet A t full suffix
        ((appendCellFactors before X after (cellOf A c) color full).map (fun Y => Y.test p))))
    (hRelabel : ∀ (x : I) {U V : AddressedAppend (X.history.history x)},
      ReservedAppendRelabelV8 (rankHistoryRelabelRefl (X.history.history x)) U V →
      connectedSplitPayoff A t full suffix before X after color x U =
        connectedSplitPayoff A t full suffix before X after color x V) :
    Measurable (fun x => withinMoveIntegral (D := D) (X.history.history x) (fun v =>
      connectedSplitPayoff A t full suffix before X after color x
        (v.apply (A X.arity (X.history.history x))))) := by
  refine measurable_actualAppend_integral A geometry X.history hk
    (connectedSplitPayoff A t full suffix before X after color) (fun s c => ?_) hRelabel
  simpa only [appendCellFactors_test, connectedSplitPayoff] using hCell s c

end SKUpper.Route.MarkedHeat
