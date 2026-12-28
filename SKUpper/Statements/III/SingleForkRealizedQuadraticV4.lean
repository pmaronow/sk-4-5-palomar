module
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
public import SKUpper.Statements.III.SingleForkNearCurvatureV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

structure SingleForkRealizedSourceV4 (D : Trial) where
  choices : SourceChoices D
  realized : RealizedSourceChoices D choices

def SingleForkRealizedSourceV4.appends {D : Trial} (S : SingleForkRealizedSourceV4 D)
    (q : Level) : ConnectedAppends D 2 :=
  (Marked.singleForkRealizedAppendsV4 q S.choices S.realized).val

def singleForkRawTestV4 {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)

def singleForkDrawnV4 {H : HistoryTree 2} (X : ConnectedSummand H) : Bool :=
  isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second)

def singleForkTaggedV4 {H : HistoryTree 2} (q : Level) (X : ConnectedSummand H) : Prop :=
  atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q

def SingleForkRealizedSourceV4.full {D : Trial} (S : SingleForkRealizedSourceV4 D) (q : Level) : ℝ :=
  let A := S.appends q
  sourcePrefactor D false * A.integral (fun u v => singleForkRawTestV4 (D := D) (A.summand u v))

def SingleForkRealizedSourceV4.bothFresh {D : Trial} (S : SingleForkRealizedSourceV4 D) (q : Level) : ℝ :=
  let A := S.appends q
  sourcePrefactor D false * A.integral (fun u v =>
    let X := A.summand u v
    if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0)

def SingleForkRealizedSourceV4.freshComponent {D : Trial} (S : SingleForkRealizedSourceV4 D)
    (reuse : Bool) (q : Level) : ℝ :=
  let A := S.appends q
  sourcePrefactor D false * A.integral (singleForkBothFreshPart A reuse)

def SingleForkRealizedSourceV4.bothOriginal {D : Trial} (S : SingleForkRealizedSourceV4 D) (q : Level) : ℝ :=
  let A := S.appends q
  sourcePrefactor D false * A.integral (fun u v =>
    let X := A.summand u v
    if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0)

def SingleForkRealizedSourceV4.taggedPrefix {D : Trial} (S : SingleForkRealizedSourceV4 D) (q : Level) : ℝ :=
  singleForkTaggedPrefixWith D q (S.appends q)

def SingleForkRealizedSourceV4.mixed {D : Trial} (S : SingleForkRealizedSourceV4 D) (q : Level) : ℝ :=
  S.full q - S.bothFresh q - S.bothOriginal q

def SingleForkRealizedSourceV4.nearRemainder {D : Trial} (S : SingleForkRealizedSourceV4 D) (q : Level) : ℝ :=
  S.full q - S.bothFresh q - S.taggedPrefix q

end SKUpper
