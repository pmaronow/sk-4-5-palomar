module
public import SKUpper.Definitions.Local.VI.ReservedPairedPhaseExhaustionV3
public import SKUpper.Definitions.Local.VI.ReservedThermalV3
public import SKUpper.Marked.FixedBindingV3
public import SKUpper.Marked.MovingBindingV3
public import SKUpper.Definitions.Local.III.ReservedActualCover

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def reservedOtherCreationsOn {D : Trial} {I : Type} [MeasurableSpace I]
    {key : ReservedSourceKeyV2} (A : TwoAppendChart D I 4) (record : I × ℝ → key.Labels)
    (slot : Fin key.rankCount) : Prop :=
  ∀ i w w', (i,w) ∈ A.orderPiece → (i,w') ∈ A.orderPiece →
    ∀ j, j ≠ slot → (record (i,w)).2 j = (record (i,w')).2 j

def ReservedMovingPrefixOnV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {I Ω B : Type}
    [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace B]
    (P : ReservedPairedNativePieceV3 D π a false paired key) {S : ReservedPairedRawSourceV3 P B}
    {A : TwoAppendChart D I 4} {Q : ProbabilityMeasure Ω} {labels : I × ℝ → key.Labels}
    (Z : Marked.RawChartObservation S.native A Q labels) : Prop :=
  ∀ iw ∈ A.orderPiece,
    let y := labels iw
    let M := P.native.source y
    Z.entryLevel y = key.meet M ∧ Z.stem y = M.reservedSummand.original 0 ∧
    List.ofFn (Z.side y) = P.retainedSides y

structure ReservedMovingTestsV2 (D : Trial) (a : ℝ) {I Γ : Type}
    [MeasurableSpace I] [MeasurableSpace Γ] (Q : Measure Γ)
    (original : I → Level × Level) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ) where
  originalLevel : I → Level
  originalSample : Γ → Sample D
  freshSample : Γ → Sample D
  levelMeasurable : Measurable originalLevel
  originalLaw : Measurable originalSample ∧ Q.map originalSample = physicalLaw D
  freshLaw : Measurable freshSample ∧ Q.map freshSample = physicalLaw D
  exteriorTest : ∀ i x, U i x =
    reservedCenteredExterior D a (original i).2 (originalLevel i) (originalSample x)
  rankTest : ∀ w x, V w x = centeredSelf D (freeQuantile D w) (freshSample x)

def reservedOriginalMeetV2 {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) : Level :=
  let X := M.reservedSummand
  pairMeet X.history.original (if key.originalFirst then X.first else X.second)

def ReservedForwardV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {E : Type} [MeasurableSpace E]
    (P : ReservedPairedNativePieceV3 D π a false paired key) (plan : Marked.RepresentativePlan E)
    (payBand rankBand K : ℕ) (price variation : ℝ)
    (selected parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  ∃ (B : ReservedMeasuredTypeV2) (S : ReservedPairedRawSourceV3 P B.carrier)
    (I Ω Γ : ReservedMeasuredTypeV2) (A : TwoAppendChart D I.carrier 4)
    (R : RetainedData (I.carrier × ℝ) Ω.carrier Γ.carrier B.carrier)
    (labels : I.carrier × ℝ → key.Labels)
    (X : ChartObservation A R.actual (physicalRow D) P.arity 3)
    (Z : Marked.RawChartObservation S.native A R.actual labels)
    (H : RepresentativeHistory R.model (physicalRow D) E)
    (F : Marked.ReceivingExperiment I.carrier ℝ Ω.carrier Γ.carrier B.carrier E)
    (data : I.carrier × ℝ → H.Sample → B.carrier)
    (pay : I.carrier → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
    (grid : ChronologyChoice I.carrier)
    (basePrice ε T : ℝ) (v w : (I.carrier × ℝ) → B.carrier → ℝ)
    (tests : ReservedMovingTestsV2 D a (R.model : Measure Γ.carrier) A.original F.pay F.test),
    F.plan = plan ∧ T ≤ price + variation + 1 ∧
    Marked.BoundForwardChartReceivesV3 S.native A labels R X Z (physicalRow D) H F data pay test
      grid payBand rankBand K π basePrice price variation ε T key.tied v w ∧
    reservedOtherCreationsOn A labels P.native.slot ∧ ReservedMovingPrefixOnV2 P Z ∧
    (∀ iw ∈ A.orderPiece, F.departure iw.1 = Z.entryLevel (labels iw) ∧
      tests.originalLevel iw.1 = reservedOriginalMeetV2 key (P.native.source (labels iw))) ∧
    selected = reservedActualVariation A grid rankBand .forward ∧
    parent = reservedActualVariation A grid rankBand .unprojected

def ReservedReverseV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {E : Type} [MeasurableSpace E]
    (P : ReservedPairedNativePieceV3 D π a false paired key) (plan : Marked.RepresentativePlan E)
    (payBand rankBand K : ℕ) (price variation : ℝ)
    (selected parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  ∃ (B : ReservedMeasuredTypeV2) (S : ReservedPairedRawSourceV3 P B.carrier)
    (I Ω Γ : ReservedMeasuredTypeV2) (A : TwoAppendChart D I.carrier 4)
    (R : RetainedData (ℝ × I.carrier) Ω.carrier Γ.carrier B.carrier)
    (labels : I.carrier × ℝ → key.Labels)
    (X : ChartObservation A R.actual (physicalRow D) P.arity 3)
    (Z : Marked.RawChartObservation S.native A R.actual labels)
    (H : RepresentativeHistory R.model (physicalRow D) E)
    (F : Marked.ReceivingExperiment ℝ I.carrier Ω.carrier Γ.carrier B.carrier E)
    (data : ℝ × I.carrier → H.Sample → B.carrier)
    (pay : ℝ → H.Sample → ℝ) (test : I.carrier → H.Sample → ℝ)
    (grid : ChronologyChoice I.carrier)
    (basePrice ε T : ℝ) (v w : (ℝ × I.carrier) → B.carrier → ℝ)
    (tests : ReservedMovingTestsV2 D a (R.model : Measure Γ.carrier) A.original F.test F.pay),
    F.plan = plan ∧ SFinite A.base ∧ T ≤ price + variation + 1 ∧
    Marked.BoundReverseChartReceivesV3 S.native A labels R X Z (physicalRow D) H F data pay test
      grid payBand rankBand K π basePrice price variation ε T key.tied v w ∧
    reservedOtherCreationsOn A labels P.native.slot ∧ ReservedMovingPrefixOnV2 P Z ∧
    (∀ iw ∈ A.orderPiece, F.departure iw.2 = Z.entryLevel (labels iw) ∧
      tests.originalLevel iw.1 = reservedOriginalMeetV2 key (P.native.source (labels iw))) ∧
    selected = reservedActualVariation A grid rankBand .reverse ∧
    parent = fun depth _ => reservedReverseParentVariation A depth

def reservedFixedDepartureV2 {D : Trial} (key : ReservedSourceKeyV2) (rawError : Bool)
    (M : Marked.SourceMoves D 4) : Level :=
  let X := M.reservedSummand
  let G := X.history.original
  let f := if key.originalFirst then X.second else X.first
  let o := if key.originalFirst then X.first else X.second
  let point := fun p => (X.history.contraction.point p).2
  let shallower := fun (p q : List FieldStep) => if p.length ≤ q.length then p else q
  let deeper := fun (p q : List FieldStep) => if p.length ≤ q.length then q else p
  let stem := fun leaf => commonFieldPath G.tree (G.labels (X.original 0)) (G.labels leaf)
  if rawError then
    let meet := fun j : Fin 4 => commonFieldPath G.tree (G.labels f.1) (G.labels (X.original j))
    let earlier := deeper (meet 2) (meet 3)
    let original := commonFieldPath G.tree (G.labels o.1) (G.labels o.2)
    point (shallower (commonFieldPath G.tree (G.labels f.1) (G.labels f.2))
      (deeper (shallower original (meet 0)) earlier))
  else if key.freshPart = .thermal then
    min (pairMeet G o) (point (deeper (stem f.1) (stem f.2)))
  else key.meet M

def reservedFixedStemV2 {D : Trial} (key : ReservedSourceKeyV2) (fixedExterior : Bool)
    (M : Marked.SourceMoves D 4) : Fin M.second.arity :=
  let X := M.reservedSummand
  if fixedExterior then (if key.originalFirst then X.second else X.first).1 else X.original 0

def reservedFixedReadOrderV2 {B : Type} (fixedExterior : Bool) (x : B × ℝ × ℝ) :
    B × ℝ × ℝ :=
  if fixedExterior then (x.1, x.2.2, x.2.1) else x

theorem measurable_reservedFixedReadOrderV2 {B : Type} [MeasurableSpace B] (fixedExterior : Bool) :
    Measurable (reservedFixedReadOrderV2 (B := B) fixedExterior) := by
  cases fixedExterior
  · exact measurable_id
  · exact measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)

def reservedFixedPayingV2 {Y B : Type} [MeasurableSpace Y] [MeasurableSpace B]
    (P : PayingHistory Y B) (law : Measure Y) (fixedExterior : Bool) : PayingHistory Y B :=
  { P with
    law := law
    testLaw := fun y => (P.testLaw y).map (reservedFixedReadOrderV2 fixedExterior)
    measurableTestLaw := by
      intro s hs
      have hm := measurable_reservedFixedReadOrderV2 (B := B) fixedExterior
      simpa only [Measure.map_apply hm hs] using P.measurableTestLaw _ (hm hs) }

def reservedPieceVariationV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key) (S : Set key.Labels) :
    Measure (Level × Level) :=
  let weight : SignedMeasure key.Labels :=
    (P.native.paying.law.restrict S).withDensityᵥ P.native.paying.coefficient
  weight.totalVariation.map Prod.fst

def ReservedFixedV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key)
    (fixedExterior : Bool) (K : ℕ) (C V : ℝ)
    (selected parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  ∃ (B : ReservedMeasuredTypeV2) (S : ReservedPairedRawSourceV3 P B.carrier)
    (count : ℕ → ℕ) (mask : ℕ → ℕ → Set key.Labels),
    (∀ j b, MeasurableSet (mask j b) ∧ mask j b ⊆ P.native.occupied) ∧
    (∀ j b c, b ≠ c → Disjoint (mask j b) (mask j c)) ∧
    (∀ depth j, selected depth j = if depth.isNone then
      ∑ b ∈ Finset.range (count j), reservedPieceVariationV2 P (mask j b) else 0) ∧
    (∀ depth j, parent depth j = if depth.isNone then P.variation else 0) ∧
    ∀ anchor ∈ P.native.occupied,
      let fiber := reservedFixedFiber P.native.occupied P.native.slot fixedExterior anchor
      let law := reservedFixedFiberLaw D π P.native.occupied P.native.slot fixedExterior anchor
      let paying := reservedFixedPayingV2 S.native.paying law fixedExterior
      ∃ (Ω Γ E : ReservedMeasuredTypeV2)
        (plan : Marked.RepresentativePlan E.carrier)
        (R : RetainedData key.Labels Ω.carrier Γ.carrier B.carrier)
        (F : Marked.FixedNativePieceV3 (physicalRow D) P.arity P.arity 3 paying)
        (X : Marked.FixedRawObservation F R.actual)
        (H : RepresentativeHistory R.model (physicalRow D) E.carrier)
        (G : Marked.FixedReceivingExperiment (I := key.Labels) (Ω := Ω.carrier) (B := B.carrier) H)
        (v outside : key.Labels → B.carrier → ℝ) (grid : ChronologyChoice key.Labels)
        (sample : Γ.carrier → Sample D) (ε T : ℝ),
        F.piece = fiber ∧ G.plan = plan ∧
        Marked.BoundFixedReceiverOnV3 F R X H G v ∧
        Marked.GridAtPrecision R.model R.modelPrefix grid D.N K ε T (fun _ _ => G.terminal ∘ H.sample) ∧
        T ≤ C + V + 1 ∧
        (∀ j, grid.zeroOrigin.count none 0 j ≤ count j) ∧
        F.path = P.native.path ∧ F.mark = P.native.mark ∧
        Measurable (Function.uncurry outside) ∧
        Measurable sample ∧ (R.model : Measure Γ.carrier).map sample = physicalLaw D ∧
        (∫ x, (G.terminal (H.sample x))^2 ∂(R.model : Measure Γ.carrier)) ≤
          (∫ x, (if fixedExterior then x.2.1 else x.2.2)^2 ∂P.native.paying.testLaw anchor) ∧
        ∀ y ∈ fiber,
          let M := P.native.source y
          HEq (F.tree y) M.reservedSummand.history.original ∧
          HEq (F.draw y) (P.native.draw y) ∧
          HEq (F.data y) (S.observe y) ∧
          F.tests y = (fun x => (reservedFixedReadOrderV2 fixedExterior (P.native.test y x)).2) ∧
          (F.stem y).val = (reservedFixedStemV2 key fixedExterior M).val ∧
          List.ofFn (fun i => (F.side y i).val) = (P.retainedSides y).map Fin.val ∧
          F.entryLevel y = reservedFixedDepartureV2 key rawError M ∧
          grid.exteriorDeparture y = F.entryLevel y ∧ R.departure y = F.entryLevel y ∧
          (∀ j b, y ∈ mask j b ↔ b < grid.zeroOrigin.count none 0 j ∧
            grid.zeroOrigin.exterior none 0 j y = some b) ∧
          Measurable[R.actualField y] (outside y ∘ R.observe y) ∧
          (∀ x, outside y (R.observe y x) = X.first y x) ∧
          ∀ x, outside y (R.represent y x) =
            if fixedExterior then centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x)
            else reservedCenteredExterior D a y.1.2 (reservedOriginalMeetV2 key M) (sample x)

inductive ReservedMeetV2
  | onStem | fixedJoint | fixed | forward | reverse | unusedThermal | jointThermal | tiny
  deriving DecidableEq

def ReservedUnprojectedPrefixV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key) (V : ℝ)
    (selected parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  let Other := {j : Fin key.rankCount // j ≠ P.native.slot}
  let I := (Level × Level) × (Other → ℝ)
  let join := fun (i : I) (w : ℝ) =>
    (i.1, fun j => if h : j = P.native.slot then w else i.2 ⟨j,h⟩)
  let region := {iw : I × ℝ | join iw.1 iw.2 ∈ P.native.occupied ∧ iw.2 ∈ Ioo 0 (1-D.s)}
  let k := fun (i : I) (w : ℝ) => if (i,w) ∈ region then P.native.paying.coefficient (join i w) else 0
  let μ := π.prod (Measure.pi (fun _ : Other => freeRanks D.s))
  RankCoefficientOn D region k V ∧
  ∀ depth j,
    let charge := exteriorOccurrences Prod.fst ((rankCells depth).map (fun h =>
      μ.withDensityᵥ (rankContrast D.s k depth h)))
    selected depth j = charge ∧ parent depth j = charge

def ReservedJointPrefixV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key) : Prop :=
  ∀ anchor ∈ P.native.occupied,
    let fiber := {y ∈ P.native.occupied | (rawError = true → y.1 = anchor.1) ∧
      ∀ j, j ≠ P.native.slot → y.2 j = anchor.2 j}
    ∃ (Ω : ReservedMeasuredTypeV2) (Q : ProbabilityMeasure Ω.carrier)
      (originalSample freshSample : Ω.carrier → Sample D) (Z : Ω.carrier → ℝ),
      Measurable originalSample ∧ (Q : Measure Ω.carrier).map originalSample = physicalLaw D ∧
      Measurable freshSample ∧ (Q : Measure Ω.carrier).map freshSample = physicalLaw D ∧
      Measurable Z ∧
      (rawError = true → (Q : Measure Ω.carrier).map Z =
        (P.native.paying.testLaw anchor).map (fun x => x.2.1)) ∧
      ∀ y ∈ fiber, (P.native.paying.testLaw y).map Prod.snd = (Q : Measure Ω.carrier).map (fun x =>
        (if rawError then Z x else reservedCenteredExterior D a y.1.2
          (reservedOriginalMeetV2 key (P.native.source y)) (originalSample x),
          centeredSelf D (freeQuantile D (y.2 P.native.slot)) (freshSample x)))

def ReservedIntactStemV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key) : Prop :=
  ∀ y ∈ P.native.occupied,
    let M := P.native.source y
    let X := M.reservedSummand
    let fresh := pairMeet X.history.original (if key.originalFirst then X.second else X.first)
    key.meet M = fresh ∧
    (P.native.paying.testLaw y).map Prod.snd = (physicalLaw D).map (fun x =>
      (reservedCenteredExterior D a y.1.2 (reservedOriginalMeetV2 key M) x,
        centeredSelf D fresh x))

structure ReservedCoverPieceV2 (D : Trial) (π : Measure (Level × Level)) (a : ℝ)
    {exterior : Set (Level × Level)} (paired : ReservedPairedAppendsV3 D exterior)
    (rawError : Bool) (payBand K : ℕ) (C V : ℝ) where
  key : ReservedSourceKeyV2
  term : ReservedPairedNativePieceV3 D π a rawError paired key
  bands : Fin key.rankCount → ℕ
  freeOccurrence : ∀ j, FreeOccurrenceBound D (bands j) C term.native.paying.law (fun z => z.2 j)
  route : ReservedMeetV2
  tinyRoute : term.native.paying.law ≠ 0 →
    (route = .tiny ↔ bandValue D.s (bands term.native.slot) < (D.N : ℝ)⁻¹)
  selected : Option ℕ → ℕ → Measure (Level × Level)
  parent : Option ℕ → ℕ → Measure (Level × Level)
  receives :
    let rankBand := bands term.native.slot
    let unconditional := ∀ depth j, selected depth j = term.variation ∧ parent depth j = term.variation
    if term.native.paying.law = 0 then selected = 0 ∧ parent = 0 else
    match route with
    | .onStem => rawError = false ∧ key.freshPart = .prefix ∧ ReservedIntactStemV2 term ∧
      ReservedUnprojectedPrefixV2 term V selected parent
    | .fixedJoint => key.freshPart = .prefix ∧ ReservedJointPrefixV2 term ∧
      (if rawError then unconditional else ReservedUnprojectedPrefixV2 term V selected parent)
    | .fixed => ∃ fixedExterior : Bool,
      (rawError = true → key.freshPart = .prefix ∧ fixedExterior = true) ∧
      (key.freshPart = .thermal → fixedExterior = false) ∧
      ReservedFixedV2 term fixedExterior K C V selected parent
    | .forward => ∃ (h : rawError = false) (E : ReservedMeasuredTypeV2)
        (plan : Marked.RepresentativePlan E.carrier),
      key.freshPart = .prefix ∧ ReservedForwardV2 (h ▸ term) plan payBand rankBand K C V selected parent
    | .reverse => ∃ (h : rawError = false) (E : ReservedMeasuredTypeV2)
        (plan : Marked.RepresentativePlan E.carrier),
      key.freshPart = .prefix ∧ ReservedReverseV2 (h ▸ term) plan payBand rankBand K C V selected parent
    | .unusedThermal => rawError = false ∧ key.freshPart = .thermal ∧ unconditional ∧
      ∀ y : term.native.occupied, ∃ retainStemSpin, term.thermalDeparture y retainStemSpin
    | .jointThermal => rawError = true ∧ key.freshPart = .thermal ∧ unconditional
    | .tiny => unconditional ∧
      ((freeMeasure D).restrict (cdfBand D rankBand)).real univ ≤ 2 * bandValue D.s rankBand

def ReservedCoverPieceV2.toReservedPairedNativeCoverPieceV3 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} {payBand K : ℕ} {C V : ℝ}
    (P : ReservedCoverPieceV2 D π a paired rawError payBand K C V) :
    ReservedPairedNativeCoverPieceV3 D π a rawError paired :=
  ⟨P.key, P.term⟩

structure ReservedReceiverCoverV2 (D : Trial) (π : Measure (Level × Level))
    (payBand : ℕ) (C V a : ℝ) where
  moment : MomentTrial D
  exterior : Set (Level × Level)
  exteriorMeasurable : MeasurableSet exterior
  exteriorLaw : π.restrict exterior = π
  paired : ReservedPairedAppendsV3 D exterior
  count : Bool → ℕ → ℕ
  pieces : ∀ rawError K, Fin (count rawError K) →
    ReservedCoverPieceV2 D π a paired rawError payBand K C V
  partition : ∀ rawError K, ReservedPairedSourcePartitionV3 paired
    (fun j => (pieces rawError K j).toReservedPairedNativeCoverPieceV3)

namespace ReservedReceiverCoverV2

variable {D : Trial} {π : Measure (Level × Level)} {payBand : ℕ} {C V a : ℝ}
  (cover : ReservedReceiverCoverV2 D π payBand C V a)

def nativePieces (rawError : Bool) (K : ℕ) :
    Fin (cover.count rawError K) → ReservedPairedNativeCoverPieceV3 D π a rawError cover.paired :=
  fun j => (cover.pieces rawError K j).toReservedPairedNativeCoverPieceV3

def occurrenceBounds (rawError : Bool) (K : ℕ) (C₁ : ℝ)
    (charge : Fin (cover.count rawError K) → Measure (Level × Level)) : Prop :=
  reservedOccurrenceBounds D π payBand C₁
    (∑ j, if (cover.pieces rawError K j).key.tied then 0 else charge j)
    (∑ j, if (cover.pieces rawError K j).key.tied then charge j else 0)

end ReservedReceiverCoverV2

structure ReservedCoverOccurrenceV2 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a)
    (C₁ : ℝ) : Prop where
  base : ∀ rawError K, cover.occurrenceBounds rawError K C₁
    (fun j => (cover.pieces rawError K j).term.variation)
  selected : ∀ rawError K rankBand depth j, cover.occurrenceBounds rawError K C₁
    (fun l => let piece := cover.pieces rawError K l
      if piece.bands piece.term.native.slot = rankBand then piece.selected depth j else 0)
  parent : ∀ rawError K rankBand depth j, cover.occurrenceBounds rawError K C₁
    (fun l => let piece := cover.pieces rawError K l
      if piece.bands piece.term.native.slot = rankBand then piece.parent depth j else 0)

theorem reservedMeasurePrice_monoV2 {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    {C C' : ℝ} (h : C ≤ C') : ENNReal.ofReal C • μ ≤ ENNReal.ofReal C' • μ := by
  intro E
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) (by positivity)

theorem ReservedCoverOccurrenceV2.mono {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a C₁ C₂ : ℝ} {cover : ReservedReceiverCoverV2 D π payBand C V a}
    (h : ReservedCoverOccurrenceV2 cover C₁) (hC : C₁ ≤ C₂) :
    ReservedCoverOccurrenceV2 cover C₂ := by
  have hmono {s t : Measure (Level × Level)} (hb : reservedOccurrenceBounds D π payBand C₁ s t) :
      reservedOccurrenceBounds D π payBand C₂ s t := by
    obtain ⟨hj, hs₁, hs₂, ht₁, ht₂⟩ := hb
    have hj' := reservedMeasurePrice_monoV2 π hC
    have hm := reservedMeasurePrice_monoV2 ((freeMeasure D).restrict (cdfBand D payBand)) hC
    exact ⟨hj.trans hj', hs₁.trans hm, hs₂.trans hm, ht₁.trans hm, ht₂.trans hm⟩
  exact ⟨fun raw K => hmono (h.base raw K),
    fun raw K band depth j => hmono (h.selected raw K band depth j),
    fun raw K band depth j => hmono (h.parent raw K band depth j)⟩

def ReservedCoverUnusedThermalV3 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a) : Prop :=
  ∀ rawError K j,
    let piece := cover.pieces rawError K j
    piece.term.native.paying.law ≠ 0 → piece.route = .unusedThermal →
    ∀ y : piece.term.native.occupied, ∃ retainStemSpin,
      piece.term.thermalDeparture y retainStemSpin ∧ piece.term.unusedThermalKernel y retainStemSpin

def ReservedProjectionCertificateV2 (D : Trial) (π : Measure (Level × Level))
    (payBand : ℕ) (C V a : ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ C ∧
    ∃ cover : ReservedReceiverCoverV2 D π payBand C₀ V a,
      (∀ rawError K, ReservedPairedPhaseExhaustionV3 (cover.nativePieces rawError K)) ∧
      ReservedCoverOccurrenceV2 cover C ∧ ReservedCoverUnusedThermalV3 cover

theorem ReservedProjectionCertificateV2.nativePrices {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a : ℝ} (h : ReservedProjectionCertificateV2 D π payBand C V a)
    (rawError : Bool) (K : ℕ) :
    ∃ (C₀ : ℝ) (exterior : Set (Level × Level))
      (paired : ReservedPairedAppendsV3 D exterior) (n : ℕ)
      (pieces : Fin n → ReservedCoverPieceV2 D π a paired rawError payBand K C₀ V),
      0 < C₀ ∧ C₀ ≤ C ∧
      ReservedPairedSourcePartitionV3 paired (fun j => (pieces j).toReservedPairedNativeCoverPieceV3) ∧
      reservedReplacementIntegral D π a rawError = ∑ j, (pieces j).term.price := by
  obtain ⟨C₀, hC₀, hC, cover, phases, _, _⟩ := h
  exact ⟨C₀, cover.exterior, cover.paired, cover.count rawError K, cover.pieces rawError K, hC₀, hC,
    cover.partition rawError K, reservedReplacementIntegral_eq_pairedPricesV3 (phases rawError K)⟩

end SKUpper
