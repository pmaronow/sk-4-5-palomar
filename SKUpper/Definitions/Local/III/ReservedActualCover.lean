module
public import SKUpper.Definitions.Local.III.ReservedActualReceiving
public import SKUpper.Definitions.Local.II.RankProjection

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def reservedFixedFiber {r : ℕ} (S : Set (ReservedActualLabels r))
    (slot : Fin r) (fixedExterior : Bool) (anchor : ReservedActualLabels r) :=
  {i ∈ S | if fixedExterior then
    i.1 = anchor.1 ∧ ∀ j, j ≠ slot → i.2 j = anchor.2 j
  else i.2 = anchor.2}

def reservedFixedFiberLaw {r : ℕ} (D : Trial) (π : Measure (Level × Level))
    (S : Set (ReservedActualLabels r)) (slot : Fin r) (fixedExterior : Bool)
    (anchor : ReservedActualLabels r) : Measure (ReservedActualLabels r) :=
  (if fixedExterior then (freeRanks D.s).map (fun w => (anchor.1,Function.update anchor.2 slot w))
    else π.map (fun z => (z,anchor.2))).restrict (reservedFixedFiber S slot fixedExterior anchor)

def ReservedActualFixed {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)
    (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r))
    (fixedExterior : Bool) (precision : ℕ) (C V : ℝ)
    (variation parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  ∃ (count : ℕ → ℕ) (mask : ℕ → ℕ → Set (ReservedActualLabels r)),
    (∀ j b, MeasurableSet (mask j b) ∧ mask j b ⊆ S) ∧
    (∀ j b c, b ≠ c → Disjoint (mask j b) (mask j c)) ∧
    (∀ depth j, variation depth j = if depth.isNone then
      ((List.range (count j)).map (fun b => P.variation π (mask j b))).sum else 0) ∧
    (∀ depth j, parent depth j = if depth.isNone then P.variation π S else 0) ∧
    ∀ anchor ∈ S,
      let fiber := reservedFixedFiber S P.slot fixedExterior anchor
      ∃ (u : ℕ) (Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)),
        P.BindsNative π S u Q ∧
        ∃ (Ω Γ E : ReservedActualSpace)
          (R : RetainedData (ReservedActualLabels r) Ω.carrier Γ.carrier B)
          (G : ReservedActualLabels r → OriginalTree u)
          (draw : ReservedActualLabels r → Fin u → Fin u)
          (X : ReservedActualLabels r → Ω.carrier → ObservedTreeSample D.N u 3)
          (H : RepresentativeHistory R.model (physicalRow D) E.carrier)
          (plan : Marked.RepresentativePlan E.carrier)
          (entry : ReservedActualLabels r → MeasurableSpace Ω.carrier)
          (data : ReservedActualLabels r → H.Sample → B)
          (terminal : H.Sample → ℝ)
          (Y W : ReservedActualLabels r → Ω.carrier → ℝ)
          (Z : Γ.carrier → ℝ) (v outside : ReservedActualLabels r → B → ℝ)
          (sample : Γ.carrier → Sample D)
          (grid : ChronologyChoice (ReservedActualLabels r)) (ε T : ℝ),
          let data₀ := fun i x => (Q.test i x).1
          let test₀ := fun i x => if fixedExterior then (Q.test i x).2.1 else (Q.test i x).2.2
          R.pay = reservedFixedFiberLaw D π S P.slot fixedExterior anchor ∧
          plan.realized H ∧
          Measurable sample ∧ (R.model : Measure Γ.carrier).map sample = physicalLaw D ∧
          0 ≤ ε ∧ T ≤ C + V + 1 ∧
          Marked.GridAtPrecision R.model R.modelPrefix grid D.N precision ε T (fun _ _ => Z) ∧
          BoundFixedReceiverOn R fiber (physicalRow D) (physicalRow D) G draw Q.path Q.mark X
            data₀ test₀ H data terminal Y Z v ∧
          Marked.DesignatedReceiverOn R fiber entry grid.exteriorDeparture
            (fun i x => data₀ i (X i x)) (fun i x => data i (H.sample x))
            (fun i x => test₀ i (X i x)) Y ∧
          (∫ x, (Z x)^2 ∂(R.model : Measure Γ.carrier)) ≤
            ∫ x, (if fixedExterior then x.2.1 else x.2.2)^2 ∂P.observations anchor ∧
          (∀ j, grid.prefixLengthsV2.count none 0 j ≤ count j) ∧
          ∀ i ∈ fiber, ∀ hi : i ∈ P.occupied,
            let z : P.occupied := ⟨i,hi⟩
            let departure := if rawError then (P.rawErrorMeet z).2 else
              if P.freshPart = .thermal then P.thermalDeparture z else (P.separator z).2
            HEq (G i) (P.summand z).history.original ∧
            (∀ j, (draw i j).val = (Q.draw i j).val) ∧
            grid.exteriorDeparture i = departure ∧
            (∀ j b, i ∈ mask j b ↔
              b < grid.prefixLengthsV2.count none 0 j ∧
                grid.prefixLengthsV2.exterior none 0 j i = some b) ∧
            (∀ x, W i x = outside i (R.observe i x) ∧
              W i x = (if fixedExterior then (Q.test i (X i x)).2.2 else (Q.test i (X i x)).2.1)) ∧
            (∀ x, outside i (R.represent i x) =
              if fixedExterior then centeredSelf D (freeQuantile D (i.2 P.slot)) (sample x)
              else reservedCenteredExterior D a i.1.2
                (pairMeet (P.summand z).history.original (P.originalPair z)) (sample x)) ∧
            Measurable[R.actualField i] (W i) ∧
            (R.actual : Measure Ω.carrier).map (fun x =>
              (R.observe i x, if fixedExterior then (Y i x,W i x) else (W i x,Y i x))) =
              P.observations i

def ReservedActualJointPrefix {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)
    (S : Set (ReservedActualLabels r)) : Prop :=
  ∀ anchor ∈ S,
    let fiber := {i ∈ S | (rawError = true → i.1 = anchor.1) ∧
      ∀ j, j ≠ P.slot → i.2 j = anchor.2 j}
    ∃ (Ω : ReservedActualSpace) (Q : ProbabilityMeasure Ω.carrier)
      (originalSample freshSample : Ω.carrier → Sample D) (Z : Ω.carrier → ℝ),
      Measurable originalSample ∧ (Q : Measure Ω.carrier).map originalSample = physicalLaw D ∧
      Measurable freshSample ∧ (Q : Measure Ω.carrier).map freshSample = physicalLaw D ∧
      Measurable Z ∧
      (rawError = true → (Q : Measure Ω.carrier).map Z = (P.observations anchor).map
        (fun x => x.2.1)) ∧
      ∀ i ∈ fiber, ∀ hi : i ∈ P.occupied,
        let y : P.occupied := ⟨i,hi⟩
        let o := pairMeet (P.summand y).history.original (P.originalPair y)
        (P.observations i).map Prod.snd = (Q : Measure Ω.carrier).map (fun x =>
          (if rawError then Z x else reservedCenteredExterior D a i.1.2 o (originalSample x),
            centeredSelf D (freeQuantile D (i.2 P.slot)) (freshSample x)))

def ReservedTinyOn {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)
    (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r)) (rankBand : ℕ)
    (variation parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  let y := bandValue D.s rankBand
  let ν := (freeMeasure D).restrict (cdfBand D rankBand)
  y < (D.N:ℝ)⁻¹ ∧ ν.real univ ≤ 2*y ∧
  ∀ depth j, variation depth j = P.variation π S ∧ parent depth j = P.variation π S

def ReservedUnprojectedPrefixOn {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)
    (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r)) (V : ℝ)
    (variation parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  let Other := {j : Fin r // j ≠ P.slot}
  let I := (Level × Level) × (Other → ℝ)
  let join := fun (i : I) (w : ℝ) =>
    (i.1, fun j => if h : j = P.slot then w else i.2 ⟨j,h⟩)
  let region := {iw : I × ℝ | join iw.1 iw.2 ∈ S ∧ iw.2 ∈ Ioo 0 (1-D.s)}
  let k := fun (i : I) (w : ℝ) => if (i,w) ∈ region then P.coefficient (join i w) else 0
  let μ := π.prod (Measure.pi (fun _ : Other => freeRanks D.s))
  RankCoefficientOn D region k V ∧
  ∀ depth j,
    let charge := exteriorOccurrences Prod.fst
      ((rankCells depth).map (fun h => μ.withDensityᵥ (fun i => rankContrast D.s k depth h i)))
    variation depth j = charge ∧ parent depth j = charge

structure ReservedActualPiece {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)
    (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r))
    (payBand precision : ℕ) (C V : ℝ) where
  bands : Fin r → ℕ
  freeOccurrence : ∀ j, FreeOccurrenceBound D (bands j) C (Marked.creationMeasure π D.s r S)
    (fun z => z.2 j)
  variation : Option ℕ → ℕ → Measure (Level × Level)
  parent : Option ℕ → ℕ → Measure (Level × Level)
  route : ReservedActualRoute
  tinyRoute : Marked.creationMeasure π D.s r S ≠ 0 →
    (route = .tiny ↔ bandValue D.s (bands P.slot) < (D.N:ℝ)⁻¹)
  receives :
    let unconditional := ∀ depth j, variation depth j = P.variation π S ∧ parent depth j = P.variation π S
    if Marked.creationMeasure π D.s r S = 0 then
      ∀ depth j, variation depth j = 0 ∧ parent depth j = 0
    else
      match route with
      | .onStem => rawError = false ∧ P.freshPart = .prefix ∧ P.IntactStemOn S ∧
        ReservedUnprojectedPrefixOn P π S V variation parent
      | .fixedJoint => P.freshPart = .prefix ∧ ReservedActualJointPrefix P S ∧
        (if rawError then unconditional else ReservedUnprojectedPrefixOn P π S V variation parent)
      | .fixed => ∃ fixedExterior : Bool,
        (rawError = true → P.freshPart = .prefix ∧ fixedExterior = true) ∧
        (P.freshPart = .thermal → fixedExterior = false) ∧
        ReservedActualFixed P π S fixedExterior precision C V variation parent
      | .forward => ∃ h : rawError = false, P.freshPart = .prefix ∧
        ReservedActualForward (h ▸ P) π S payBand (bands P.slot) precision C V variation parent
      | .reverse => ∃ h : rawError = false, P.freshPart = .prefix ∧
        ReservedActualReverse (h ▸ P) π S payBand (bands P.slot) precision C V variation parent
      | .unusedThermal => rawError = false ∧ P.freshPart = .thermal ∧ P.UnusedThermalOn S ∧ unconditional
      | .jointThermal => rawError = true ∧ P.freshPart = .thermal ∧ unconditional
      | .tiny => ReservedTinyOn P π S (bands P.slot) variation parent

structure ReservedActualRow (D : Trial) (π : Measure (Level × Level)) (a : ℝ)
    (rawError : Bool) (payBand precision : ℕ) (C V : ℝ) where
  B : ReservedActualSpace
  r : ℕ
  term : ReservedActualTerm D a rawError r B.carrier
  integrable : Integrable term.integrand (Marked.creationMeasure π D.s r term.occupied)
  count : ℕ
  partition : Marked.CreationPartition term.occupied count
  piece : (j : Fin count) → ReservedActualPiece term π (partition.piece j) payBand precision C V

def reservedOccurrenceBounds (D : Trial) (π : Measure (Level × Level))
    (payBand : ℕ) (C : ℝ) (strict tied : Measure (Level × Level)) : Prop :=
  let ν := ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D payBand)
  strict + tied ≤ ENNReal.ofReal C • π ∧
  strict.map Prod.fst ≤ ν ∧ strict.map Prod.snd ≤ ν ∧
  (tied.map diagonalMap).map Prod.fst ≤ ν ∧ (tied.map diagonalMap).map Prod.snd ≤ ν

def reservedActualPhaseValue (D : Trial) (a : ℝ) (rawError tied : Bool)
    (z : Level × Level) : ℝ :=
  if z.2 < z.1 then
    (if tied then 1 else -1) * responseWeight D z *
      withProtectedAppends D (if tied then z.2 else z.1) z.2
        (fun A => reservedReplacementWith D z.2 a A rawError)
  else 0

def ReservedActualMeetCertificate (D : Trial) (π : Measure (Level × Level))
    (payBand : ℕ) (C V a : ℝ) : Prop :=
  MomentTrial D ∧
  ∀ (rawError : Bool) (precision : ℕ), 0 < precision →
    ∃ rows : List (ReservedActualRow D π a rawError payBand precision C V),
      (∀ᵐ z ∂π, ∀ phase : Bool,
        reservedActualPhaseValue D a rawError phase z =
          ((rows.filter (fun R => R.term.tied == phase)).map (fun R =>
            ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum) ∧
      let strict := rows.filter (fun R => !R.term.tied)
      let tied := rows.filter (fun R => R.term.tied)
      let base := fun (L : List (ReservedActualRow D π a rawError payBand precision C V)) =>
        (L.map (fun R => R.term.variation π R.term.occupied)).sum
      reservedOccurrenceBounds D π payBand C (base strict) (base tied) ∧
      ∀ rankBand depth j,
        let expense := fun (parent : Bool) (L : List (ReservedActualRow D π a rawError payBand precision C V)) =>
          (L.map (fun R => ∑ b : Fin R.count,
            let P := R.piece b
            if P.bands R.term.slot = rankBand then
              (if parent then P.parent depth j else P.variation depth j)
            else 0)).sum
        reservedOccurrenceBounds D π payBand C (expense false strict) (expense false tied) ∧
        reservedOccurrenceBounds D π payBand C (expense true strict) (expense true tied)

end SKUpper
