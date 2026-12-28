module
public import SKUpper.Definitions.Local.III.ReservedActualSource
public import SKUpper.Marked.BindingV2
public import SKUpper.Definitions.Local.II.MomentData

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper
open QuantitativePaper

structure ReservedActualSpace where
  carrier : Type
  measurable : MeasurableSpace carrier

instance reservedActualCarrierMeasurableSpace (A : ReservedActualSpace) : MeasurableSpace A.carrier :=
  A.measurable

inductive ReservedActualRoute
  | onStem | fixedJoint | fixed | forward | reverse | unusedThermal | jointThermal | tiny

def reservedCenteredExterior (D : Trial) (a : ℝ) (q o : Level) (x : Sample D) : ℝ :=
  let U := fun y => reservedClip D q a (centeredSelf D q y) (centeredSelf D o y)
  U x - ∫ y, U y ∂physicalLaw D

namespace ReservedActualTerm
variable {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
  {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)

def rawErrorMeet (z : P.occupied) : TreeAddress (P.summand z).history.vertices :=
  let X := P.summand z
  let G := X.history.original
  let f := G.labels (P.freshPair z).1
  let meet := fun j : Fin 4 => commonFieldPath G.tree f (G.labels (X.original j))
  let w := if (meet 2).length ≤ (meet 3).length then meet 3 else meet 2
  let o := P.originalPair z
  let original := commonFieldPath G.tree (G.labels o.1) (G.labels o.2)
  let stem := if original.length ≤ (meet 0).length then original else meet 0
  let b := if w.length ≤ stem.length then stem else w
  let p := P.freshPath z
  X.history.contraction.point (if p.length ≤ b.length then p else b)

def thermalDeparture (z : P.occupied) : Level :=
  let X := P.summand z
  let G := X.history.original
  let f := P.freshPair z
  let p := P.stemMeetPath z f.1
  let q := P.stemMeetPath z f.2
  let stem := if p.length ≤ q.length then q else p
  min (pairMeet G (P.originalPair z)) (X.history.contraction.point stem).2

def UnusedThermalOn (S : Set (ReservedActualLabels r)) : Prop :=
  ∀ y ∈ S, ∀ h : y ∈ P.occupied,
    let z : P.occupied := ⟨y,h⟩
    let X := P.summand z
    let f := P.freshPair z
    let G := X.history.original
    let q := pairMeet G f
    let w : Fin 3 := if P.originalFirst then 2 else 1
    let μ := physicalSummandLaw D X 2 3
    let Ω := ObservedTreeSample D.N X.arity 3
    let ambient := inferInstanceAs (MeasurableSpace Ω)
    let state := fun x : Ω => (x.1, x.2.2 w)
    let past := MeasurableSpace.comap state inferInstance
    let retained := past ⊔ MeasurableSpace.comap
      (fun x : Ω => (P.retains z x, (P.readout z x).2.1)) inferInstance
    ∃ Q : @ProbabilityMeasure Ω ambient, @ProbabilityMeasure.toMeasure Ω ambient Q = μ ∧
      @CompatibleContinuation Ω (Configuration D.N × Configuration D.N) ambient inferInstance
        Q past retained (fun x => (x.2.1 f.1,x.2.1 f.2))
        (fun x =>
          let k := QuantitativeFollowup.cavityVectorEndpointSpinKernel (n := D.N)
            D.profile.val D.β (oldTime D) (oldTimeBound D) q
            ((x.1,0),WithLp.toLp 2 (x.2.2 w))
          k.prod k)

def IntactStemOn (S : Set (ReservedActualLabels r)) : Prop :=
  ∀ y ∈ S, ∀ h : y ∈ P.occupied,
    let z : P.occupied := ⟨y,h⟩
    let X := P.summand z
    let G := X.history.original
    let q := y.1.2
    let original := pairMeet G (P.originalPair z)
    let fresh := pairMeet G (P.freshPair z)
    P.onStem z ∧
    (P.observations y).map Prod.snd = (physicalLaw D).map (fun x =>
      (reservedCenteredExterior D a q original x, centeredSelf D fresh x))

end ReservedActualTerm

def reservedActualVariation {D : Trial} {J : Type} [MeasurableSpace J]
    (A : TwoAppendChart D J 4) (C : ChronologyChoice J) (rankBand : ℕ)
    (order : ReceivingOrder) (depth : Option ℕ) (j : ℕ) : Measure (Level × Level) :=
  let C := C.prefixLengthsV2
  if order = .reverse then
    ((rankCells depth).flatMap fun h =>
      let signed : SignedMeasure J := A.base.withDensityᵥ (rankContrast D.s A.coefficient depth h)
      (List.range (C.count depth h j)).map fun b =>
        (signed.totalVariation.prod (reverseSelectorRank D rankBand C depth h j b)).map
          (A.original ∘ Prod.fst)).sum
  else
    let sections := selectorSections D.s A.coefficient depth order C j
    exteriorOccurrences A.original (sections.map (fun f => A.base.withDensityᵥ f))

def reservedReverseParentVariation {D : Trial} {J : Type} [MeasurableSpace J]
    (A : TwoAppendChart D J 4) (depth : Option ℕ) : Measure (Level × Level) :=
  exteriorOccurrences A.original ((rankCells depth).map (fun h =>
    A.base.withDensityᵥ (rankContrast D.s A.coefficient depth h)))

def ReservedActualForward {D : Trial} {a : ℝ} {r : ℕ} {B : Type} [MeasurableSpace B]
    (P : ReservedActualTerm D a false r B) (π : Measure (Level × Level))
    (S : Set (ReservedActualLabels r)) (payBand rankBand precision : ℕ) (C V : ℝ)
    (variation parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  ∃ (u : ℕ) (Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)),
    P.BindsNative π S u Q ∧
    ∃ (J Ω Γ E : ReservedActualSpace) (A : TwoAppendChart D J.carrier 4)
      (labels : J.carrier × ℝ → ReservedActualLabels r)
      (R : RetainedData (J.carrier × ℝ) Ω.carrier Γ.carrier B)
      (X : ChartObservation A R.actual (physicalRow D) u 3)
      (H : RepresentativeHistory R.model (physicalRow D) E.carrier)
      (F : Marked.ReceivingExperiment J.carrier ℝ Ω.carrier Γ.carrier B E.carrier)
      (data : J.carrier × ℝ → H.Sample → B)
      (pay : J.carrier → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
      (originalSample freshSample : Γ.carrier → Sample D) (originalLevel : J.carrier → Level)
      (grid : ChronologyChoice J.carrier) (basePrice ε T : ℝ)
      (v w : J.carrier × ℝ → B → ℝ),
      Measurable originalSample ∧ (R.model : Measure Γ.carrier).map originalSample = physicalLaw D ∧
      Measurable freshSample ∧ (R.model : Measure Γ.carrier).map freshSample = physicalLaw D ∧
      Measurable originalLevel ∧
      (∀ i, originalLevel i ∈ ({(A.original i).2,
        if P.tied then (A.original i).2 else (A.original i).1} : Set Level)) ∧
      0 ≤ ε ∧ T ≤ C + V + 1 ∧
      Marked.BoundForwardChartReceivesV2 Q A labels R X (physicalRow D) H F
        data pay test grid payBand rankBand precision π basePrice C V ε T P.tied v w ∧
      (∀ iw ∈ A.orderPiece, ∀ hz : labels iw ∈ P.occupied,
        let y : P.occupied := ⟨labels iw,hz⟩
        let o := pairMeet (P.summand y).history.original (P.originalPair y)
        F.departure iw.1 = (P.separator y).2 ∧ originalLevel iw.1 = o) ∧
      (∀ i x, F.pay i x =
        reservedCenteredExterior D a (A.original i).2 (originalLevel i) (originalSample x)) ∧
      (∀ w x, F.test w x = centeredSelf D (freeQuantile D w) (freshSample x)) ∧
      (∀ depth j, variation depth j = reservedActualVariation A grid rankBand .forward depth j ∧
        parent depth j = reservedActualVariation A grid rankBand .unprojected depth j)

def ReservedActualReverse {D : Trial} {a : ℝ} {r : ℕ} {B : Type} [MeasurableSpace B]
    (P : ReservedActualTerm D a false r B) (π : Measure (Level × Level))
    (S : Set (ReservedActualLabels r)) (payBand rankBand precision : ℕ) (C V : ℝ)
    (variation parent : Option ℕ → ℕ → Measure (Level × Level)) : Prop :=
  ∃ (u : ℕ) (Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)),
    P.BindsNative π S u Q ∧
    ∃ (J Ω Γ E : ReservedActualSpace) (A : TwoAppendChart D J.carrier 4)
      (labels : J.carrier × ℝ → ReservedActualLabels r)
      (R : RetainedData (ℝ × J.carrier) Ω.carrier Γ.carrier B)
      (X : ChartObservation A R.actual (physicalRow D) u 3)
      (H : RepresentativeHistory R.model (physicalRow D) E.carrier)
      (F : Marked.ReceivingExperiment ℝ J.carrier Ω.carrier Γ.carrier B E.carrier)
      (data : ℝ × J.carrier → H.Sample → B)
      (pay : ℝ → H.Sample → ℝ) (test : J.carrier → H.Sample → ℝ)
      (originalSample freshSample : Γ.carrier → Sample D) (originalLevel : J.carrier → Level)
      (grid : ChronologyChoice J.carrier) (basePrice ε T : ℝ)
      (v w : ℝ × J.carrier → B → ℝ),
      Measurable originalSample ∧ (R.model : Measure Γ.carrier).map originalSample = physicalLaw D ∧
      Measurable freshSample ∧ (R.model : Measure Γ.carrier).map freshSample = physicalLaw D ∧
      Measurable originalLevel ∧
      (∀ i, originalLevel i ∈ ({(A.original i).2,
        if P.tied then (A.original i).2 else (A.original i).1} : Set Level)) ∧
      0 ≤ ε ∧ T ≤ C + V + 1 ∧
      Marked.BoundReverseChartReceivesV2 Q A labels R X (physicalRow D) H F
        data pay test grid payBand rankBand precision π basePrice C V ε T P.tied v w ∧
      (∀ iw ∈ A.orderPiece, ∀ hz : labels iw ∈ P.occupied,
        let y : P.occupied := ⟨labels iw,hz⟩
        let o := pairMeet (P.summand y).history.original (P.originalPair y)
        F.departure iw.2 = (P.separator y).2 ∧ originalLevel iw.1 = o) ∧
      (∀ i x, F.test i x =
        reservedCenteredExterior D a (A.original i).2 (originalLevel i) (originalSample x)) ∧
      (∀ w x, F.pay w x = centeredSelf D (freeQuantile D w) (freshSample x)) ∧
      (∀ depth j, variation depth j = reservedActualVariation A grid rankBand .reverse depth j ∧
        parent depth j = reservedReverseParentVariation A depth)

end SKUpper
