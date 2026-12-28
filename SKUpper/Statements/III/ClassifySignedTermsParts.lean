module
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Definitions.Selection

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SKUpper

def signedMass (D : Trial) : ℝ := clockMass D.N D.β D.ρ

def signedBand (D : Trial) (i : ℕ) : ℝ := bandValue D.s i

def signedMesh (D : Trial) : ℝ := endpointWidth D.N

def signedBottom (D : Trial) : ℝ := bottomWidth D.N D.ρ

def IsPrescribed (D : Trial) (q : Level) : Prop :=
  q ∈ freeSupport D ∩ physicalInterior

def NonreservedBandDomain (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (E : ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  let v := signedBand D i
  let π := orderedTest (extractIndexed D E Kext)
  SectionFive D K tag ∧
  (match tag with | .ordinary => False | .hard | .middle => True) ∧
  0 < D.ρ ∧ 0 < Kext ∧ 0 < v ∧ 0 ≤ Δ ∧
  ExtractionDomain D E i ∧
  Δ^2 ≤ Cw * logSize D.N ^ Cw * D.s ∧
  π.map Prod.snd ≤ E.measure ∧ π.map Prod.fst ≤ (2:ℝ≥0∞) • E.measure ∧
  (∀ᵐ z ∂π, IsPrescribed D z.1 ∧ IsPrescribed D z.2 ∧
    z.2 < z.1 ∧ (z.1 : ℝ) - (z.2 : ℝ) ≤ signedMesh D ∧
    (freeMeasure D).real (Icc z.2 z.1) ≤ signedMesh D ∧
    0 < multiplierGap D z.2 ∧ |responseWeight D z| ≤ 2 ∧
    ∀ w ∈ ({z.1,z.2} : Set Level),
      expectedSelfOverlap D w ≤ Cg * v ∧ (varianceMap D w : ℝ) ≤ Cg * v ∧
      |rightCurvature D (varianceMap D w)| ≤ Cg * signedBottom D ∧
      |rightCurvature D (varianceMap D w)| ≤ Cg * v) ∧
  (∀ w : Level, π.real {z | z.2 ≤ w ∧ w ≤ z.1} ≤ signedMesh D) ∧
  (π = 0 ↔ E.measure = 0)

def ClassifySignedTermsSignedClassPartitionStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (p q : Level),
    SectionFive D K tag → IsPrescribed D p → IsPrescribed D q → q ≤ p →
    Nonempty (protectedAppendsChoice D p q) ∧ Nonempty (protectedAppendsChoice D q q) ∧
    componentClassValue D q q 3 = 0 ∧
    (∑ c : Fin 13, signedClassIntegrand D c (p,q)) =
      orderedQuadratic D q q - orderedQuadratic D p q

def ClassifySignedTermsOriginalAndThermalTermsStatement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      |signedClassIntegral D 0 π| ≤ L * (min (signedBottom D) v * (1+Δ/v)/M) ∧
      signedClassIntegral D 1 π = 0 ∧ signedClassIntegral D 2 π = 0 ∧
      max |signedClassIntegral D 4 π| |tiedClassFive D π| ≤ L * (T/(M*v)) ∧
      |signedClassIntegral D 5 π| ≤ L * (T/(M*v))

def ClassifySignedTermsDistinctCreationTermsStatement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      |signedClassIntegral D 7 π| ≤ L * (T/(M*v)) ∧
      (∀ c : Fin 13, 8 ≤ c.val → c.val ≤ 10 → |signedClassIntegral D c π| ≤ L * (T/M))

def CrossingReusePrice (second : Bool) : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      |weightedResponseIntegral D π (fun z => crossingReuseDifference D z.1 z.2 second)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/v)/signedMass D)

def ClassifySignedTermsFirstCrossingStatement : Prop := CrossingReusePrice false

def ClassifySignedTermsSecondCrossingStatement : Prop := CrossingReusePrice true

def addressFiber {k l : ℕ} (D : Trial) {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (target : AddressChoice J.vertices) :
    List (AddressChoice H.vertices) :=
  let vertices := Finset.univ.toList
  let candidates := match target with
    | .inl j => (vertices.filter (fun i => decide (C.vertex i = j))).map Sum.inl
    | .inr (j,w) => (vertices.filter (fun i => decide (C.vertex i = j))).map (fun i => .inr (i,w))
  candidates.filter (fun b => decide (legalChoice D H.skeleton b ∧
    OffStripChoice (p := p) (q := q) (H := H) D b))

def appendFiber {k l : ℕ} (D : Trial) {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (target : WithinMove J.vertices l) :
    List (WithinMove H.vertices k) :=
  let fiber := addressFiber D C
  match target with
  | .oldPair i j h => [.oldPair (C.spin.symm i) (C.spin.symm j) (fun e => h (C.spin.symm.injective e))]
  | .oldFresh i b => (fiber b).map (.oldFresh (C.spin.symm i))
  | .separate b c => (fiber b).flatMap (fun i => (fiber c).map (.separate i))
  | .same b => (fiber b).map .same
  | .branch b w => ((fiber b).map (fun i => .branch i w)).filter (fun u =>
    decide (OffStripMove (p := p) (q := q) D H u))

def AppendFiberExact {k l : ℕ} (D : Trial) {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) : Prop :=
  ∀ target, (appendFiber D C target).Nodup ∧
    ∀ u, u ∈ appendFiber D C target ↔ OffStripMove (p := p) (q := q) D H u ∧ C.move u = target

def appendTagIncrement {v k : ℕ} (u : WithinMove v k) (i : Fin (v+1)) : ℕ :=
  let atTag := fun b : AddressChoice v => if b = .inl i then 1 else 0
  match u with
  | .oldPair _ _ _ => 0
  | .oldFresh _ b => atTag b
  | .separate b c => atTag b + atTag c
  | .same b => 2*atTag b
  | .branch b _ => atTag b

def tagWeightDelta {k l : ℕ} (D : Trial) {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) : ℝ :=
  ((outgoingCount H.skeleton C.late : ℝ)-1) * (cdf D p-cdf D q)

def ClassifySignedTermsFirstAppendPreimagesStatement : Prop :=
  ∀ (D : Trial) (p q : Level) (A : protectedAppendsChoice D p q)
    (B : protectedAppendsChoice D q q)
    (C : ExteriorCollapse p q A.val.base B.val.base),
    AppendFiberExact D C ∧
    ∀ u : A.val.FirstChoice, OffStripMove (p := p) (q := q) D A.val.base u →
    let U := u.apply A.val.first
    let V := (C.move u).apply B.val.first
    ∃ C' : ExteriorCollapse p q U.after V.after,
      C'.early = U.keep.vertex C.early ∧ C'.late = U.keep.vertex C.late ∧
      (∀ i, C'.vertex (U.keep.vertex i) = V.keep.vertex (C.vertex i)) ∧
      (∀ i, C'.spin (U.keep.spin i) = V.keep.spin (C.spin i)) ∧
      C'.spin U.first = V.first ∧ C'.spin U.second = V.second ∧
      outgoingCount U.after.skeleton (U.keep.vertex C.early) =
        outgoingCount A.val.base.skeleton C.early + appendTagIncrement u C.early ∧
      outgoingCount U.after.skeleton (U.keep.vertex C.late) =
        outgoingCount A.val.base.skeleton C.late + appendTagIncrement u C.late

def ClassifySignedTermsSecondAppendPreimagesStatement : Prop :=
  ∀ (D : Trial) (p q : Level) (A : protectedAppendsChoice D p q)
    (B : protectedAppendsChoice D q q)
    (C : ExteriorCollapse p q A.val.base B.val.base) (u : A.val.FirstChoice),
    let U := u.apply A.val.first
    let V := (C.move u).apply B.val.first
    ∀ (C' : ExteriorCollapse p q U.after V.after),
      AppendFiberExact D C' ∧
      ∀ (w : A.val.SecondChoice u), OffStripMove (p := p) (q := q) D U.after w →
      let W := w.apply (A.val.second u)
      let Z := (C'.move w).apply (B.val.second (C.move u))
      ∃ C'' : ExteriorCollapse p q W.after Z.after,
        C''.early = W.keep.vertex C'.early ∧ C''.late = W.keep.vertex C'.late ∧
        (∀ i, C''.vertex (W.keep.vertex i) = Z.keep.vertex (C'.vertex i)) ∧
        (∀ i, C''.spin (W.keep.spin i) = Z.keep.spin (C'.spin i)) ∧
        C''.spin W.first = Z.first ∧ C''.spin W.second = Z.second

def ClassifySignedTermsFusionWeightDiscrepancyStatement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      |weightedResponseIntegral D π (fun z => fusionReuseDifference D z.1 z.2)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/v)/signedMass D)

def ClassifySignedTermsMatchedPhysicalReuseStatement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      |signedClassIntegral D 12 π| ≤
        C * logSize D.N ^ C * (signedMesh D ^ 2/(signedMass D*D.s))

end SKUpper
