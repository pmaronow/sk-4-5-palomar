module
public import SKUpper.Assemblies.III.RouteTaylorZeroScalarLaw
public import SKUpper.Route.ScheduledExteriorReadouts

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open FiniteTerminalGenealogy
open scoped BigOperators

namespace SKUpper.Route

def probePairTest {k : ℕ} (pair : Fin 3 → Fin k × Fin k)
    (B : Finset (Fin 3)) (spin : Fin k → Bool) : ℝ :=
  ∏ b ∈ B, Paper.spinSign (spin (pair b).1) * Paper.spinSign (spin (pair b).2)

def zeroProbePairBlock (D : Trial) {k : ℕ} (G : OriginalTree k)
    (color : Fin 2) (pair : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) : ℝ :=
  originalTestValue D (sourceFace 0 0) G (fun σ =>
    probePairTest pair B (fun i => σ i (probeSite D color)))

def responseProbePairBlock (D : Trial) {k : ℕ} (G : OriginalTree k)
    (pair : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) : ℝ :=
  ∫ z, probePairTest pair B (fun i =>
    spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (G.labels i) z.2 0)
      ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

theorem zeroProbePairBlock_eq_response {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2)
    (pair : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    zeroProbePairBlock D G color pair B = responseProbePairBlock D G pair B := by
  let R := twoProbeRow D (sourceFace 0 0)
  let A := responseScalarRow D
  let source := rawLaw R G.level G.tree
  let response := rawLaw A (varianceMap D ∘ G.level) G.tree
  let readSource := fun (z : Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree) (j : Fin k) =>
    spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels j) z.2 (probeSite D color)
  let readResponse := fun (z : Couplings 1 ×
      Records (VectorBrownianSample 1) (Configuration 1) G.tree) (j : Fin k) =>
    spinAt (E := VectorBrownianSample 1) (G.labels j) z.2 0
  have hSource : Measurable readSource := Measurable.of_eval fun j =>
    (measurable_pi_apply (probeSite D color)).comp
      ((measurable_observationLeafSpin G.tree (G.labels j)).comp measurable_snd)
  have hResponse : Measurable readResponse := Measurable.of_eval fun j =>
    (measurable_pi_apply (0 : Fin 1)).comp
      ((measurable_observationLeafSpin G.tree (G.labels j)).comp measurable_snd)
  have htest : Measurable (probePairTest pair B) := measurable_of_finite _
  change (∫ z, probePairTest pair B (readSource z) ∂source) =
    ∫ z, probePairTest pair B (readResponse z) ∂response
  rw [← integral_map hSource.aemeasurable htest.aestronglyMeasurable,
    ← integral_map hResponse.aemeasurable htest.aestronglyMeasurable,
    show source.map readSource = response.map readResponse from
      zeroProbeTerminal_law domain G color]

theorem scheduledRepeatedFirstPair_contact {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {I : Type} [MeasurableSpace I] {k : ℕ} {F : ScheduledAppends D I k}
    (C : ScheduledRowCell F) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ))
    (color : Fin 2) :
    let G := (C.secondAppend z.1.1 z.1.2 z.2).after.original
    let pair := fun b : Fin 3 => if b = 1 then C.secondInFinal z.1.1 z.1.2 z.2
      else C.firstInFinal z.1.1 z.1.2 z.2
    C.occupied.indicator (fun _ => C.coefficient z *
      zeroProbePairBlock D G color pair Finset.univ) z =
    C.occupied.indicator (fun _ => C.coefficient z *
      responseProbePairBlock D G pair Finset.univ) z := by
  dsimp only
  rw [zeroProbePairBlock_eq_response domain]

def zeroProbeCumulant (D : Trial) {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (color : Fin 2) (left right : Fin k) : ℝ :=
  let m := zeroProbePairBlock D X.history.original color (X.pair left right)
  m {0, 1, 2} - m {0} * m {1, 2} - m {1} * m {0, 2} - m {2} * m {0, 1} +
    2 * m {0} * m {1} * m {2}

theorem zeroProbeCumulant_eq_scalar {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (color : Fin 2) (left right : Fin k) :
    zeroProbeCumulant D X color left right = scalarSourceCumulant D X left right := by
  have block (B : Finset (Fin 3)) :
      zeroProbePairBlock D X.history.original color (X.pair left right) B =
        scalarPairMoment D X left right B :=
    zeroProbePairBlock_eq_response domain _ _ _ _
  simp only [zeroProbeCumulant, block, scalarSourceCumulant]

def oneOriginalZeroSourceRest (D : Trial) {H : HistoryTree 2} (X : ConnectedSummand H) : ℝ :=
  originalTestValue D (sourceFace 0 0) X.history.original (appendRestMoment X false)

def oneOriginalZeroProbeQuadratic {D : Trial} (A : ConnectedAppends D 2) (color : Fin 2) : ℝ :=
  sourcePrefactor D false * A.integral (fun u v =>
    let X := A.summand u v
    zeroProbeCumulant D X color 0 1 * oneOriginalZeroSourceRest D X)

theorem oneOriginalZeroProbeQuadratic_eq_connected {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : ConnectedAppends D 2) (color : Fin 2) :
    oneOriginalZeroProbeQuadratic A color =
    connectedQuadraticWith D false A 0 1 (fun X =>
      originalTestValue D (sourceFace 0 0) X.history.original (appendRestMoment X false)) := by
  simp only [oneOriginalZeroProbeQuadratic, connectedQuadraticWith, oneOriginalZeroSourceRest,
    zeroProbeCumulant_eq_scalar domain]

def oneOriginalResponseQuadraticReadout {D : Trial} {I : Type}
    (A : I → ConnectedAppends D 2) : ScheduledMoveRows.Readout (.ofConnected A) := fun x u v =>
  let X := (A x).summand u v
  scalarSourceCumulant D X 0 1 * oneOriginalZeroSourceRest D X

theorem integral_oneOriginalZeroProbeQuadratic {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {I : Type} [MeasurableSpace I] {A : I → ConnectedAppends D 2}
    {R : ScheduledMoveRows D (.ofConnected A)}
    (support : R.Supports (oneOriginalResponseQuadraticReadout A))
    (color : Fin 2) (π : Measure I) [IsFiniteMeasure π]
    {g : I → ℝ} (hg : Measurable g) (bound : ℝ) (hbound : ∀ x, |g x| ≤ bound) :
    (∫ x, g x * oneOriginalZeroProbeQuadratic (A x) color ∂π) =
      sourcePrefactor D false * ∑ i, ∫ z,
        g z.1.1 * R.density (oneOriginalResponseQuadraticReadout A) i z
        ∂((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod
          (rankPairLaw D (R.cell i).secondUsage)) := by
  have contact (x : I) : g x * oneOriginalZeroProbeQuadratic (A x) color =
      sourcePrefactor D false * (g x * (A x).integral (oneOriginalResponseQuadraticReadout A x)) := by
    simp only [oneOriginalZeroProbeQuadratic_eq_connected domain, connectedQuadraticWith,
      mul_left_comm (g x) (sourcePrefactor D false)]
    rfl
  simp_rw [contact, integral_const_mul, support.weighted_integral_connected π hg bound hbound]

end SKUpper.Route
