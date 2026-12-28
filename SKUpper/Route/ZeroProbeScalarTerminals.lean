module
public import SKUpper.Assemblies.III.ActiveRowConnectedCornerV3
public import SKUpper.Assemblies.III.RouteTaylorZeroScalarLaw

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Classical

namespace SKUpper.Route
open Marked

def namedTerminalBits {m k : ℕ} (G : OriginalTree k) (i : Fin m)
    (z : RawSample m G.tree) : Fin k → Bool :=
  fun a => spinAt (E := VectorBrownianSample m) (G.labels a) z.2 i

theorem measurable_namedTerminalBits {m k : ℕ} (G : OriginalTree k) (i : Fin m) :
    Measurable (namedTerminalBits G i) := by
  exact Measurable.of_eval fun a => (measurable_pi_apply i).comp
    ((measurable_observationLeafSpin G.tree (G.labels a)).comp measurable_snd)

theorem zeroProbe_namedTest {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (c : Fin 2)
    (F : (Fin k → Bool) → ℝ) :
    originalTestValue D (sourceFace 0 0) G (fun σ => F (fun i => σ i (probeSite D c))) =
      ∫ z, F (namedTerminalBits G (0 : Fin 1) z)
        ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree := by
  have hF : Measurable F := measurable_of_finite F
  let μ := rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree
  let ν := rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree
  change (∫ z, F (namedTerminalBits G (probeSite D c) z) ∂μ) =
    (∫ z, F (namedTerminalBits G (0 : Fin 1) z) ∂ν)
  rw [← integral_map (measurable_namedTerminalBits G _).aemeasurable hF.aestronglyMeasurable,
    ← integral_map (measurable_namedTerminalBits G _).aemeasurable hF.aestronglyMeasurable]
  exact congrArg (fun P => ∫ x, F x ∂P) (zeroProbeTerminal_law dom G c)

theorem activeZeroScalarReadout : ActiveZeroScalarReadoutV3Statement := by
  intro D K tag dom k G pairs c _ _
  exact zeroProbe_namedTest dom G c (fun σ =>
    (pairs.map (fun ab => Paper.spinSign (σ ab.1) * Paper.spinSign (σ ab.2))).prod)

end SKUpper.Route
