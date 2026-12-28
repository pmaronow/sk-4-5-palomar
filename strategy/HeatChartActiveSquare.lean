module
public import HeatChartSidePair
public import ShortThermalWeightedSquare

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal

variable {X S : Type} [Inhabited S]

def readFour (a : Fin 4 → X) (z : ForestOutcome S (forestShapeOf (four a)).1) : S×S×S×S :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1)

def selectFour (z : S×S×S×S) : Fin 4 → S :=
  ![z.1,z.2.1,z.2.2.1,z.2.2.2]

theorem readForkChild_four (a : Fin 4 → X) (ha : Function.Injective a)
    (z : ForestOutcome S (forestShapeOf (four a)).1) (i : Fin 4) :
    readForkChild (four a) z (a i) = selectFour (readFour a z) i := by
  apply readName_of_occurs
  · fin_cases i <;> simp [four,indexedForest,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,CompactTree.twig,ha.eq_iff]
  · fin_cases i
    · exact Or.inl ⟨mem_cons_self ..,rfl⟩
    · exact Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩)))

variable (D : Trial)

def activeSquare (a : Fin 4 → X) (z : ForkOutcome D.N (four a)) : ℝ :=
  let s := selectFour (readFour a z)
  (overlap D.N (s 0) (s 2) - overlap D.N (s 3) (s 2))^2

private theorem four_integral_nested {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] [Finite T]
    (μ : Measure T) [IsProbabilityMeasure μ] (F : (T×T)×(T×T) → ℝ) :
    (∫ z : T × T × T × T × Unit, F ((z.1,z.2.1),(z.2.2.1,z.2.2.2.1))
      ∂μ.prod (μ.prod (μ.prod (μ.prod (Measure.dirac ()))))) =
      ∫ z, F z ∂(μ.prod μ).prod (μ.prod μ) := by
  let J := fun a b c d : T => F ((a,b),(c,d))
  have hL :
      (∫ z : T × T × T × T × Unit, F ((z.1,z.2.1),(z.2.2.1,z.2.2.2.1))
        ∂μ.prod (μ.prod (μ.prod (μ.prod (Measure.dirac ()))))) =
      ∫ a, ∫ b, ∫ c, ∫ d, J a b c d ∂μ ∂μ ∂μ ∂μ := by
    rw [integral_prod _ Integrable.of_finite]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [integral_prod _ Integrable.of_finite]
    apply integral_congr_ae
    filter_upwards [] with b
    rw [integral_prod _ Integrable.of_finite]
    apply integral_congr_ae
    filter_upwards [] with c
    rw [integral_prod _ Integrable.of_finite]
    simp only [J,integral_dirac]
  rw [hL,integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards [] with a
  apply integral_congr_ae
  filter_upwards [] with b
  rw [integral_prod _ Integrable.of_finite]

abbrev groupFour {V : Type} (s : Fin 4 → V) : (V×V)×(V×V) := ((s 0,s 1),(s 2,s 3))

def activeFour (a : Fin 4 → X) (R : FourSpins D → ℝ) (z : ForkOutcome D.N (four a)) : ℝ :=
  R (groupFour (selectFour (readFour a z)))

def conditionalFour (p : Level) (R : FourSpins D → ℝ) (ω : Sample D) :=
  ∫ t, R t ∂((terminalKernel D p ×ₖ terminalKernel D p) ×ₖ
    (terminalKernel D p ×ₖ terminalKernel D p)) ω

theorem conditionalFour_measurable (p : Level) (R : FourSpins D → ℝ) :
    Measurable (conditionalFour D p R) := by
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  exact (measurable_of_finite R).stronglyMeasurable.integral_kernel.measurable

theorem activeFour_native (hρ : 0<D.ρ) (p : Level) (a : Fin 4 → X) (R : FourSpins D → ℝ)
    (z : AnisotropicObservationState D.N) :
    (∫ t, activeFour D a R t ∂forestKernel (trialCompleted D hρ) D.profile.val p
      (forestShapeOf (four a)).1 (forestShapeOf (four a)).2 z) =
      ∫ t, R t ∂((nativeTerminal D hρ p ×ₖ nativeTerminal D hρ p) ×ₖ
        (nativeTerminal D hρ p ×ₖ nativeTerminal D hρ p)) z := by
  let K := nativeTerminal D hρ p
  let U : Kernel (AnisotropicObservationState D.N) Unit := Kernel.const _ (Measure.dirac ())
  change (∫ t : Configuration D.N × Configuration D.N × Configuration D.N × Configuration D.N × Unit,
    R ((t.1,t.2.1),(t.2.2.1,t.2.2.2.1)) ∂(K ×ₖ (K ×ₖ (K ×ₖ (K ×ₖ U)))) z) = _
  simp only [Kernel.prod_apply]
  exact four_integral_nested (K z) R

theorem activeFour_path_ae (hρ : 0<D.ρ) (p : Level) (a : Fin 4 → X) (R : FourSpins D → ℝ) :
    ∀ᵐ z ∂trialNativeLaw D hρ,
      (∫ t, activeFour D a R t ∂forestKernel (trialCompleted D hρ) D.profile.val p
        (forestShapeOf (four a)).1 (forestShapeOf (four a)).2 (trialState D hρ p z)) =
      conditionalFour D p R (standardSKMarkedCompression z) := by
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  filter_upwards [nativeTerminal_ae_eq_trialKernel D hρ p] with z hz
  rw [activeFour_native D hρ p a]
  simp only [conditionalFour,Kernel.prod_apply,hz]

theorem activeSquare_native (hρ : 0<D.ρ) (p : Level) (a : Fin 4 → X) (z : AnisotropicObservationState D.N) :
    (∫ t, activeSquare D a t ∂forestKernel (trialCompleted D hρ) D.profile.val p
      (forestShapeOf (four a)).1 (forestShapeOf (four a)).2 z) =
      ∫ t, (fourForkTest D t)^2 ∂((nativeTerminal D hρ p ×ₖ nativeTerminal D hρ p) ×ₖ
        (nativeTerminal D hρ p ×ₖ nativeTerminal D hρ p)) z := by
  exact activeFour_native D hρ p a (fun t => (fourForkTest D t)^2) z

theorem activeSquare_path_ae (hρ : 0<D.ρ) (p : Level) (a : Fin 4 → X) :
    ∀ᵐ z ∂trialNativeLaw D hρ,
      (∫ t, activeSquare D a t ∂forestKernel (trialCompleted D hρ) D.profile.val p
        (forestShapeOf (four a)).1 (forestShapeOf (four a)).2 (trialState D hρ p z)) =
      2*(armTraceRead D p none none (standardSKMarkedCompression z) +
        armLongitudinalRead D p none (standardSKMarkedCompression z)) := by
  have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D hρ) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D hρ⟩
  filter_upwards [activeFour_path_ae D hρ p a (fun t => (fourForkTest D t)^2),
    hMP.quasiMeasurePreserving.ae (fourForkSquare_conditional D hρ p)] with z h hC
  exact h.trans hC

end
end SKSharp.Heat.Spine
