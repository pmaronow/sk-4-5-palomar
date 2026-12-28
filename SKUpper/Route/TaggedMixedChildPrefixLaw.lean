module
public import SKUpper.Route.TaggedMixedChildJointPrefix
import all SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route
open Marked
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private taggedMixedChildMeetValue_bound scalarTerminalMean_bound from SKUpper.Route.TaggedMixedChildNative

def taggedCutFieldKernel {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Kernel (Couplings 1) (Fin 1 → ℝ) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  exact ⟨fun g => edgeEndpoint R g 0 (varianceMap D s) 0,
    (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
      (measurable_id.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_const)))⟩

instance taggedCutFieldKernel_markov {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    IsMarkovKernel (taggedCutFieldKernel (D := D) hρ s) :=
  ⟨fun g => ((normalizedRowLawsV3.2.2 1 (responseScalarRow D)
    (responseScalarRow_admissible D hρ)).2 g 0 (varianceMap D s) 0 (varianceMap D s).property.1).1⟩

def taggedCutPrefixLaw {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Measure (Couplings 1 × (Fin 1 → ℝ)) :=
  rowRoot (responseScalarRow D) ⊗ₘ taggedCutFieldKernel hρ s

instance taggedCutPrefixLaw_probability {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    IsProbabilityMeasure (taggedCutPrefixLaw (D := D) hρ s) := by
  let _ : IsProbabilityMeasure (rowRoot (responseScalarRow D)) :=
    (normalizedRowLawsV3.1 1 (responseScalarRow D) (responseScalarRow_admissible D hρ)).1
  unfold taggedCutPrefixLaw
  infer_instance

theorem taggedCutPrefixLaw_integral {D : Trial} (hρ : 0 < D.ρ) (s : Level)
    (F : Couplings 1 × (Fin 1 → ℝ) → ℝ) (hF : Integrable F (taggedCutPrefixLaw hρ s)) :
    (∫ z, F z ∂taggedCutPrefixLaw hρ s) =
      ∫ g, ∫ x, F (g,x) ∂edgeEndpoint (responseScalarRow D) g 0 (varianceMap D s) 0
        ∂rowRoot (responseScalarRow D) := by
  let _ : IsProbabilityMeasure (rowRoot (responseScalarRow D)) :=
    (normalizedRowLawsV3.1 1 (responseScalarRow D) (responseScalarRow_admissible D hρ)).1
  exact Measure.integral_compProd hF

theorem taggedMixedChildMeetValue_abs_le {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) (x : Fin 1 → ℝ) (t : Level) :
    |taggedMixedChildMeetValue D g s x t| ≤ 1 :=
  taggedMixedChildMeetValue_bound D hρ g s x t

def taggedCutTerminalSquare (D : Trial) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) : ℝ :=
  taggedScalarTerminalMean (responseScalarRow D) z.1 (varianceMap D s) z.2 ^ 2

theorem taggedCutTerminalSquare_measurable {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Measurable (taggedCutTerminalSquare D s) := by
  have h : Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) => (z.1,varianceMap D s,z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  unfold taggedCutTerminalSquare
  exact ((taggedScalarTerminalMean_measurable_all (responseScalarRow D)
    (responseScalarRow_admissible D hρ)).comp h).pow_const 2

theorem taggedCutTerminalSquare_abs_le {D : Trial} (hρ : 0 < D.ρ)
    (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) :
    |taggedCutTerminalSquare D s z| ≤ 1 := by
  rw [taggedCutTerminalSquare,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (scalarTerminalMean_bound (responseScalarRow D)
    (responseScalarRow_admissible D hρ) z.1 (varianceMap D s) z.2)

end SKUpper.Route
