module
public import SKUpper.Statements.III.SinglePrimitiveForCuts
public import SKUpper.Assemblies.III.SingleForkRestoredBindingV4
import all SKUpper.Assemblies.III.SingleForkPrimitiveV2
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper

open private primitive_at_varianceMap from SKUpper.Assemblies.III.SingleForkPrimitiveV2

def SingleForkSelectedCorrectorPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∃ B : SingleForkRestoredBindingV4 D, ∃ P : Level → ℝ, Measurable P ∧
        (∀ q ∈ physicalInterior, P (varianceMap D q) = -B.source.bothFresh q) ∧
        ∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
          ENNReal.ofReal (C * logSize D.N ^ k * paddedDefect D)

theorem singlePrimitiveForCuts_of_selected_prices
    (clock : VarianceMapTransportStatement)
    (selected : SingleForkSelectedCorrectorPriceStatement)
    (near : SingleForkStationarityNearCurvaturePriceStatement)
    (far : SingleForkStationarityFarShellParityStatement) : SinglePrimitiveForCuts := by
  intro β hβ
  obtain ⟨Cp, kp, hCp, hkp, Np, sel⟩ := selected β hβ
  obtain ⟨Cn, kn, hCn, hkn, Nn, nearOn⟩ := near β hβ
  obtain ⟨threshold, hThreshold, farOn⟩ := far β hβ
  refine ⟨threshold, hThreshold, ?_⟩
  intro CΔ hCΔ
  obtain ⟨Cf, kf, hCf, hkf, Nf, farAt⟩ := farOn CΔ hCΔ
  refine ⟨Cp, kp, Cn, kn, Cf, kf, hCp, hkp, hCn, hkn, hCf, hkf, max Np (max Nn Nf), ?_⟩
  intro D K tag hβD hN hFar hTag hTrial
  have hNp := (le_max_left Np (max Nn Nf)).trans hN
  have hNn := (le_max_left Nn Nf).trans ((le_max_right Np (max Nn Nf)).trans hN)
  have hNf := (le_max_right Nn Nf).trans ((le_max_right Np (max Nn Nf)).trans hN)
  obtain ⟨B, P, hP, read, price⟩ := sel D K tag hβD hNp hTag hTrial
  have hGeom : VarianceClockGeometry D := by
    have h := clock D K tag hTrial
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact h.1
    | middle => exact h.1
  obtain ⟨_, _, _, _, monotone, zero, one, _⟩ := hGeom
  have hOld := primitive_at_varianceMap D monotone zero one
  refine ⟨P, hP, price, ?_, farAt D K tag hβD hNf hFar hTag hTrial⟩
  intro j b J hb hJ hSub hCurv
  obtain ⟨hInt, hNearPrice⟩ := nearOn D K tag hβD hNn hTag hTrial j b J hb hJ hSub hCurv
  let e := fun q => scalarDisplacement D (varianceMap D q) - P (varianceMap D q)
  have he : singleForkNearDisplacement D =ᵐ[(freeMeasure D).restrict J] e := by
    filter_upwards [ae_restrict_mem hJ] with q hq
    have hi := (hSub hq).2
    unfold singleForkNearDisplacement e
    rw [read q hi, hOld q hi, B.fresh hi]
  exact ⟨hInt.congr he, (integral_congr_ae (he.symm.mono fun _ h => congrArg abs h)).le.trans hNearPrice⟩

end SKUpper
