module
public import SKUpper.Definitions.Local.III.ProjectionReceivers

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open QuantitativePaper
namespace SKUpper

def ReceiveProjectionEstimatesActualUnaryReceiverStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ →
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (F : ReceivingSubfields Ω), F.early ≤ F.entering →
    ∀ (z : Level) (g : Ω → Couplings D.N) (x : Ω → Fin D.N → ℝ)
      (draw : Ω → Configuration D.N × Configuration D.N),
      Measurable[F.entering] g → Measurable[F.entering] x →
      @CompatibleContinuation Ω (Configuration D.N × Configuration D.N) m _ P F.entering F.kept draw (fun ω => receivingPairKernel D z (g ω) (x ω)) →
      let Q := P.toMeasure
      let r := fun ω => overlap D.N (draw ω).1 (draw ω).2 - enteringSelf D z (g ω) (x ω)
      Integrable r Q ∧ Q[r | F.kept] =ᵐ[Q] 0 ∧
      ∀ (W : Ω → ℝ) (B : ℝ), Measurable[F.kept] W → (∀ ω, |W ω| ≤ B) →
        Q[(fun ω => W ω * r ω) | F.early] =ᵐ[Q] 0

def ReceiveProjectionEstimatesRetainedThermalReceiverStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ →
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (F : ReceivingSubfields Ω),
      ∀ (z d : Level), z ≤ d →
      ∀ (g : Ω → Couplings D.N) (x₀ x : Ω → Fin D.N → ℝ)
        (b y : Ω → Configuration D.N),
        Measurable[F.entering] g → Measurable[F.entering] x₀ → Measurable[F.entering] x →
        Measurable[F.kept] b →
        @CompatibleContinuation Ω (Configuration D.N) m _ P F.entering F.kept y (fun ω => receivingSpinKernel D d (g ω) (x ω)) →
        let Q := P.toMeasure
        let Z := fun ω => overlap D.N (b ω) (y ω) - enteringSelf D z (g ω) (x₀ ω)
        let Zproj := fun ω => receivingOneChildMean D d (g ω) (x ω) (b ω) -
          enteringSelf D z (g ω) (x₀ ω)
        Integrable Z Q ∧ (∀ᵐ ω ∂Q, |Z ω| ≤ 2) ∧ Q[Z | F.kept] =ᵐ[Q] Zproj

end SKUpper
