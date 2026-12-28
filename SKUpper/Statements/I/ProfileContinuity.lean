module
public import SKUpper.Definitions.Physical
public import QuantitativePaper.VectorMeasureGradientStability
public import FRSB.GlobalMeasureStability

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SKUpper

def VectorFieldProfileContinuityStatement : Prop :=
  ∀ (D : Trial) (μ : ℕ → Profile D.s),
    Tendsto (fun j => Paper.parisiCDFDistance (μ j).val D.profile.val) atTop (𝓝 0) →
    TendstoUniformly
      (fun j (z : Level × QuantitativePaper.VectorParameter D.N) =>
        QuantitativePaper.vectorMeasureTailPotential (μ j).val D.β (oldTime D) z.1 z.2.1 z.2.2)
      (fun z => QuantitativePaper.vectorMeasureTailPotential D.profile.val D.β (oldTime D)
        z.1 z.2.1 z.2.2) atTop ∧
    TendstoUniformly
      (fun j (z : Level × QuantitativePaper.VectorParameter D.N) =>
        QuantitativePaper.vectorMeasureGradient (μ j).val D.β (oldTime D) z.1 z.2.1 z.2.2)
      (fun z => QuantitativePaper.vectorMeasureGradient D.profile.val D.β (oldTime D)
        z.1 z.2.1 z.2.2) atTop ∧
    Tendsto (fun j => fieldFunctional D.N D.β D.ρ D.s (μ j).val) atTop
      (𝓝 (fieldFunctional D.N D.β D.ρ D.s D.profile.val))

def VectorMeanProfileContinuityStatement : Prop :=
  ∀ (D : Trial) (μ : ℕ → Profile D.s), 0 < D.ρ →
    Tendsto (fun j => Paper.parisiCDFDistance (μ j).val D.profile.val) atTop (𝓝 0) →
    TendstoUniformly (fun j => expectedSelfOverlap (atProfile D (μ j)))
      (expectedSelfOverlap D) atTop

def ProfileContinuityConditionalMeanStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (q : Level) (i : Fin D.N),
    (fun z : Sample D => spinMean D q z.1 i) =ᵐ[physicalLaw D]
      physicalProjection D q (fun z : Sample D => Paper.spinSign (z.2 i))

def ScalarProfileContinuityStatement : Prop :=
  ∀ (β : ℝ), 0 < β → ∀ (μ : Paper.ParisiMeasure) (μs : ℕ → Paper.ParisiMeasure),
    Tendsto (fun j => Paper.parisiCDFDistance (μs j) μ) atTop (𝓝 0) →
    TendstoUniformlyOn
      (fun j (z : ℝ × ℝ) => Paper.parisiPotential β (μs j) z + Real.log 2)
      (fun z => Paper.parisiPotential β μ z + Real.log 2) atTop (Icc 0 1 ×ˢ univ) ∧
    Tendsto (fun j => Paper.parisiGradientBCF β (μs j)) atTop (𝓝 (Paper.parisiGradientBCF β μ)) ∧
    Tendsto (fun j => Paper.parisiPDEFunctional β 0 (μs j)) atTop
      (𝓝 (Paper.parisiPDEFunctional β 0 μ)) ∧
    TendstoUniformly (fun j (q : Level) => FRSB.Gamma β (μs j) (q : ℝ))
      (fun q : Level => FRSB.Gamma β μ (q : ℝ)) atTop

def ProfileContinuityStatement : Prop :=
  VectorFieldProfileContinuityStatement ∧ VectorMeanProfileContinuityStatement ∧
    ProfileContinuityConditionalMeanStatement ∧ ScalarProfileContinuityStatement

end SKUpper
