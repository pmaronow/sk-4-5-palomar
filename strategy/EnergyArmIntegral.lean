module
public import EnergyActiveArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

theorem integral_abs_le_sqrt_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f A B : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hA₀ : 0 ≤ᵐ[μ] A) (hB₀ : 0 ≤ᵐ[μ] B)
    (h : ∀ᵐ ω ∂μ, |f ω| ≤ Real.sqrt (A ω)*Real.sqrt (B ω)) :
    (∫ ω, |f ω| ∂μ) ≤ Real.sqrt (∫ ω, A ω ∂μ)*Real.sqrt (∫ ω, B ω ∂μ) := by
  let u := fun ω => Real.sqrt (A ω)
  let v := fun ω => Real.sqrt (B ω)
  have eu : (fun ω => (u ω)^2) =ᵐ[μ] A := hA₀.mono fun ω hw => Real.sq_sqrt hw
  have ev : (fun ω => (v ω)^2) =ᵐ[μ] B := hB₀.mono fun ω hw => Real.sq_sqrt hw
  have hu : MemLp u 2 μ := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr (hA.congr eu.symm)
  have hv : MemLp v 2 μ := (memLp_two_iff_integrable_sq hB.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr (hB.congr ev.symm)
  have hp := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (.of_forall fun ω => Real.sqrt_nonneg (A ω)) (.of_forall fun ω => Real.sqrt_nonneg (B ω))
    (by simpa only [ENNReal.ofReal_ofNat] using hu) (by simpa only [ENNReal.ofReal_ofNat] using hv)
  have hCS : (∫ ω,u ω*v ω ∂μ) ≤ Real.sqrt (∫ ω,A ω ∂μ)*Real.sqrt (∫ ω,B ω ∂μ) := by
    simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hp
    change (∫ ω,u ω*v ω ∂μ) ≤ Real.sqrt (∫ ω,(u ω)^2 ∂μ)*Real.sqrt (∫ ω,(v ω)^2 ∂μ) at hp
    rw [integral_congr_ae eu,integral_congr_ae ev] at hp
    exact hp
  exact (integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg (f ω)) (hu.integrable_mul hv) h).trans hCS

theorem covarianceForm_longitudinal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    let J := fun ω => Path.covarianceForm D p (Path.x D p ω) ω
    Integrable J (Path.law D) ∧ (0 ≤ᵐ[Path.law D] J) ∧ (∫ ω, J ω ∂Path.law D) = SKUpper.longitudinal D p := by
  dsimp only
  let X := fun ω => (Thermal.longitudinalResidual D p ω)^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have he := Path.condExp_projected_square (q:=p) hN hρ (x_past D hN hρ p) (Path.meanNorm D p)
  change (Path.law D)[X|Path.past D p] =ᵐ[Path.law D] _ at he
  have h0 : 0 ≤ᵐ[Path.law D] X := .of_forall fun _ => sq_nonneg _
  have hpos := condExp_nonneg (m:=Path.past D p) h0
  refine ⟨integrable_condExp.congr he,hpos.trans he.le,?_⟩
  rw [← integral_congr_ae he,integral_condExp (Path.pastLe hN hρ p)]
  exact Thermal.longitudinal_eq_native D p

def sideArmTrace (D : Trial) (t r p : Level) (H : MomentBranch D → ℝ)
    (W : Path.Point D → ℝ) (ω : Path.Point D) : ℝ :=
  ((V D t ω+V D p ω)/2)*W ω^2 * ∫ z, (H z)^2 ∂momentBranchKernel D t r (show Sample D from ω)

theorem sideArmTrace_nonneg (D : Trial) (t r p : Level) (H : MomentBranch D → ℝ)
    (W : Path.Point D → ℝ) (ω : Path.Point D) : 0 ≤ sideArmTrace D t r p H W ω :=
  mul_nonneg (mul_nonneg (div_nonneg (add_nonneg (V_nonneg D t ω) (V_nonneg D p ω)) (by norm_num))
    (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)

theorem integral_sideArm_contraction (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r p : Level} (htr : t ≤ r) {H : MomentBranch D → ℝ} (hH : Measurable H)
    {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L)
    (A : Path.Point D → RealMatrix D.N) (W : Path.Point D → ℝ)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω - A ω).PosSemidef)
    (hW : Integrable (sideArmTrace D t r p H W) (Path.law D)) :
    (∫ ω, |W ω * ⟪Path.x D p ω,matrixOp (A ω) (branchExterior D t r H ω)⟫_ℝ| ∂Path.law D) ≤
      Real.sqrt (SKUpper.longitudinal D p) * Real.sqrt (∫ ω, sideArmTrace D t r p H W ω ∂Path.law D) := by
  obtain ⟨hJ,hJ₀,hJe⟩ := covarianceForm_longitudinal D hN hρ p
  have h := integral_abs_le_sqrt_mul hJ hW hJ₀ (.of_forall (sideArmTrace_nonneg D t r p H W))
    (sideArm_contraction D hN hρ htr hH hL A W hA)
  rwa [hJe] at h

theorem integrated_sideArm_contraction {ι : Type*} [MeasurableSpace ι] (χ : Measure ι)
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t r p : ι → Level) (htr : ∀ z, t z ≤ r z)
    (H : ι → MomentBranch D → ℝ) (hH : ∀ z, Measurable (H z))
    (L : ι → ℝ) (hL : ∀ z x, ‖H z x‖ ≤ L z)
    (A : ι → Path.Point D → RealMatrix D.N) (W : ι → Path.Point D → ℝ)
    (hA : ∀ z, ∀ᵐ ω ∂Path.law D, (A z ω).PosSemidef ∧ (covarianceMatrix D (p z) ω - A z ω).PosSemidef)
    (hJ : Integrable (fun z => SKUpper.longitudinal D (p z)) χ)
    (hR : ∀ z, Integrable (sideArmTrace D (t z) (r z) (p z) (H z) (W z)) (Path.law D))
    (hR' : Integrable (fun z => ∫ ω, sideArmTrace D (t z) (r z) (p z) (H z) (W z) ω ∂Path.law D) χ) :
    (∫ z, ∫ ω, |W z ω * ⟪Path.x D (p z) ω,matrixOp (A z ω) (branchExterior D (t z) (r z) (H z) ω)⟫_ℝ|
      ∂Path.law D ∂χ) ≤ Real.sqrt (∫ z, SKUpper.longitudinal D (p z) ∂χ) *
        Real.sqrt (∫ z, ∫ ω, sideArmTrace D (t z) (r z) (p z) (H z) (W z) ω ∂Path.law D ∂χ) := by
  let J := fun z => SKUpper.longitudinal D (p z)
  let R := fun z => ∫ ω, sideArmTrace D (t z) (r z) (p z) (H z) (W z) ω ∂Path.law D
  let F := fun z => ∫ ω, |W z ω * ⟪Path.x D (p z) ω,matrixOp (A z ω) (branchExterior D (t z) (r z) (H z) ω)⟫_ℝ| ∂Path.law D
  have hJ₀ : 0 ≤ᵐ[χ] J := .of_forall fun z => integral_nonneg fun _ => sq_nonneg _
  have hR₀ : 0 ≤ᵐ[χ] R := .of_forall fun z => integral_nonneg (sideArmTrace_nonneg D (t z) (r z) (p z) (H z) (W z))
  have hf : ∀ᵐ z ∂χ, |F z| ≤ Real.sqrt (J z)*Real.sqrt (R z) := .of_forall fun z => by
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact integral_sideArm_contraction D hN hρ (htr z) (hH z) (hL z) (A z) (W z) (hA z) (hR z)
  have h := integral_abs_le_sqrt_mul hJ hR' hJ₀ hR₀ hf
  simp only [F,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h
  exact h

end
end SKSharp.Energy
