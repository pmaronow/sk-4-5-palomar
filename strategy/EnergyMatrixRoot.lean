module
public import EnergyCross
public import EnergyFiniteScore
public import QuantitativePaper.ResponseTraceSharp
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def hessianMatrix (D : Trial) (q : Level) (ω : Sample D) : RealMatrix D.N :=
  (D.N:ℝ)⁻¹ • spinHessian D q ω.1

theorem hessianMatrix_entries (D : Trial) (q : Level) (ω : Sample D) (i j : Fin D.N) :
    hessianMatrix D q ω i j = (normalizedHessian D q ω (EuclideanSpace.single j 1)) i := rfl

theorem hessianMatrix_toEuclideanCLM (D : Trial) (q : Level) (ω : Sample D) :
    (Matrix.toEuclideanCLM (n := Fin D.N) (𝕜 := ℝ)) (hessianMatrix D q ω) = normalizedHessian D q ω := by
  ext1 v
  apply PiLp.ext
  intro i
  simp only [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec, dotProduct, hessianMatrix_entries]
  exact sum_fieldHessian_components _ _ _

theorem hessianMatrix_nonneg (D : Trial) (q : Level) (ω : Sample D) : 0 ≤ hessianMatrix D q ω := by
  apply Matrix.PosSemidef.nonneg
  unfold hessianMatrix spinHessian
  exact (vectorMeasureHessianMatrix_posSemidef D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1).smul
    (by positivity)

theorem hessianMatrix_norm (D : Trial) (q : Level) (ω : Sample D) : ‖hessianMatrix D q ω‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,hessianMatrix_toEuclideanCLM]
  exact normalizedHessian_bound D q ω

theorem measurable_hessianMatrix (D : Trial) : Measurable (Function.uncurry (hessianMatrix D)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun p : Level × Sample D => hessianMatrix D p.1 p.2 i j)
  simp only [hessianMatrix_entries]
  have hH : Measurable (fun p : Level × Sample D => normalizedHessian D p.1 p.2) := measurable_normalizedHessian D
  exact (EuclideanSpace.proj i).continuous.measurable.comp (measurable_apply_clm hH measurable_const)

theorem hessianMatrix_prefix (D : Trial) (q : Level) (σ : Configuration D.N) :
    Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => hessianMatrix D q (ω,σ)) := by
  let _ : MeasurableSpace (VectorDisorderBrownianSample D.N) := vectorBrownianFiltration D.N (q:ℝ).toNNReal
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  change Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal]
    (fun ω => hessianMatrix D q (ω,σ) i j)
  simp only [hessianMatrix_entries]
  have hc : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal]
      (fun _ : VectorDisorderBrownianSample D.N => (D.N:ℝ)⁻¹) := measurable_const
  have hH : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => normalizedHessian D q (ω,σ)) :=
    hc.smul (rawHessian_prefix D q σ)
  exact (EuclideanSpace.proj i).continuous.measurable.comp (measurable_apply_clm hH measurable_const)

theorem hessianMatrix_trace (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    ∀ᵐ ω ∂Path.law D, (hessianMatrix D q ω).trace ≤ 1 := by
  have ht := oldTime_strict D hρ
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have he : ∀ᵐ ω ∂physicalLaw D, (spinHessian D q ω.1).trace ≤ (D.N:ℝ) :=
    ((measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).quasiMeasurePreserving.ae
      (vectorMeasureHessianMatrix_trace_mem_dimension (n:=D.N) D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht q)).mono
      (fun _ h => h.2)
  have h : ∀ᵐ ω ∂Path.law D, (spinHessian D q ω.1).trace ≤ (D.N:ℝ) := he
  filter_upwards [h] with ω hw
  rw [hessianMatrix,Matrix.trace_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel₀ hN.ne')

def hessianRoot (D : Trial) (q : Level) (ω : Sample D) : RealMatrix D.N :=
  cfc Real.sqrt (hessianMatrix D q ω)

theorem hessianRoot_square (D : Trial) (q : Level) (ω : Sample D) :
    hessianRoot D q ω * hessianRoot D q ω = hessianMatrix D q ω := by
  let K := hessianMatrix D q ω
  have hK : 0 ≤ K := hessianMatrix_nonneg D q ω
  unfold hessianRoot
  change cfc Real.sqrt K*cfc Real.sqrt K = K
  rw [← cfc_mul Real.sqrt Real.sqrt K Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
  exact (cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hK hx)).trans
    (cfc_id ℝ K (.of_nonneg hK))

theorem hessianRoot_hermitian (D : Trial) (q : Level) (ω : Sample D) : (hessianRoot D q ω).IsHermitian :=
  cfc_predicate Real.sqrt (hessianMatrix D q ω)

theorem hessianRoot_norm (D : Trial) (q : Level) (ω : Sample D) : ‖hessianRoot D q ω‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (hessianRoot D q ω)
  rw [(hessianRoot_hermitian D q ω).eq,hessianRoot_square] at h
  nlinarith only [h,hessianMatrix_norm D q ω,norm_nonneg (hessianRoot D q ω)]

private def RootDomain (n : ℕ) : Set (RealMatrix n) :=
  {K | IsSelfAdjoint K ∧ spectrum ℝ K ⊆ Icc (0:ℝ) 1}

private theorem hessianMatrix_mem (D : Trial) (q : Level) (ω : Sample D) :
    hessianMatrix D q ω ∈ RootDomain D.N := by
  let : Nonempty (Fin D.N) := ⟨⟨0,D.positiveSize⟩⟩
  have hn := hessianMatrix_nonneg D q ω
  refine ⟨.of_nonneg hn,fun x hx => ⟨spectrum_nonneg_of_nonneg hn hx,?_⟩⟩
  exact (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans (hessianMatrix_norm D q ω))

private theorem continuous_rootDomain (n : ℕ) :
    Continuous (fun K : RootDomain n => cfc Real.sqrt (K:RealMatrix n)) :=
  continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_cfc (RealMatrix n) isCompact_Icc Real.sqrt Real.continuous_sqrt.continuousOn)

theorem measurable_hessianRoot (D : Trial) : Measurable (Function.uncurry (hessianRoot D)) := by
  let F : Level × Sample D → RootDomain D.N := fun p => ⟨hessianMatrix D p.1 p.2,hessianMatrix_mem D p.1 p.2⟩
  have hF : Measurable F := (measurable_hessianMatrix D).subtype_mk
  exact (continuous_rootDomain D.N).measurable.comp hF

theorem hessianRoot_prefix (D : Trial) (q : Level) (σ : Configuration D.N) :
    Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => hessianRoot D q (ω,σ)) := by
  let F : VectorDisorderBrownianSample D.N → RootDomain D.N :=
    fun ω => ⟨hessianMatrix D q (ω,σ),hessianMatrix_mem D q (ω,σ)⟩
  have hF : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] F := (hessianMatrix_prefix D q σ).subtype_mk
  exact (continuous_rootDomain D.N).measurable.comp hF

theorem hessianRoot_cont (D : Trial) (ω : Sample D) : Continuous (fun q => hessianRoot D q ω) := by
  let F : Level → RootDomain D.N := fun q => ⟨hessianMatrix D q ω,hessianMatrix_mem D q ω⟩
  have hR : Continuous (fun q : Level => rawHessian D q ω) :=
    continuous_vectorMeasureHessianProcess_path D.profile.val D.β (oldTime D) (oldTimeBound D) ω.1
  have hN : Continuous (fun q : Level => normalizedHessian D q ω) :=
    (continuous_const (y := (D.N:ℝ)⁻¹)).smul hR
  have hK : Continuous (fun q : Level => hessianMatrix D q ω) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (EuclideanSpace.proj i).continuous.comp (hN.clm_apply (continuous_const (y := EuclideanSpace.single j 1)))
  have hF : Continuous F := hK.subtype_mk _
  exact (continuous_rootDomain D.N).comp hF

end
end SKSharp.Energy
