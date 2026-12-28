module
public import EnergyActiveArm
public import EnergyForkPrediction
public import PathSpine
public import QuantitativePaper.SpinMatrixDefectAlgebra
public import QuantitativePaper.SpinPairMoments

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

def drawThermal (D : Trial) (p : Level) (ω : Path.Point D) : ℝ :=
  ∫ z : Configuration D.N × Configuration D.N,
    (QuantitativePaper.overlap D.N z.1 z.2 - selfOverlap D p ω)^2 ∂(Path.draw D p ω).prod (Path.draw D p ω)

theorem drawSpin_first (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    ∀ᵐ ω ∂Path.law D, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂Path.draw D p ω) = spinMean D p ω.1 i := by
  have h := ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment
    (n:=D.N) D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' (oldTime_strict D hρ) p i
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [Path.draw_native D p,h] with ω he hw i
  rw [he]
  exact hw i

theorem drawSpin_second (D : Trial) (p : Level) (ω : Path.Point D) (i j : Fin D.N) :
    (∫ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j) ∂Path.draw D p ω) =
      spinCovariance D p ω.1 i j + spinMean D p ω.1 i*spinMean D p ω.1 j := by
  rw [integral_fintype Integrable.of_finite,spinCovariance,sub_add_cancel]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [smul_eq_mul,mul_comm]
    rfl

theorem covarianceForm_mean_eq (D : Trial) (p : Level) (ω : Path.Point D) :
    Path.covarianceForm D p (Path.x D p ω) ω = (D.N:ℝ)⁻¹^2 *
      ∑ i : Fin D.N, ∑ j : Fin D.N, spinCovariance D p ω.1 i j*spinMean D p ω.1 i*spinMean D p ω.1 j := by
  let r := (Real.sqrt (D.N:ℝ))⁻¹
  let m := spinMean D p ω.1
  let C := spinCovariance D p ω.1
  have hr : r^2 = (D.N:ℝ)⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  change (∑ i : Fin D.N, ∑ j : Fin D.N, C i j*(r*m i)*(r*m j))/(D.N:ℝ) = _
  have h (i j : Fin D.N) : C i j*(r*m i)*(r*m j) = r^2*(C i j*m i*m j) := by ring
  simp_rw [h,← Finset.mul_sum,hr]
  ring

theorem selfOverlap_eq_mean_sum (D : Trial) (p : Level) (ω : Path.Point D) :
    selfOverlap D p ω = (D.N:ℝ)⁻¹ * ∑ i : Fin D.N, (spinMean D p ω.1 i)^2 := by
  rw [Path.selfOverlap_eq_normSq]
  change ‖(Real.sqrt (D.N:ℝ))⁻¹ • spinMean D p ω.1‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.real_norm_sq_eq]

theorem drawThermal_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    drawThermal D p =ᵐ[Path.law D] fun ω => V D p ω + 2*Path.covarianceForm D p (Path.x D p ω) ω := by
  have hC : ∀ᵐ ω : Path.Point D ∂Path.law D, (spinCovariance D p ω.1).PosSemidef :=
    ((native.spin.2.1 D hN hρ).2.2.2).mono fun _ h => (h p).1
  filter_upwards [drawSpin_first D hρ p,hC] with ω hM hCω
  let C := spinCovariance D p ω.1
  let m := spinMean D p ω.1
  have hCs (i j : Fin D.N) : C i j = C j i := by
    simpa only [star_trivial] using hCω.isHermitian.apply j i
  rw [drawThermal,integral_overlap_defect_spin_product]
  simp_rw [hM,drawSpin_second D p ω]
  rw [spin_matrix_defect_expansion C hCs]
  rw [selfOverlap_eq_mean_sum,covarianceForm_mean_eq,V_eq]
  ring

end
end SKSharp.Energy
