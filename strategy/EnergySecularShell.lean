module
public import EnergyEarlierClock
public import EnergyResolvedRows
public import EnergyActiveRawKernel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def secularMatrix (D : Trial) (p u : Level) (U : Option (Option Level)) (ω : Path.Point D) : RealMatrix D.N :=
  match U with
  | none => covarianceMatrix D u ω
  | some W => rawArmMatrix D p W ω

theorem secularEarlier_integral_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (p : Level) (u : Level → Level) (hu : Measurable u)
    (U : Level → Option (Option Level))
    {η w K v B C₀ G₀ : ℝ} (hη : 0 < η) (hw : 0 < w) (hK : 0 ≤ K)
    (hv : 0 < v) (hCDF : v ≤ cdf D ((p:ℝ)/2)) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hG₀ : 0 ≤ G₀)
    (hMass : ∀ h ∈ Icc η w, ν.real (earlierShell p η h) ≤ K*h)
    (hpu : ∀ z ∈ earlierShell p η w, p ≤ u z)
    (hU : ∀ z ∈ earlierShell p η w, ∀ W, U z = some W → (u z = p ∧ ∀ t ∈ W, p ≤ t))
    {H : Path.Point D → ℝ} (hHm : StronglyMeasurable[Path.past D p] H)
    (hH : MemLp H ⊤ (Path.law D)) (hH₀ : 0 ≤ᵐ[Path.law D] H)
    (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : ∀ z ∈ earlierShell p η w, (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ G₀^2)
    (C : Level → ℝ) (hC : Measurable C) (hCG : ∀ z ∈ earlierShell p η w, |C z| ≤ C₀) :
    |∫ z in earlierShell p η w, C z*(∫ ω, H ω *
      ⟪Path.x D p ω,matrixOp (secularMatrix D p (u z) (U z) ω) (Path.x D z ω)⟫_ℝ ∂Path.law D) ∂ν| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D) *
      (C₀ * Real.sqrt (4320*B*G₀/(clockMass D.N D.β D.ρ*v^2)) * (2*K*Real.sqrt w)) := by
  let J := ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D
  let R := fun z => |C z| * Real.sqrt (B*(2160/elapsedClock D (resolvedStart p z) (u z))*G₀)
  let f := fun z => C z*(∫ ω, H ω *
    ⟪Path.x D p ω,matrixOp (secularMatrix D p (u z) (U z) ω) (Path.x D z ω)⟫_ℝ ∂Path.law D)
  obtain ⟨hRI,hR⟩ := earlierShell_clock_bound D hρ ν p u hu hη hw hK hv hCDF hB hC₀ hG₀
    hMass hpu C (fun _ => G₀) hC measurable_const (fun z hz => ⟨hCG z hz,hG₀,le_rfl⟩)
  change |∫ z in earlierShell p η w, f z ∂ν| ≤ _
  have hb : ∀ᵐ z ∂ν.restrict (earlierShell p η w), |f z| ≤ Real.sqrt J*R z := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_earlierShell p η w)] with z hz
    have hzlt : z < p := by
      change (z:ℝ) < (p:ℝ)
      exact sub_pos.mp (hη.trans_le hz.1)
    have hzs : z ≤ resolvedStart p z := le_max_left _ _
    have hsu := resolvedStart_lt hzlt (hpu z hz)
    have hA : (∫ ω, |H ω * ⟪Path.x D p ω,matrixOp (secularMatrix D p (u z) (U z) ω)
        (Path.x D z ω)⟫_ℝ| ∂Path.law D) ≤
        Real.sqrt J*Real.sqrt (B*(2160/elapsedClock D (resolvedStart p z) (u z))*G₀) := by
      cases hzu : U z with
      | none =>
        unfold secularMatrix
        exact resolvedFutureCovariance_weighted_le D hN hρ hzs hsu (hpu z hz)
          hHm hH hH₀ hB hG₀ hH₂ (hG₂ z hz)
      | some W =>
        obtain ⟨he,hWu⟩ := hU z hz W hzu
        unfold secularMatrix
        rw [he] at hsu ⊢
        exact resolvedArm_weighted_le D hN hρ hzs hsu (rawArmMatrix D p W)
          (rawArmMatrix_order D hN hρ p W hWu) hHm hH hH₀ hB hG₀ hH₂ (hG₂ z hz)
    unfold f R
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hA) (abs_nonneg _)).trans_eq (by ring)
  have h := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hRI.const_mul (Real.sqrt J)) hb)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))

end
end SKSharp.Energy
