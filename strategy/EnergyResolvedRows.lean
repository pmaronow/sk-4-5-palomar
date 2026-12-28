module
public import EnergyWeightedVariance
public import EnergyReplacementPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem resolvedRow_majorant {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {χ : Measure T} (ν : T → Measure Y) (f R : T → Y → ℝ) (J : T → ℝ)
    (hR : ∀ᵐ x ∂χ, Integrable (R x) (ν x))
    (hR₀ : ∀ᵐ x ∂χ, 0 ≤ᵐ[ν x] R x)
    (hf : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, |f x y| ≤ Real.sqrt (J x)*R x y)
    {J₀ R₀ : ℝ} (hJ : Moving.Majorant χ J J₀)
    (hSum : Moving.Majorant χ (fun x => (∫ y, R x y ∂ν x)^2) R₀) :
    Moving.Majorant χ (fun x => |∫ y, f x y ∂ν x|) (Real.sqrt J₀*Real.sqrt R₀) := by
  refine (sqrtProduct_majorant hJ hSum).mono ?_
  filter_upwards [hR,hR₀,hf] with x hx hx₀ hfx
  have h : |∫ y, f x y ∂ν x| ≤ ∫ y, Real.sqrt (J x)*R x y ∂ν x :=
    abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hx.const_mul _) hfx)
  rw [integral_const_mul] at h
  rw [Real.sqrt_sq (integral_nonneg_of_ae hx₀)]
  exact h

theorem resolvedEarlierRow_majorant {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {χ : Measure T} (ν : T → Measure Y)
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : T → Level) (z s : T → Y → Level)
    (hzs : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, z x y ≤ s x y)
    (hsp : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, s x y < p x)
    (A : T → Y → Path.Point D → RealMatrix D.N)
    (hA : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, ∀ᵐ ω ∂Path.law D,
      (A x y ω).PosSemidef ∧ (covarianceMatrix D (p x) ω-A x y ω).PosSemidef)
    (H : T → Path.Point D → ℝ) (C : T → Y → ℝ) (B : T → ℝ) (G : T → Y → ℝ)
    (hH : ∀ᵐ x ∂χ, StronglyMeasurable[Path.past D (p x)] (H x) ∧ MemLp (H x) ⊤ (Path.law D) ∧
      (0 ≤ᵐ[Path.law D] H x) ∧ 0 ≤ B x ∧ (∫ ω, (H x ω)^2 ∂Path.law D) ≤ (B x)^2)
    (hG : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, 0 ≤ G x y ∧
      (∫ ω, ‖Path.x D (z x y) ω‖^4 ∂Path.law D) ≤ (G x y)^2)
    {J₀ R₀ : ℝ}
    (hJ : Moving.Majorant χ (fun x => ∫ ω, H x ω*Path.covarianceForm D (p x) (Path.x D (p x) ω) ω ∂Path.law D) J₀)
    (hI : ∀ᵐ x ∂χ,
      Integrable (fun y => |C x y| * Real.sqrt (B x*(2160/elapsedClock D (s x y) (p x))*G x y)) (ν x))
    (hR : Moving.Majorant χ
      (fun x => (∫ y, |C x y| * Real.sqrt (B x*(2160/elapsedClock D (s x y) (p x))*G x y) ∂ν x)^2) R₀) :
    Moving.Majorant χ (fun x => |∫ y, C x y*(∫ ω, H x ω *
      ⟪Path.x D (p x) ω,matrixOp (A x y ω) (Path.x D (z x y) ω)⟫_ℝ ∂Path.law D) ∂ν x|)
      (Real.sqrt J₀*Real.sqrt R₀) := by
  refine resolvedRow_majorant ν _ _ _ hI
    (.of_forall fun x => .of_forall fun y => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_ hJ hR
  filter_upwards [hzs,hsp,hA,hH,hG] with x hs hp ha hh hg
  filter_upwards [hs,hp,ha,hg] with y hz hy hM hGy
  rw [abs_mul]
  have h := abs_integral_le_integral_abs.trans (resolvedArm_weighted_le D hN hρ hz hy (A x y) hM
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hGy.1 hh.2.2.2.2 hGy.2)
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

theorem resolvedFutureRow_majorant {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {χ : Measure T} (ν : T → Measure Y)
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : T → Level) (z s u : T → Y → Level)
    (hzs : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, z x y ≤ s x y)
    (hsu : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, s x y < u x y)
    (hpu : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, p x ≤ u x y)
    (H : T → Path.Point D → ℝ) (C : T → Y → ℝ) (B : T → ℝ) (G : T → Y → ℝ)
    (hH : ∀ᵐ x ∂χ, StronglyMeasurable[Path.past D (p x)] (H x) ∧ MemLp (H x) ⊤ (Path.law D) ∧
      (0 ≤ᵐ[Path.law D] H x) ∧ 0 ≤ B x ∧ (∫ ω, (H x ω)^2 ∂Path.law D) ≤ (B x)^2)
    (hG : ∀ᵐ x ∂χ, ∀ᵐ y ∂ν x, 0 ≤ G x y ∧
      (∫ ω, ‖Path.x D (z x y) ω‖^4 ∂Path.law D) ≤ (G x y)^2)
    {J₀ R₀ : ℝ}
    (hJ : Moving.Majorant χ (fun x => ∫ ω, H x ω*Path.covarianceForm D (p x) (Path.x D (p x) ω) ω ∂Path.law D) J₀)
    (hI : ∀ᵐ x ∂χ,
      Integrable (fun y => |C x y| * Real.sqrt (B x*(2160/elapsedClock D (s x y) (u x y))*G x y)) (ν x))
    (hR : Moving.Majorant χ
      (fun x => (∫ y, |C x y| * Real.sqrt (B x*(2160/elapsedClock D (s x y) (u x y))*G x y) ∂ν x)^2) R₀) :
    Moving.Majorant χ (fun x => |∫ y, C x y*(∫ ω, H x ω *
      ⟪Path.x D (p x) ω,covarianceOperator D (u x y) ω (Path.x D (z x y) ω)⟫_ℝ ∂Path.law D) ∂ν x|)
      (Real.sqrt J₀*Real.sqrt R₀) := by
  refine resolvedRow_majorant ν _ _ _ hI
    (.of_forall fun x => .of_forall fun y => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_ hJ hR
  filter_upwards [hzs,hsu,hpu,hH,hG] with x hs hu hp hh hg
  filter_upwards [hs,hu,hp,hg] with y hz hy hpy hGy
  rw [abs_mul]
  have h := abs_integral_le_integral_abs.trans (resolvedFutureCovariance_weighted_le D hN hρ hz hy hpy
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hGy.1 hh.2.2.2.2 hGy.2)
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

end
end SKSharp.Energy
