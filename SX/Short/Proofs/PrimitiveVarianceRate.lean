module
public import SX.Short.Statements.PrimitiveBV
public import UpperSharp
public import UPhysicalRoot
public import ExactOrder

namespace SKSharp.Short.Proofs

open SKUpper

private theorem shortRateClock {n : ℕ} {β ρ : ℝ} (hn : 0 < n) :
    clockMass n β ρ = β^2 * (ρ / hardStart n) / (radius n)^3 := by
  have hr : 0 < radius n := radius_pos hn
  have hr0 : radius n ≠ 0 := hr.ne'
  have hr5 : radius n ^ 5 = (n:ℝ)⁻¹ := by
    unfold radius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have e : (-(1/5:ℝ) * ((5:ℕ):ℝ)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one]
  have hn' : (n:ℝ) = (radius n ^ 5)⁻¹ := by rw [hr5, inv_inv]
  have he : hardStart n = radius n ^ 2 := rfl
  unfold clockMass fieldSpeed
  rw [hn', he]
  field_simp

private theorem shortRateRpow {β A r : ℝ} (hβ : 0 < β) (hA : 0 < A) (hr : 0 < r) :
    ((β^2 * A) / r^3)^(-(2/3:ℝ)) = (β^2)^(-(2/3:ℝ)) * A^(-(2/3:ℝ)) * r^2 := by
  have hβ2 : 0 ≤ β^2 := by positivity
  have hq : (r^3)^(-(2/3:ℝ)) * r^2 = 1 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_add hr]
    norm_num
  have hinv : ((r^3)^(-(2/3:ℝ)))⁻¹ = r^2 := inv_eq_of_mul_eq_one_right hq
  rw [Real.div_rpow (mul_nonneg hβ2 hA.le) (pow_pos hr 3).le, Real.mul_rpow hβ2 hA.le,
    div_eq_mul_inv, hinv]

private theorem shortRateAlg {r A β ρ V C M : ℝ} (hr : 0 < r) (hA : 0 < A) (hβ : 0 < β)
    (hρ : ρ = r^2 * A) (hM : M = β^2 * A / r^3)
    (h : ρ * V ≤ C * (r^4 * A^(1/3:ℝ))) :
    V ≤ C * (β^2)^(2/3:ℝ) * M^(-(2/3:ℝ)) := by
  rw [hM, shortRateRpow hβ hA hr]
  have hk : A^(-(2/3:ℝ)) * A = A^(1/3:ℝ) := by
    rw [← Real.rpow_add_one hA.ne']
    norm_num
  have hβ2 : 0 < β^2 := by positivity
  have hb : (β^2)^(2/3:ℝ) * (β^2)^(-(2/3:ℝ)) = 1 := by
    rw [← Real.rpow_add hβ2]
    norm_num
  have hgoal : C * (β^2)^(2/3:ℝ) * ((β^2)^(-(2/3:ℝ)) * A^(-(2/3:ℝ)) * r^2) =
      C * (A^(-(2/3:ℝ)) * r^2) := by
    calc
      _ = C * (((β^2)^(2/3:ℝ) * (β^2)^(-(2/3:ℝ))) * A^(-(2/3:ℝ)) * r^2) := by ring
      _ = _ := by rw [hb]; ring
  rw [hgoal]
  have hpos : 0 < r^2 * A := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  rw [← hk, hρ] at h
  calc
    r^2 * A * V ≤ C * (r^4 * (A^(-(2/3:ℝ)) * A)) := h
    _ = r^2 * A * (C * (A^(-(2/3:ℝ)) * r^2)) := by ring

private theorem shortRateCore {n : ℕ} {β ρ V C : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (hρ : hardStart n ≤ ρ)
    (h : ρ * V ≤ C * (pressureBudget n * (ρ / hardStart n)^(1/3:ℝ))) :
    V ≤ C * (β^2)^(2/3:ℝ) * (clockMass n β ρ)^(-(2/3:ℝ)) := by
  have hr : 0 < radius n := radius_pos hn
  have hs : 0 < hardStart n := pow_pos hr 2
  have hA : 0 < ρ / hardStart n := div_pos (hs.trans_le hρ) hs
  have hρeq : ρ = radius n ^ 2 * (ρ / hardStart n) := (mul_div_cancel₀ ρ hs.ne').symm
  have h' : ρ * V ≤ C * (radius n ^ 4 * (ρ / hardStart n)^(1/3:ℝ)) := h
  exact shortRateAlg hr hA hβ hρeq (shortRateClock hn) h'

public theorem PrimitiveVarianceRate : SKSharp.Primitive.VarianceRateStatement := by
  intro β hβ
  obtain ⟨C, hC, hCoarse⟩ := SKSharp.middleCoarseDefect hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine ⟨C * (β^2)^(2/3:ℝ), mul_pos hC (Real.rpow_pos_of_pos (pow_pos hβ0 2) _), ?_⟩
  filter_upwards [hCoarse, Filter.eventually_gt_atTop (0:ℕ)] with n hn hn0
  intro ρ hρ hρ1 O hO hOrd μ hPen
  have hρlt : ρ < 1 := by linarith
  have hcoarse := hn ρ hρ hρlt O hO hOrd μ hPen
  have hDρ : 0 < (atProfile O μ).ρ := hPen.1
  have hvar := SKSharp.replicaVariance_integral_le_defect (atProfile O μ) hDρ
  have hN : (atProfile O μ).N = n := hO.1
  have hB : (atProfile O μ).β = β := hO.2.1
  have hT : (atProfile O μ).ρ = ρ := hO.2.2.1
  have hkey := shortRateCore (V := defect (atProfile O μ)) (C := C) hn0 hβ0 hρ hcoarse
  show shortFreeVariance (atProfile O μ) ≤
    C * (β^2)^(2/3:ℝ) * (clockMass (atProfile O μ).N (atProfile O μ).β
      (atProfile O μ).ρ)^(-(2/3:ℝ))
  rw [hN, hB, hT]
  exact hvar.trans hkey

end SKSharp.Short.Proofs
