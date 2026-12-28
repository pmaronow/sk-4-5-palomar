module
public import SX.Short.Statements.Panel

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.UpperFlank BudgetScale

private def scopeFixed (s : SKSharp.ShortScope) : SKSharp.Twig.Fixed :=
  ⟨s.β, s.beta, s.K, s.B, s.top, s.C, s.Cw, s.Q, s.Cv, s.interior, s.c, s.cw, s.q, s.cv⟩

private theorem upper_conv {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    (atProfile x.O x.μ).ρ / hardStart (atProfile x.O x.μ).N ≤
      (radius (atProfile x.O x.μ).N) ^ (-(7/20:ℝ)) := by
  have hN : x.O.N = n := x.time.1
  have h := x.cap
  show x.O.ρ / hardStart x.O.N ≤ (radius x.O.N) ^ (-(7/20:ℝ))
  rw [hN]
  rw [hN] at h
  exact h

private theorem poly_conv {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    (atProfile x.O x.μ).ρ / hardStart (atProfile x.O x.μ).N ≤ (ell n) ^ s.B := by
  have hN : x.O.N = n := x.time.1
  have h := x.poly
  show x.O.ρ / hardStart x.O.N ≤ (ell n) ^ s.B
  rw [hN]
  rw [hN] at h
  exact h

private def caseBand {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (f : SKSharp.ShortFrame x) : SKSharp.Twig.Band (scopeFixed s) where
  n := n
  ρ := x.ρ
  hρ := x.hρ
  half := x.ht
  O := x.O
  node := x.time
  ordinary := x.ordinary
  μ := x.μ
  pen := x.penalty
  cdfCtrl := x.controls
  widthCtrl := x.delta
  upper := upper_conv x
  poly := poly_conv x
  h := x.i
  floor := x.high
  cap := x.band
  near := x.near
  U := x.U
  coarse := x.coarse
  geometry := x.geometry
  row := f.m
  hr := f.hm
  hN := f.size
  ht := f.ht
  hc := f.hc

private theorem log_sq_le {A : ℝ} (hA : 16 ≤ A) :
    (1 + Real.log A) ^ 2 ≤ 160000 * A ^ (1/100:ℝ) := by
  have hA0 : 0 < A := by linarith
  have hexp1 : Real.exp 1 ≤ A := by
    have := Real.exp_one_lt_d9
    linarith
  have hy : 1 ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hr : A ^ (1/100:ℝ) = Real.exp (Real.log A / 200 + Real.log A / 200) := by
    rw [Real.rpow_def_of_pos hA0]
    congr 1
    ring
  have h1 : Real.log A / 200 + 1 ≤ Real.exp (Real.log A / 200) := by
    linarith [Real.add_one_le_exp (Real.log A / 200)]
  have h2 : (Real.log A / 200 + 1) * (Real.log A / 200 + 1)
      ≤ Real.exp (Real.log A / 200) * Real.exp (Real.log A / 200) :=
    mul_le_mul h1 h1 (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  rw [hr]
  nlinarith [h2, hy, sq_nonneg (Real.log A)]

private theorem budget_le {A K : ℝ} {k : ℝ} (hA : 16 ≤ A) (hK : 1 ≤ K)
    (hk : K * 160000 ≤ k) :
    K * (1 + Real.log A) ^ 2 ≤ k * A ^ (1/100:ℝ) := by
  have hL := log_sq_le hA
  have hp : 0 ≤ A ^ (1/100:ℝ) := Real.rpow_nonneg (by linarith) _
  have hK0 : (0:ℝ) ≤ K := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hL hK0, mul_le_mul_of_nonneg_right hk hp]

public theorem ShortThird : SKSharp.ShortThirdStatement := by
  unfold SKSharp.ShortThirdStatement SKSharp.ShortFrequently
  intro mom s
  obtain ⟨_C, K, _hC, hK, hO⟩ := mom (scopeFixed s)
  unfold SKSharp.Twig.Often at hO
  have hk : ∀ᶠ k : ℕ in atTop, K * 160000 ≤ (k:ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈K * 160000⌉₊] with k hk
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  filter_upwards [hk] with k hk'
  filter_upwards [hO] with n hn
  intro x _hxA f
  show SKSharp.ShortCase.third x k
  obtain ⟨hint, hbd⟩ := ((hn (caseBand x f) rfl).2.2) x.η₀ le_rfl
  unfold SKSharp.ShortCase.third SKSharp.ShortBill
  refine ⟨hint, le_trans hbd ?_⟩
  have hnum := budget_le (K := K) x.geometry.1 hK hk'
  have hM : 0 < x.M := Energy.clockMass_pos x.D f.ht.1
  exact div_le_div_of_nonneg_right hnum hM.le

end SKSharp.Short.Proofs
