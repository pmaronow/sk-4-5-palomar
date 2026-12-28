module
public import SX.Short.Statements.Mixed

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper UpperFlank BudgetScale

private def thermFixed (s : ShortScope) : Twig.Fixed where
  β := s.β
  β₁ := s.beta
  K := s.K
  B := s.B
  top := s.top
  C := s.C
  Cw := s.Cw
  Q := s.Q
  Cv := s.Cv
  htop := s.interior
  hC := s.c
  hCw := s.cw
  hQ := s.q
  hCv := s.cv

private def thermBand {s : ShortScope} {n : ℕ} (x : ShortCase s n) (f : ShortFrame x) :
    Twig.Band (thermFixed s) where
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
  upper := by
    have h := x.cap
    have hN : x.O.N = n := x.time.1
    show x.O.ρ / hardStart x.O.N ≤ radius x.O.N ^ (-(7/20:ℝ))
    rw [hN]
    rw [hN] at h
    exact h
  poly := x.poly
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

private theorem clock_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) (f : ShortFrame x) :
    0 < x.M := by
  have hN : (0:ℝ) < (x.D.N : ℝ) := by exact_mod_cast x.D.positiveSize
  have hβ : 0 < x.D.β := x.D.positiveBeta
  have hρ : 0 < x.D.ρ := f.ht.1
  have e : x.M = (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ) := rfl
  rw [e]
  exact mul_pos hN (mul_pos (pow_pos hβ 2) hρ)

private theorem band_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.v := by
  have hA : (0:ℝ) < x.A := by linarith [x.one]
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) x.high

private theorem one_add_log_le (A : ℝ) (hA : 1 ≤ A) :
    1 + Real.log A ≤ 10 * A ^ (1/10:ℝ) := by
  have hpos : 0 < A := by linarith
  have hy : 0 < A ^ (1/10:ℝ) := Real.rpow_pos_of_pos hpos _
  have hlog : Real.log (A ^ (1/10:ℝ)) = (1/10:ℝ) * Real.log A := Real.log_rpow hpos _
  have h1 := Real.log_le_sub_one_of_pos hy
  linarith

private theorem bound_transfer {s : ShortScope} {n : ℕ} (x : ShortCase s n) (f : ShortFrame x)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (hk : 10 * C ≤ (k:ℝ)) :
    C * (1 + Real.log x.A) / (x.M * x.v) ≤ (k:ℝ) * x.A ^ (1/10:ℝ) / (x.M * x.v) := by
  have hA : 1 ≤ x.A := x.one
  have hpos : 0 < x.A := by linarith
  have hMv : 0 < x.M * x.v := mul_pos (clock_pos x f) (band_pos x)
  have hy : 0 < x.A ^ (1/10:ℝ) := Real.rpow_pos_of_pos hpos _
  have hnum : C * (1 + Real.log x.A) ≤ (k:ℝ) * x.A ^ (1/10:ℝ) := by
    have h1 := one_add_log_le x.A hA
    calc C * (1 + Real.log x.A) ≤ C * (10 * x.A ^ (1/10:ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = (10 * C) * x.A ^ (1/10:ℝ) := by ring
      _ ≤ (k:ℝ) * x.A ^ (1/10:ℝ) := mul_le_mul_of_nonneg_right hk hy.le
  exact div_le_div_of_nonneg_right hnum hMv.le

public theorem ShortShock : SKSharp.ShortShockStatement := by
  unfold SKSharp.ShortShockStatement SKSharp.ShortFrequently
  intro hTherm s
  obtain ⟨C, hC1, hOften⟩ := hTherm (thermFixed s)
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hOften
  refine Filter.eventually_atTop.2 ⟨⌈10 * C⌉₊, fun k hk => ?_⟩
  have hk10 : 10 * C ≤ (k:ℝ) := by
    have h1 : 10 * C ≤ ((⌈10 * C⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈10 * C⌉₊ : ℕ) : ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  refine Filter.eventually_atTop.2 ⟨N0, fun n hn x _ f => ?_⟩
  have hTh : Twig.Therm (thermBand x f) C := hN0 n hn (thermBand x f) rfl
  obtain ⟨hint, hbound⟩ := hTh x.η₀ le_rfl
  show ShortBill x.η₀ (physicalThermalSquare x.D) (x.shock k)
  unfold ShortBill
  exact ⟨hint, hbound.trans (bound_transfer x f C hC0 k hk10)⟩

end SKSharp.Short.Proofs
