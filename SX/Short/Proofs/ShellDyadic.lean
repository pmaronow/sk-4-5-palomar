module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

private theorem pow_two_rpow_nat' (t : ℝ) (i : ℕ) :
    ((2:ℝ)^i)^t = ((2:ℝ)^t)^i := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Real.mul_rpow (by positivity : (0:ℝ) ≤ 2^n) (by norm_num : (0:ℝ) ≤ 2), ih]

private theorem rpow_factor (a : ℝ) (ha : 0 < a) (i : ℕ) (p : ℝ) :
    (2 * (a * 2^i))^(p-2) / (a * 2^i) = 2^(p-2) * a^(p-3) * ((2:ℝ)^(p-3))^i := by
  have hu : 0 < a * 2^i := mul_pos ha (by positivity)
  have hsub : p - 3 = p - 2 - 1 := by ring
  have h1 : (a * 2^i)^(p-3) = (a * 2^i)^(p-2) / (a * 2^i) := by
    rw [hsub, Real.rpow_sub_one hu.ne']
  have h2 : (a * 2^i)^(p-3) = a^(p-3) * ((2:ℝ)^(p-3))^i := by
    rw [Real.mul_rpow ha.le (by positivity : (0:ℝ) ≤ 2^i), pow_two_rpow_nat']
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le, mul_div_assoc, ← h1, h2]
  ring

private theorem log_bound (β : ℝ) (i : ℕ) (X : ℝ)
    (hX : X ≤ (1 + β^2) * ((2:ℝ)^i)^3) (hX1 : 1 ≤ X) :
    Real.log X ≤ (Real.log (1 + β^2) + 3 * Real.log 2) * ((i:ℝ) + 1) := by
  have hpos : (0:ℝ) < 1 + β^2 := by positivity
  have hlog : Real.log X ≤ Real.log ((1 + β^2) * ((2:ℝ)^i)^3) :=
    Real.log_le_log (by linarith) hX
  rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlb : 0 ≤ Real.log (1 + β^2) := Real.log_nonneg (by nlinarith [sq_nonneg β])
  have hi : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
  push_cast at hlog
  nlinarith [mul_nonneg hlb hi, mul_nonneg hl2 hi]

private theorem harg_aux (a v β s m B C : ℝ) (ha : 0 < a) (hs : 0 < s) (hv : 0 < v)
    (hC : 1 ≤ C) (_hm0 : 0 ≤ m) (hm : m ≤ 2*v) (hBu : a*s*B = a*s + 24*C*v) :
    m*(a*s)^2*(β^2/a^3) ≤ β^2*s^3*(16*B) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hCv : v ≤ C*v := by nlinarith [mul_le_mul_of_nonneg_right hC hv.le]
  have hk : 2*v ≤ 16*(a*s*B) := by nlinarith [mul_pos ha hs]
  have hmain : m*(a*s)^2*(β^2/a^3) = (m*s^2*β^2)/a := by
    field_simp
  rw [hmain, div_le_iff₀ ha]
  have h1 : m*(s^2*β^2) ≤ 2*v*(s^2*β^2) := mul_le_mul_of_nonneg_right hm (by positivity)
  have h2 : 2*v*(s^2*β^2) ≤ 16*(a*s*B)*(s^2*β^2) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  nlinarith [h1, h2]

private theorem key_bound (a v M β C m p : ℝ) (i : ℕ)
    (ha : 0 < a) (hu : a * 2^i ≤ 1) (hv : 0 < v) (hM : M * v = β^2 / a^3)
    (hβ : 1 < β) (hC : 1 ≤ C) (hm0 : 0 ≤ m) (hm : m ≤ 2 * v)
    (hp2 : 2 < p) (hp3 : p < 3) :
    (2 * (a * 2^i))^(p-2) * (256 * (1 + 2*(12*C*v)/(a*2^i)) / (M*v) *
      Real.log (1 + m * (a*2^i)^2 * (M*v) / (16 * (1 + 2*(12*C*v)/(a*2^i))))) ≤
    (12288 * C * (Real.log (1 + β^2) + 3 * Real.log 2)) * ((i:ℝ) + 1) *
      (a^3 + v * a^p * ((2:ℝ)^(p-3))^i) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hβne : β ≠ 0 := by intro h; linarith
  have hs : (0:ℝ) < 2^i := by positivity
  have hs1 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hu0 : 0 < a * 2^i := mul_pos ha hs
  have hC0 : 0 < C := by linarith
  have hβ2 : 1 ≤ β^2 := by nlinarith
  have hΛ : 0 ≤ Real.log (1 + β^2) + 3 * Real.log 2 := by
    have h1 : 0 ≤ Real.log (1 + β^2) := Real.log_nonneg (by nlinarith)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hMv0 : 0 ≤ M * v := by
    rw [hM]; exact div_nonneg (sq_nonneg β) (pow_nonneg ha.le 3)
  have hCv2 : 0 ≤ 2 * (12 * C * v) := by
    have := mul_pos hC0 hv; linarith
  set B : ℝ := 1 + 2*(12*C*v)/(a*2^i) with hB_def
  have hBpos : 0 < B := by
    have : 0 ≤ 2*(12*C*v)/(a*2^i) := div_nonneg hCv2 hu0.le
    rw [hB_def]; linarith
  have hBu : (a*2^i) * B = a*2^i + 24*C*v := by
    rw [hB_def]
    field_simp
    ring
  have harg : m * (a*2^i)^2 * (M*v) / (16*B) ≤ β^2 * ((2:ℝ)^i)^3 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 16*B), hM]
    exact harg_aux a v β (2^i) m B C ha hs hv hC hm0 hm hBu
  have hX0 : 0 ≤ m * (a*2^i)^2 * (M*v) / (16*B) :=
    div_nonneg (mul_nonneg (mul_nonneg hm0 (sq_nonneg _)) hMv0) (by linarith)
  have hX1 : 1 ≤ 1 + m * (a*2^i)^2 * (M*v) / (16*B) := by linarith
  have ht3 : 1 ≤ ((2:ℝ)^i)^3 := one_le_pow₀ hs1
  have hX2 : 1 + m * (a*2^i)^2 * (M*v) / (16*B) ≤ (1 + β^2) * ((2:ℝ)^i)^3 := by
    nlinarith [harg, ht3]
  have hℓ0 : 0 ≤ Real.log (1 + m * (a*2^i)^2 * (M*v) / (16*B)) := Real.log_nonneg hX1
  have hℓ := log_bound β i _ hX2 hX1
  generalize Real.log (1 + m * (a*2^i)^2 * (M*v) / (16*B)) = ℓ at hℓ0 hℓ ⊢
  have hPeq : 256 * B / (M*v) = 256 * a^3 / β^2 * B := by
    rw [hM]
    field_simp
  rw [hPeq]
  have hW0 : 0 ≤ (2 * (a*2^i))^(p-2) := Real.rpow_nonneg (by linarith) _
  have h2pow : (2:ℝ)^(p-2) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : p - 2 ≤ 1)
    rwa [Real.rpow_one] at this
  have hW2 : (2 * (a*2^i))^(p-2) ≤ 2 := by
    have h1 : (2 * (a*2^i))^(p-2) ≤ (2:ℝ)^(p-2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    linarith
  have hR0 : 0 ≤ a^(p-3) * ((2:ℝ)^(p-3))^i :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
  have hCv3 : 0 ≤ 24 * C * v := by
    have := mul_pos hC0 hv; linarith
  have hWX : (2 * (a*2^i))^(p-2) * (2*(12*C*v)/(a*2^i)) ≤
      48 * C * v * (a^(p-3) * ((2:ℝ)^(p-3))^i) := by
    have e : (2 * (a*2^i))^(p-2) * (2*(12*C*v)/(a*2^i)) =
        24 * C * v * ((2 * (a*2^i))^(p-2) / (a*2^i)) := by ring
    rw [e, rpow_factor a ha i p]
    calc 24 * C * v * (2^(p-2) * a^(p-3) * ((2:ℝ)^(p-3))^i)
        = 2^(p-2) * (24 * C * v * (a^(p-3) * ((2:ℝ)^(p-3))^i)) := by ring
      _ ≤ 2 * (24 * C * v * (a^(p-3) * ((2:ℝ)^(p-3))^i)) :=
          mul_le_mul_of_nonneg_right h2pow (mul_nonneg hCv3 hR0)
      _ = 48 * C * v * (a^(p-3) * ((2:ℝ)^(p-3))^i) := by ring
  have hWB : (2 * (a*2^i))^(p-2) * B =
      (2 * (a*2^i))^(p-2) + (2 * (a*2^i))^(p-2) * (2*(12*C*v)/(a*2^i)) := by
    rw [hB_def]; ring
  have hX0' : 0 ≤ 2*(12*C*v)/(a*2^i) := div_nonneg hCv2 hu0.le
  have hT0 : 0 ≤ (2 * (a*2^i))^(p-2) + (2 * (a*2^i))^(p-2) * (2*(12*C*v)/(a*2^i)) :=
    add_nonneg hW0 (mul_nonneg hW0 hX0')
  have hT : (2 * (a*2^i))^(p-2) + (2 * (a*2^i))^(p-2) * (2*(12*C*v)/(a*2^i)) ≤
      2 + 48 * C * v * (a^(p-3) * ((2:ℝ)^(p-3))^i) := by
    linarith
  have hc1 : 256 * a^3 / β^2 ≤ 256 * a^3 :=
    div_le_self (mul_nonneg (by norm_num) (pow_nonneg ha.le 3)) hβ2
  have hΛi : 0 ≤ (Real.log (1 + β^2) + 3 * Real.log 2) * ((i:ℝ) + 1) :=
    mul_nonneg hΛ (by positivity)
  have hℓ' : 256 * a^3 / β^2 * ℓ ≤ 256 * a^3 * ((Real.log (1 + β^2) + 3 * Real.log 2) * ((i:ℝ) + 1)) :=
    mul_le_mul hc1 hℓ hℓ0 (mul_nonneg (by norm_num) (pow_nonneg ha.le 3))
  have hfin1 := mul_le_mul hℓ' hT hT0
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha.le 3)) hΛi)
  have hmul : (2 * (a*2^i))^(p-2) * (256 * a^3 / β^2 * B * ℓ) =
      (256 * a^3 / β^2 * ℓ) * ((2 * (a*2^i))^(p-2) * B) := by ring
  rw [hmul, hWB]
  refine le_trans hfin1 ?_
  have hpa : a^p = a^3 * a^(p-3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    push_cast
    ring
  rw [hpa]
  have hA : 0 ≤ (Real.log (1 + β^2) + 3 * Real.log 2) * ((i:ℝ) + 1) * a^3 :=
    mul_nonneg hΛi (pow_nonneg ha.le 3)
  have hB' : 0 ≤ (Real.log (1 + β^2) + 3 * Real.log 2) * ((i:ℝ) + 1) * a^3 * (C - 1) :=
    mul_nonneg hA (by linarith)
  nlinarith [hA, hB']

public theorem ShellDyadic : SKSharp.Shell.ShellDyadicStatement := by
  unfold SKSharp.Shell.ShellDyadicStatement SKSharp.Shell.Step
  intro s j
  filter_upwards [Filter.eventually_ge_atTop
    ⌈12288 * s.C * (Real.log (1 + s.β^2) + 3 * Real.log 2)⌉₊] with k hk
  refine Filter.Eventually.of_forall (fun n => ?_)
  intro x _ _ hB0
  have hB : SKSharp.Shell.Base x := hB0
  have hKk : 12288 * s.C * (Real.log (1 + s.β^2) + 3 * Real.log 2) ≤ (k:ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
  unfold SKSharp.Shell.dyadic
  intro p hp i hi
  obtain ⟨hp2, hp3⟩ : 2 < p ∧ p < 3 := by
    simp only [SKSharp.Shell.low, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h <;> subst h <;> norm_num
  have hu : x.radiusV * 2^i ≤ 1 := hB.small i hi
  have ha : 0 < x.radiusV := (Set.mem_Ioc.mp hB.rad).1
  have hv : 0 < x.v := hB.pos
  have hM : x.M * x.v = s.β^2 / x.radiusV^3 := hB.scale
  have hm0 : 0 ≤ (SKSharp.Shell.ν x).real Set.univ := MeasureTheory.measureReal_nonneg
  have hm : (SKSharp.Shell.ν x).real Set.univ ≤ 2 * x.v := hB.mass
  have key := key_bound x.radiusV x.v x.M s.β s.C ((SKSharp.Shell.ν x).real Set.univ) p i
    ha hu hv hM s.beta s.c hm0 hm hp2 hp3
  simp only [SKSharp.Shell.weight, SKSharp.Shell.binCost, SKSharp.Shell.bins, SKSharp.Shell.y]
  have hF0 : 0 ≤ x.radiusV^3 + x.v * x.radiusV^p * ((2:ℝ)^(p-3))^i :=
    add_nonneg (pow_nonneg ha.le 3)
      (mul_nonneg (mul_nonneg hv.le (Real.rpow_nonneg ha.le _))
        (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))
  have hi0 : (0:ℝ) ≤ (i:ℝ) + 1 := by positivity
  exact le_trans key (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKk hi0) hF0)

end SKSharp.Short.Proofs
