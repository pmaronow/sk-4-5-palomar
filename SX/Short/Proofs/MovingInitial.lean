module
public import SX.Short.Statements.MovingPrices
public import UShortDerivativeReceipt

namespace SKSharp.Short.Proofs

private theorem mvPriceNonneg (d C : ℕ) : 0 ≤ SKSharp.Sides.price d C := by
  unfold SKSharp.Sides.price
  positivity

private theorem mvHLeW {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) :
    SKSharp.rankWidth r A ≤ SKSharp.UpperFlank.width r A := by
  unfold SKSharp.rankWidth SKSharp.UpperFlank.width
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le

private theorem mvClockMixed {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    r * A ^ (89/100:ℝ) * A ^ (1/400:ℝ) / (β ^ 2 * A / r ^ 3) ≤
      r * A ^ (1/250:ℝ) * r ^ 3 * A ^ (-(1/10:ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hβpos : 0 < β := by linarith
  have hr' : r ≠ 0 := hr.ne'
  have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  have eL : A ^ (89/100:ℝ) * A ^ (1/400:ℝ) = A ^ (357/400:ℝ) := by
    rw [← Real.rpow_add hA0]
    norm_num
  have eR : A ^ (226/250:ℝ) = A ^ (1/250:ℝ) * A ^ (-(1/10:ℝ)) * A := by
    rw [show (226/250:ℝ) = 1/250 + -(1/10) + 1 by norm_num, Real.rpow_add hA0,
      Real.rpow_add hA0, Real.rpow_one]
  have hle : A ^ (357/400:ℝ) ≤ A ^ (226/250:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have eq : r * A ^ (1/250:ℝ) * r ^ 3 * A ^ (-(1/10:ℝ)) * (β ^ 2 * A / r ^ 3) =
      β ^ 2 * (r * A ^ (226/250:ℝ)) := by
    rw [eR]
    field_simp
  rw [eq]
  have eL' : r * A ^ (89/100:ℝ) * A ^ (1/400:ℝ) = r * A ^ (357/400:ℝ) := by
    rw [mul_assoc, eL]
  rw [eL']
  have h1 : r * A ^ (357/400:ℝ) ≤ r * A ^ (226/250:ℝ) := mul_le_mul_of_nonneg_left hle hr.le
  have h2 : r * A ^ (226/250:ℝ) ≤ β ^ 2 * (r * A ^ (226/250:ℝ)) :=
    le_mul_of_one_le_left (by positivity) hβ2
  linarith

private theorem mvClockPlain {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    1 / (β ^ 2 * A / r ^ 3) ≤ 1 * r ^ 3 * A ^ (-(1/10:ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  have hr3 : 0 < r ^ 3 := by positivity
  have h1 : 1 / (β ^ 2 * A / r ^ 3) = r ^ 3 / (β ^ 2 * A) := by
    field_simp
  have h2 : r ^ 3 / (β ^ 2 * A) ≤ r ^ 3 / A :=
    div_le_div_of_nonneg_left hr3.le hA0 (le_mul_of_one_le_left hA0.le hβ2)
  have h3 : 1 / A ≤ A ^ (-(1/10:ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  calc 1 / (β ^ 2 * A / r ^ 3) = r ^ 3 / (β ^ 2 * A) := h1
    _ ≤ r ^ 3 / A := h2
    _ = r ^ 3 * (1 / A) := by ring
    _ ≤ r ^ 3 * A ^ (-(1/10:ℝ)) := mul_le_mul_of_nonneg_left h3 hr3.le
    _ = 1 * r ^ 3 * A ^ (-(1/10:ℝ)) := by ring

private theorem mvBudget {Θ r A S P Q m k : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hS : 0 < S) (hΘ : 0 ≤ Θ)
    (hSΘ : S ≤ Θ * (r * A ^ (89/100:ℝ)))
    (hsm : r ^ (3/10:ℝ) * A ^ 2 ≤ 1) (hm : 0 ≤ m) (hk0 : 0 ≤ k) (hkQ : Q + 2 ≤ k)
    (hP : P ≤ Q * (m + 1) * Θ * r ^ 3 * A ^ (-(1/50:ℝ))) :
    P / S ≤ k * (m + 1) ^ 200 * Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S - 2 * r ^ (23/10:ℝ) := by
  have hA0 : 0 < A := by linarith
  have hΘpos : 0 < Θ := by
    rcases hΘ.lt_or_eq with h | h
    · exact h
    · rw [← h] at hSΘ
      simp at hSΘ
      linarith
  have hG0 : 0 ≤ Θ * r ^ 3 * A ^ (-(1/50:ℝ)) := by positivity
  have hA89 : A ^ (89/100:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA0 _).ne'
  have hΘne : Θ ≠ 0 := hΘpos.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hsm2 : r ^ (3/10:ℝ) ≤ A ^ (-(91/100:ℝ)) := by
    have hA91 : 0 < A ^ (91/100:ℝ) := Real.rpow_pos_of_pos hA0 _
    have hle : A ^ (91/100:ℝ) ≤ A ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    rw [Real.rpow_two] at hle
    rw [Real.rpow_neg hA0.le, ← one_div, le_div_iff₀ hA91]
    have h3 : r ^ (3/10:ℝ) * A ^ (91/100:ℝ) ≤ r ^ (3/10:ℝ) * A ^ 2 :=
      mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.le _)
    linarith
  have hT : r ^ 2 * A ^ (-(91/100:ℝ)) ≤ Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S := by
    have h1 : Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / (Θ * (r * A ^ (89/100:ℝ))) ≤
        Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S := div_le_div_of_nonneg_left hG0 hS hSΘ
    have e : A ^ (-(91/100:ℝ)) = A ^ (-(1/50:ℝ)) * (A ^ (89/100:ℝ))⁻¹ := by
      rw [← Real.rpow_neg hA0.le, ← Real.rpow_add hA0]
      norm_num
    have h2 : Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / (Θ * (r * A ^ (89/100:ℝ))) =
        r ^ 2 * A ^ (-(91/100:ℝ)) := by
      rw [e]
      field_simp
    linarith
  have hB : 2 ≤ k * (m + 1) ^ 200 - Q * (m + 1) := by
    have hm1 : 1 ≤ m + 1 := by linarith
    have hpow : m + 1 ≤ (m + 1) ^ 200 := le_self_pow₀ hm1 (by norm_num)
    have h1 : k * (m + 1) ≤ k * (m + 1) ^ 200 := mul_le_mul_of_nonneg_left hpow hk0
    have h2 : k - Q ≤ (k - Q) * (m + 1) := le_mul_of_one_le_right (by linarith) hm1
    have h3 : (k - Q) * (m + 1) = k * (m + 1) - Q * (m + 1) := by ring
    linarith
  have hPS : P / S ≤ Q * (m + 1) * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) := by
    have h := div_le_div_of_nonneg_right hP hS.le
    calc P / S ≤ Q * (m + 1) * Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S := h
      _ = Q * (m + 1) * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) := by ring
  have hmain : k * (m + 1) ^ 200 * Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S =
      k * (m + 1) ^ 200 * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) := by ring
  rw [hmain]
  have h4 : 2 * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) ≤
      (k * (m + 1) ^ 200 - Q * (m + 1)) * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) :=
    mul_le_mul_of_nonneg_right hB (div_nonneg hG0 hS.le)
  have h5 : 2 * r ^ (23/10:ℝ) ≤ 2 * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) := by
    have hr23 : r ^ (23/10:ℝ) = r ^ 2 * r ^ (3/10:ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      norm_num
    have h6 : r ^ 2 * r ^ (3/10:ℝ) ≤ r ^ 2 * A ^ (-(91/100:ℝ)) :=
      mul_le_mul_of_nonneg_left hsm2 (by positivity)
    linarith
  have h7 : (k * (m + 1) ^ 200 - Q * (m + 1)) * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) =
      k * (m + 1) ^ 200 * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) -
        Q * (m + 1) * (Θ * r ^ 3 * A ^ (-(1/50:ℝ)) / S) := by
    ring
  linarith

private theorem mvSPos {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (hr : 0 < x.r) (hA : 0 < x.A) : 0 < u.S := by
  have hH : 0 < SKSharp.rankWidth x.r x.A := by
    unfold SKSharp.rankWidth
    positivity
  have hW : 0 < SKSharp.UpperFlank.width x.r x.A := by
    unfold SKSharp.UpperFlank.width
    positivity
  unfold ShortRun.S
  split_ifs
  · exact mul_pos hH hW
  · exact hH
  · exact hW

private theorem mvThetaNonneg {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z]
    (u : ShortRun x Z) (hr : 0 < x.r) (hA : 0 < x.A) : 0 ≤ u.Θ := by
  have hH : 0 < SKSharp.rankWidth x.r x.A := by
    unfold SKSharp.rankWidth
    positivity
  unfold ShortRun.Θ
  split_ifs
  · exact hH.le
  · exact zero_le_one

private theorem mvSLeTheta {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z]
    (u : ShortRun x Z) (hr : 0 < x.r) (hA : 1 ≤ x.A) :
    u.S ≤ u.Θ * SKSharp.UpperFlank.width x.r x.A := by
  unfold ShortRun.S ShortRun.Θ
  split_ifs
  · exact le_refl _
  · rw [one_mul]
    exact mvHLeW hr hA
  · rw [one_mul]

private theorem mvSmall {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    (h : ∀ A : ℝ, 1 ≤ A → A ≤ SKSharp.BudgetScale.ell n ^ s.B →
      SKSharp.radius n ^ (3/10:ℝ) * A ^ 2 ≤ 1) :
    x.r ^ (3/10:ℝ) * x.A ^ 2 ≤ 1 := by
  have hN : x.D.N = n := by
    obtain ⟨h0, -⟩ := x.time
    exact h0
  have e : x.r = SKSharp.radius n := by
    show SKSharp.radius x.D.N = SKSharp.radius n
    rw [hN]
  rw [e]
  exact h x.A x.one x.poly

private theorem mvCostMono {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) {a : Z → ℝ} {B B' : ℝ}
    (h : u.Cost a B) (hB : B ≤ B') : u.Cost a B' := by
  unfold ShortRun.Cost at h ⊢
  exact ⟨h.1, h.2.trans hB⟩

private noncomputable def mvQ (s : ShortScope) (j : ℕ) : ℝ :=
  336 * SKSharp.Motion.C s * SKSharp.UpperFlank.triangleDepthConstant *
      Real.sqrt (SKSharp.Sides.price 0 j) +
    32 * SKSharp.Motion.C s * SKSharp.Sides.price 0 j * (j : ℝ)

private theorem mvInitialBound {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (j k : ℕ)
    (hk : mvQ s j + 2 ≤ (k : ℝ)) (hsm : x.r ^ (3/10:ℝ) * x.A ^ 2 ≤ 1)
    (hgeo : SKSharp.Motion.Geometry u [] j) :
    SKSharp.Motion.budget u [] j / SKSharp.Motion.scale u [] ≤
      u.scaled k 0 - 2 * x.r ^ (23/10:ℝ) := by
  have hN : x.D.N = n := by
    obtain ⟨h0, -⟩ := x.time
    exact h0
  have hpos : 0 < x.D.N := by
    rw [hN]
    have := x.size
    omega
  have hr : 0 < x.r := SKSharp.radius_pos hpos
  have hr1 : x.r ≤ 1 := SKSharp.radius_le hpos
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hβ : 1 ≤ s.β := s.beta.le
  have hv : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) x.high
  have hC : 0 ≤ SKSharp.Motion.C s := by
    unfold SKSharp.Motion.C
    positivity
  have hSpos : 0 < u.S := mvSPos u hr hA0
  have hΘ : 0 ≤ u.Θ := mvThetaNonneg u hr hA0
  have hSΘ : u.S ≤ u.Θ * SKSharp.UpperFlank.width x.r x.A := mvSLeTheta u hr hA1
  have hF : 0 ≤ SKSharp.Sides.price 0 j := mvPriceNonneg 0 j
  have hWpos : 0 < SKSharp.UpperFlank.width x.r x.A := by
    unfold SKSharp.UpperFlank.width
    positivity
  have hscale : SKSharp.Motion.scale u [] = u.S := by
    simp [SKSharp.Motion.scale]
  have hC0 : SKSharp.Motion.C₀ u [] j = SKSharp.Sides.price 0 j * u.S := by
    simp [SKSharp.Motion.C₀, SKSharp.Motion.scale]
  have hrate : SKSharp.Motion.rate u [] =
      if u.mixed then x.W * x.A ^ (1/400:ℝ) else 1 := by
    simp [SKSharp.Motion.rate]
  have hs : 0 ≤ SKSharp.Motion.rate u [] := by
    rw [hrate]
    split_ifs
    · exact mul_nonneg hWpos.le (Real.rpow_nonneg hA0.le _)
    · norm_num
  have hC₀ : 0 ≤ SKSharp.Motion.C₀ u [] j := by
    rw [hC0]
    exact mul_nonneg hF hSpos.le
  have hX0 : 0 ≤ u.χ.real Set.univ := MeasureTheory.measureReal_nonneg
  have hX1 : u.χ.real Set.univ ≤ 2 := hgeo.mass
  have hY : (SKSharp.Motion.band x).real Set.univ ≤ 2 * x.v := hgeo.bandMass
  have hD₀ : 0 ≤ SKSharp.Motion.D₀ x j := by
    unfold SKSharp.Motion.D₀
    positivity
  have hD : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  have hCol : SKSharp.Motion.D₀ x j ≤ 2 * ((j:ℝ) * SKSharp.UpperFlank.width x.r x.A) ^ 2 :=
    le_refl _
  have hW' : SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j 0 ≤ x.r ^ (199/200:ℝ) := hgeo.rsmall
  have hRow : SKSharp.Motion.C₀ u [] j ≤
      SKSharp.Sides.price 0 j * u.Θ * SKSharp.UpperFlank.width x.r x.A := by
    rw [hC0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hSΘ hF
  have hclock : SKSharp.Motion.rate u [] / (s.β ^ 2 * x.A / x.r ^ 3) ≤
      u.Θ * x.r ^ 3 * x.A ^ (-(1/10:ℝ)) := by
    rw [hrate]
    unfold ShortRun.Θ
    split_ifs with hm
    · exact mvClockMixed hβ hr hA1
    · exact mvClockPlain hβ hr hA1
  have hrec := SKSharp.UpperFlank.short_seed_derivative_schedule (β := s.β) (r := x.r) (A := x.A)
    (v := x.v) (C := SKSharp.Motion.C s) (R := 0) (C₀ := SKSharp.Motion.C₀ u [] j)
    (F := SKSharp.Sides.price 0 j) (D := (j:ℝ)) (c := SKSharp.Sides.price 0 j)
    (s := SKSharp.Motion.rate u []) (K := 1) (X := u.χ.real Set.univ)
    (Y := (SKSharp.Motion.band x).real Set.univ) (D₀ := SKSharp.Motion.D₀ x j) (Θ := u.Θ)
    hβ hr hr1 hA1 hv hC (le_refl _) hC₀ hF hs zero_le_one (by norm_num) hX0 hX1 hY hD₀ hD hCol
    hΘ hsm u.j 0 hW' hRow hclock
  have hP : SKSharp.Motion.budget u [] j ≤
      mvQ s j * ((u.j : ℝ) + 1) * u.Θ * x.r ^ 3 * x.A ^ (-(1/50:ℝ)) := by
    refine le_trans hrec (le_of_eq ?_)
    unfold mvQ
    push_cast
    ring
  have key := mvBudget hr hA1 hSpos hΘ hSΘ hsm (Nat.cast_nonneg u.j) (Nat.cast_nonneg k) hk hP
  have hsc : u.scaled k 0 = (k : ℝ) * ((u.j : ℝ) + 1) ^ 200 * u.Θ * x.r ^ 3 *
      x.A ^ (-(1/50:ℝ)) / u.S := by
    simp [ShortRun.scaled, SKSharp.UpperFlank.shortPolynomial]
  rw [hscale, hsc]
  exact key

public theorem MovingInitial : SKSharp.MovingInitialStatement := by
  unfold SKSharp.MovingInitialStatement SKSharp.MotionStep
  intro Z _ s j
  filter_upwards [Filter.eventually_ge_atTop (⌈mvQ s j⌉₊ + 2)] with k hk
  filter_upwards [SKSharp.UpperFlank.short_seed_small_eventually s.B] with n hsmall
  intro x _ u _ f w _ hF
  obtain ⟨hgeo0, htri0⟩ := hF
  have hgeo : SKSharp.Motion.Geometry u w j := hgeo0
  have htri : ∀ θ, u.Cost (SKSharp.Motion.approx u f w θ)
      (SKSharp.Motion.budget u w j / SKSharp.Motion.scale u w) := htri0
  have hk' : mvQ s j + 2 ≤ (k : ℝ) := by
    have h1 : ((⌈mvQ s j⌉₊ + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : mvQ s j ≤ (⌈mvQ s j⌉₊ : ℝ) := Nat.le_ceil _
    push_cast at h1
    linarith
  have hsm := mvSmall x hsmall
  unfold SKSharp.Motion.initial
  intro hw0
  obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hw0
  unfold SKSharp.Motion.paid
  intro θ
  exact mvCostMono u (htri θ) (mvInitialBound u j k hk' hsm hgeo)

end SKSharp.Short.Proofs
