module
public import SX.Short.Statements.Budget

namespace SKSharp.Short.Proofs

private theorem nat_lt_two_pow_aux (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    nlinarith

private theorem log_eventually (T : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, T ≤ Real.log n := by
  filter_upwards [Filter.eventually_ge_atTop ⌈Real.exp T⌉₊] with n hn
  have h1 : Real.exp T ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (Real.log_exp T).symm.le.trans (Real.log_le_log (Real.exp_pos T) h1)

private theorem order_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, 60 ≤ SKSharp.BudgetScale.order n := by
  filter_upwards [Filter.eventually_ge_atTop 2, log_eventually 35] with n hn2 hlog
  have hn2' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hell : 8 ≤ SKSharp.BudgetScale.ell n := by
    unfold SKSharp.BudgetScale.ell SKSharp.radius
    rw [Real.log_rpow hn0]
    linarith
  have h1 : (SKSharp.BudgetScale.ell n) ^ 2 ≤ ((SKSharp.BudgetScale.order n : ℕ) : ℝ) := by
    unfold SKSharp.BudgetScale.order
    exact Nat.le_ceil _
  have h2 : (60:ℝ) ≤ ((SKSharp.BudgetScale.order n : ℕ) : ℝ) := by nlinarith
  exact_mod_cast h2

private theorem radius_absorb (M : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SKSharp.radius n) ^ (1/20:ℝ) * (SKSharp.BudgetScale.ell n) ^ M ≤ 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 200 * ((M:ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 40 * ((M:ℝ) + 1) := ⟨_, rfl⟩
  have hM0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have hC0 : (0:ℝ) < C := by linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKne : K ≠ 0 := hK0.ne'
  filter_upwards [Filter.eventually_ge_atTop 2,
    log_eventually (200 * (M:ℝ) * Real.log C)] with n hn2 hlog
  have hn2' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hn0' : 0 < n := by omega
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (n:ℝ) ^ ((1:ℝ) / K) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact Real.one_le_rpow (by linarith) (le_of_lt (one_div_pos.2 hK0))
  have hq0 : 0 < q := by linarith
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = Real.log q := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact Real.log_nonneg hq1
  have hLlam : Real.log (n:ℝ) = K * lam := by
    rw [hlam, hq, Real.log_rpow hn0, ← mul_assoc, mul_one_div_cancel hKne, one_mul]
  have hlogq : lam ≤ q - 1 := by
    rw [hlam]; exact Real.log_le_sub_one_of_pos hq0
  have hell : SKSharp.BudgetScale.ell n = 1 + 40 * ((M:ℝ) + 1) * lam := by
    unfold SKSharp.BudgetScale.ell SKSharp.radius
    rw [Real.log_rpow hn0, hLlam, hK]
    ring
  have hell_le : SKSharp.BudgetScale.ell n ≤ C * q := by
    rw [hell, hC]
    have hqlam : 0 ≤ q - lam := by linarith
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 40 * ((M:ℝ) + 1)) hqlam]
  have hellpos : 0 < SKSharp.BudgetScale.ell n := by
    rw [hell]
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 40 * ((M:ℝ) + 1)) hlam0
    linarith
  have hlogell : Real.log (SKSharp.BudgetScale.ell n) ≤ Real.log C + lam := by
    have h1 := Real.log_le_log hellpos hell_le
    rw [Real.log_mul hC0.ne' hq0.ne', ← hlam] at h1
    exact h1
  have hLK : Real.log (n:ℝ) = 200 * ((M:ℝ) + 1) * lam := by rw [hLlam, hK]
  have hM : (M:ℝ) * Real.log (SKSharp.BudgetScale.ell n) ≤ (M:ℝ) * (Real.log C + lam) :=
    mul_le_mul_of_nonneg_left hlogell hM0
  have hrpos : 0 < SKSharp.radius n := SKSharp.radius_pos hn0'
  have hradlog : Real.log (SKSharp.radius n) = -(1/5) * Real.log (n:ℝ) := by
    unfold SKSharp.radius
    rw [Real.log_rpow hn0]
  have hprod : 0 < (SKSharp.radius n) ^ (1/20:ℝ) * (SKSharp.BudgetScale.ell n) ^ M :=
    mul_pos (Real.rpow_pos_of_pos hrpos _) (pow_pos hellpos M)
  apply (Real.log_nonpos_iff hprod.le).1
  rw [Real.log_mul (Real.rpow_pos_of_pos hrpos _).ne' (pow_pos hellpos M).ne',
    Real.log_rpow hrpos, Real.log_pow, hradlog]
  nlinarith [hM, hlog, hLK, hlam0]

private theorem width_key (r A : ℝ) (hr : 0 < r) (hA : 1 ≤ A)
    (h3 : r ^ (1/20:ℝ) * A ^ 3 ≤ 1) :
    (r * A ^ (89/100:ℝ)) ^ 2 * r ^ (1/20:ℝ) ≤ (r * A ^ (-(1/3:ℝ))) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hW : r * A ^ (89/100:ℝ) = (r * A ^ (-(1/3:ℝ))) * A ^ (367/300:ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hA0]
    norm_num
  have hsq : (A ^ (367/300:ℝ)) ^ 2 = A ^ (367/150:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num
  have hle : A ^ (367/150:ℝ) ≤ A ^ 3 := by
    have h1 : A ^ (367/150:ℝ) ≤ A ^ (3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    have h2 : A ^ (3:ℝ) = A ^ 3 := by
      rw [← Real.rpow_natCast]
      norm_num
    exact h1.trans h2.le
  have hs0 : 0 ≤ (r * A ^ (-(1/3:ℝ))) ^ 2 := sq_nonneg _
  rw [hW]
  calc ((r * A ^ (-(1/3:ℝ))) * A ^ (367/300:ℝ)) ^ 2 * r ^ (1/20:ℝ)
      = (r * A ^ (-(1/3:ℝ))) ^ 2 * ((A ^ (367/300:ℝ)) ^ 2 * r ^ (1/20:ℝ)) := by ring
    _ = (r * A ^ (-(1/3:ℝ))) ^ 2 * (A ^ (367/150:ℝ) * r ^ (1/20:ℝ)) := by rw [hsq]
    _ ≤ (r * A ^ (-(1/3:ℝ))) ^ 2 * (A ^ 3 * r ^ (1/20:ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hs0
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr.le _)
    _ = (r * A ^ (-(1/3:ℝ))) ^ 2 * (r ^ (1/20:ℝ) * A ^ 3) := by ring
    _ ≤ (r * A ^ (-(1/3:ℝ))) ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 hs0
    _ = (r * A ^ (-(1/3:ℝ))) ^ 2 := mul_one _

private theorem two_primary (r A R E a : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hA : 1 ≤ A)
    (ha : 0 ≤ a)
    (hR : (r * A ^ (89/100:ℝ)) ^ 2 * R ≤ a * (r * A ^ (-(1/3:ℝ))) ^ 2)
    (hE : E ≤ r ^ (3/20:ℝ))
    (hK : (r * A ^ (89/100:ℝ)) ^ 2 * r ^ (1/20:ℝ) ≤ (r * A ^ (-(1/3:ℝ))) ^ 2) :
    2 * R + E / r ^ (1/10:ℝ) ≤ 2 * a + 1 ∧
      (r * A ^ (89/100:ℝ)) ^ 2 * (2 * R + E / r ^ (1/10:ℝ))
        ≤ (2 * a + 1) * (r * A ^ (-(1/3:ℝ))) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hW0 : 0 < r * A ^ (89/100:ℝ) := mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hs0 : 0 ≤ r * A ^ (-(1/3:ℝ)) := (mul_pos hr (Real.rpow_pos_of_pos hA0 _)).le
  have h1 : A ^ (-(1/3:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
  have h2 : 1 ≤ A ^ (89/100:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hsW : r * A ^ (-(1/3:ℝ)) ≤ r * A ^ (89/100:ℝ) := by
    have g1 := mul_le_mul_of_nonneg_left h1 hr.le
    have g2 := mul_le_mul_of_nonneg_left h2 hr.le
    linarith
  have hs2 : (r * A ^ (-(1/3:ℝ))) ^ 2 ≤ (r * A ^ (89/100:ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hsW) (add_nonneg hs0 (hs0.trans hsW))]
  have hRa : R ≤ a := by
    have h' : (r * A ^ (89/100:ℝ)) ^ 2 * R ≤ (r * A ^ (89/100:ℝ)) ^ 2 * a := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 ha]
    exact le_of_mul_le_mul_left h' (pow_pos hW0 2)
  have hu : 0 < r ^ (1/10:ℝ) := Real.rpow_pos_of_pos hr _
  have hEu : E / r ^ (1/10:ℝ) ≤ r ^ (1/20:ℝ) := by
    have h3 : E / r ^ (1/10:ℝ) ≤ r ^ (3/20:ℝ) / r ^ (1/10:ℝ) :=
      div_le_div_of_nonneg_right hE hu.le
    have h4 : r ^ (3/20:ℝ) / r ^ (1/10:ℝ) = r ^ (1/20:ℝ) := by
      rw [← Real.rpow_sub hr]
      norm_num
    linarith
  have hr20 : r ^ (1/20:ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  refine ⟨by linarith, ?_⟩
  have hpart : (r * A ^ (89/100:ℝ)) ^ 2 * (E / r ^ (1/10:ℝ))
      ≤ (r * A ^ (89/100:ℝ)) ^ 2 * r ^ (1/20:ℝ) :=
    mul_le_mul_of_nonneg_left hEu (sq_nonneg _)
  have expand : (r * A ^ (89/100:ℝ)) ^ 2 * (2 * R + E / r ^ (1/10:ℝ))
      = 2 * ((r * A ^ (89/100:ℝ)) ^ 2 * R)
        + (r * A ^ (89/100:ℝ)) ^ 2 * (E / r ^ (1/10:ℝ)) := by ring
  have hR2 : 2 * ((r * A ^ (89/100:ℝ)) ^ 2 * R)
      ≤ 2 * (a * (r * A ^ (-(1/3:ℝ))) ^ 2) := by linarith
  have hfin : (2 * a + 1) * (r * A ^ (-(1/3:ℝ))) ^ 2
      = 2 * (a * (r * A ^ (-(1/3:ℝ))) ^ 2) + (r * A ^ (-(1/3:ℝ))) ^ 2 := by ring
  rw [expand, hfin]
  linarith

private theorem two_secondary (r E : ℝ) (m : ℕ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hE : E ≤ r ^ (3/20:ℝ)) (hm : 60 ≤ m) :
    E * (r ^ (1/10:ℝ)) ^ (2 * m + 1) ≤ r ^ 12 := by
  have hm' : (60:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : 0 ≤ (r ^ (1/10:ℝ)) ^ (2 * m + 1) := pow_nonneg (Real.rpow_nonneg hr.le _) _
  have e1 : (r ^ (1/10:ℝ)) ^ (2 * m + 1) = r ^ ((2 * (m:ℝ) + 1) / 10) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have e2 : r ^ (12:ℝ) = r ^ (12:ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  calc E * (r ^ (1/10:ℝ)) ^ (2 * m + 1) ≤ r ^ (3/20:ℝ) * (r ^ (1/10:ℝ)) ^ (2 * m + 1) :=
        mul_le_mul_of_nonneg_right hE hu
    _ = r ^ (3/20:ℝ) * r ^ ((2 * (m:ℝ) + 1) / 10) := by rw [e1]
    _ = r ^ ((3/20:ℝ) + (2 * (m:ℝ) + 1) / 10) := (Real.rpow_add hr _ _).symm
    _ ≤ r ^ (12:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    _ = r ^ (12:ℕ) := e2

public theorem ShortSquareRate : SKSharp.ShortSquareRateStatement := by
  intro Z _ s a
  rw [Filter.eventually_atTop]
  refine ⟨2 * a + 1, fun k hk => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, order_eventually,
    radius_absorb (3 * s.B)] with n hn1 hord habs
  intro x _hkA hS hB
  have hn0 : 0 < n := by omega
  have hN : x.D.N = n := x.time.1
  have hxr : x.r = SKSharp.radius n := by
    show SKSharp.radius x.D.N = SKSharp.radius n
    rw [hN]
  have hr0 : 0 < x.r := by rw [hxr]; exact SKSharp.radius_pos hn0
  have hr1 : x.r ≤ 1 := by rw [hxr]; exact SKSharp.radius_le hn0
  have hA1 : 1 ≤ x.A := x.one
  have hAle : x.A ≤ (SKSharp.BudgetScale.ell n) ^ s.B := x.poly
  have hA3 : x.A ^ 3 ≤ (SKSharp.BudgetScale.ell n) ^ (3 * s.B) := by
    have hA0 : (0:ℝ) ≤ x.A := by linarith
    have h : x.A ^ 3 ≤ ((SKSharp.BudgetScale.ell n) ^ s.B) ^ 3 := by gcongr
    have e3 : ((SKSharp.BudgetScale.ell n) ^ s.B) ^ 3
        = (SKSharp.BudgetScale.ell n) ^ (3 * s.B) := by
      rw [← pow_mul, mul_comm]
    exact h.trans e3.le
  have habs' : x.r ^ (1/20:ℝ) * (SKSharp.BudgetScale.ell n) ^ (3 * s.B) ≤ 1 := by
    rw [hxr]
    exact habs
  have hK3 : x.r ^ (1/20:ℝ) * x.A ^ 3 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hA3 (Real.rpow_nonneg hr0.le _)).trans habs'
  have hKey := width_key x.r x.A hr0 hA1 hK3
  have hkR : (2 * (a:ℝ) + 1) ≤ (k:ℝ) := by exact_mod_cast hk
  unfold SKSharp.ShortCase.Delayed
  intro χ _ t ht hχ m hm e he2 heven hemax
  rcases Nat.eq_or_lt_of_le he2 with h | h
  · subst h
    obtain ⟨b, hV, hh, hw, hj, hbm, hR, hE⟩ := hS χ t ht hχ
    have hbm' : 60 ≤ b.m := by rw [hbm]; exact hord
    have hu : 0 < x.r ^ (1/10:ℝ) := Real.rpow_pos_of_pos hr0 _
    obtain ⟨hp1, hp2⟩ := two_primary x.r x.A b.R (4 * b.error + b.delay) (a:ℝ) hr0 hr1 hA1
      (Nat.cast_nonneg a) hR hE hKey
    refine ⟨b, x.r ^ (1/10:ℝ), hu, hV, hh, hw, by rw [hj], ?_, ?_, fun _ => ?_⟩
    · unfold SKSharp.Moving.primary SKSharp.Sides.price
      have hlt : k < 2 ^ k := nat_lt_two_pow_aux k
      have hle : k ≤ k * (m + 1) ^ 2 := by
        have := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
        nlinarith
      have hmono : 2 ^ k ≤ 2 ^ (k * (m + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) hle
      have hmono' : (2:ℝ) ^ k ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) := by exact_mod_cast hmono
      have hlt' : (k:ℝ) < (2:ℝ) ^ k := by exact_mod_cast hlt
      linarith [hp1]
    · unfold SKSharp.Moving.secondary
      exact two_secondary x.r (4 * b.error + b.delay) b.m hr0 hr1 hE hbm'
    · unfold SKSharp.Moving.primary
      have hWd : x.W = x.r * x.A ^ (89/100:ℝ) := rfl
      have hSd : x.star = x.r * x.A ^ (-(1/3:ℝ)) := rfl
      rw [hWd, hSd]
      have hsq := mul_le_mul_of_nonneg_right hkR (sq_nonneg (x.r * x.A ^ (-(1/3:ℝ))))
      linarith [hp2, hsq]
  · obtain ⟨b, u, hu, hV, hh, hw, hj, hp, hs⟩ := hB χ t ht hχ m hm e h heven hemax
    exact ⟨b, u, hu, hV, hh, hw, hj, hp, hs, fun h2 => absurd h2 (by omega)⟩
