module

public import SX.Short.Statements.GrowthTransfer

open MeasureTheory Set Filter
open SKSharp.BudgetScale

namespace SKSharp.Short.Proofs

private theorem le_exp_aux (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

private theorem pow_eq_exp_log' (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

private theorem maj_const {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
    (c : ℝ) (hc : 0 ≤ c) (hm : χ.real univ ≤ 1) :
    SKSharp.Moving.Majorant χ (fun _ => c) c := by
  refine ⟨fun _ => c, integrable_const c, ?_, Filter.Eventually.of_forall fun _ => ⟨hc, le_rfl⟩⟩
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left hc hm

private theorem maj_sum {T ι : Type*} [MeasurableSpace T] (χ : Measure T)
    (f : ι → T → ℝ) (c : ι → ℝ) (s : Finset ι) :
    (∀ i ∈ s, SKSharp.Moving.Majorant χ (f i) (c i)) →
      SKSharp.Moving.Majorant χ (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on
  · intro _
    refine ⟨fun _ => 0, by simp, by simp, Filter.Eventually.of_forall fun _ => ⟨le_rfl, by simp⟩⟩
  · rename_i a s ha ih
    intro hs
    have h1 := SKSharp.Moving.Majorant.add (hs a (Finset.mem_insert_self a s))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have e1 : (fun z => ∑ i ∈ insert a s, f i z) = f a + fun z => ∑ i ∈ s, f i z := by
      funext z
      simp [Finset.sum_insert ha]
    rw [e1, Finset.sum_insert ha]
    exact h1

private theorem maj_slot {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {f X Y : T → ℝ} {c d H : ℝ} (hH : 0 < H)
    (hX : SKSharp.Moving.Majorant χ X c) (hY : SKSharp.Moving.Majorant χ Y d)
    (hf : ∀ᵐ z ∂χ, f z ≤ 16 * (X z + Y z) / H ^ 2) :
    SKSharp.Moving.Majorant χ f (16 * (c + d) / H ^ 2) := by
  have h1 := SKSharp.Moving.Majorant.scale (SKSharp.Moving.Majorant.add hX hY)
    (a := 16 / H ^ 2) (by positivity)
  refine SKSharp.Moving.Majorant.enlarge (SKSharp.Moving.Majorant.mono h1 ?_) (le_of_eq ?_)
  · filter_upwards [hf] with z hz
    have e : 16 * (X z + Y z) / H ^ 2 = 16 / H ^ 2 * (X z + Y z) := by ring
    show f z ≤ 16 / H ^ 2 * (X z + Y z)
    rw [← e]
    exact hz
  · ring

private theorem alg_identity (β r A : ℝ) (hβ : 0 < β) (hr : 0 < r) (hA : 0 < A) :
    A ^ 4 / (β ^ 2 * A / r ^ 3 * (r * A ^ (1/250 : ℝ)) ^ 2) = r * A ^ (374/125 : ℝ) / β ^ 2 := by
  have h1 : (A ^ (1/250 : ℝ)) ^ 2 = A ^ (1/125 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  have h2 : A ^ (374/125 : ℝ) * A * A ^ (1/125 : ℝ) = A ^ 4 := by
    have h3 : A ^ (374/125 : ℝ) * A ^ (1 : ℝ) * A ^ (1/125 : ℝ) = A ^ (4 : ℝ) := by
      rw [← Real.rpow_add hA, ← Real.rpow_add hA]
      norm_num
    rw [Real.rpow_one] at h3
    rw [h3, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb : 0 < A ^ (1/125 : ℝ) := Real.rpow_pos_of_pos hA _
  have hA' := hA.ne'
  have hr' := hr.ne'
  have hβ' := hβ.ne'
  have hb' := hb.ne'
  rw [mul_pow, h1, ← h2]
  field_simp

set_option maxHeartbeats 1000000 in
private theorem numeric_core (β : ℝ) (hβ : 1 < β) (B j : ℕ) (ℓ r A s : ℝ) (m h : ℕ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hlog : Real.log r = 1 - ℓ) (hℓs : ℓ = s ^ 3)
    (hs0 : 25 * (1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) + 26 ≤ s)
    (hA : 16 ≤ A) (hAB : A ≤ ℓ ^ B) (hm : (m : ℝ) + 1 ≤ 6 * s) (hh1 : 1 ≤ h) (hh2 : h ≤ m + 2) :
    6 * r ^ 20 + (2 : ℝ) ^ (j * (m + 1) ^ 2) * (ℓ ^ 32) ^ (2 * h) *
        ((h : ℝ) * (16 * ((2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / r ^ 3) +
          (2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / r ^ 3)) /
            (r * A ^ (1/250 : ℝ)) ^ 2))
      ≤ r ^ (24/25 : ℝ) := by
  have hβ0 : 0 < β := by linarith
  have hA0 : 0 < A := by linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hs26 : 26 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs0p : 0 < s := by linarith
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hℓ1 : 1 ≤ ℓ := by rw [hℓs]; exact one_le_pow₀ hs1
  have hℓpos : 0 < ℓ := by linarith
  have hlogℓ : Real.log ℓ = 3 * Real.log s := by
    rw [hℓs, Real.log_pow]; norm_num
  have hlogs : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0p
    linarith
  have hlogℓ0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
  have hlogℓ3 : Real.log ℓ ≤ 3 * s := by rw [hlogℓ]; linarith
  have hhR : (h : ℝ) ≤ 7 * s := by
    have : (h : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hh2
    linarith
  have hhR1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hm2 : ((m : ℝ) + 1) ^ 2 ≤ 36 * s ^ 2 := by
    have h0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    nlinarith [mul_le_mul hm hm h0 (by linarith : (0 : ℝ) ≤ 6 * s)]
  have hf1 : 32 * (h : ℝ) ≤ Real.exp (224 * s) := by
    have := le_exp_aux (224 * s)
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hPle : (2 : ℝ) ^ (j * (m + 1) ^ 2) ≤ Real.exp ((j * (m + 1) ^ 2 : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (j * (m + 1) ^ 2) ≤ (Real.exp 1) ^ (j * (m + 1) ^ 2) :=
          pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((j * (m + 1) ^ 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hPsq : ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 ≤ Real.exp (72 * (j : ℝ) * s ^ 2) := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (j * (m + 1) ^ 2) := by positivity
    have e1 := pow_le_pow_left₀ h0 hPle 2
    have e2 : (Real.exp ((j * (m + 1) ^ 2 : ℕ) : ℝ)) ^ 2
        = Real.exp (2 * ((j * (m + 1) ^ 2 : ℕ) : ℝ)) := by
      rw [sq, ← Real.exp_add, two_mul]
    have e3 : 2 * ((j * (m + 1) ^ 2 : ℕ) : ℝ) ≤ 72 * (j : ℝ) * s ^ 2 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hm2 hj0]
    exact e1.trans (e2.le.trans (Real.exp_le_exp.2 e3))
  have hL : (ℓ ^ 32) ^ (2 * h) ≤ Real.exp (1344 * s ^ 2) := by
    rw [← pow_mul, pow_eq_exp_log' ℓ hℓpos]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hhR) hlogℓ0,
      mul_nonneg (sub_nonneg.2 hlogℓ3) (by linarith : (0 : ℝ) ≤ 7 * s)]
  have hAy : A ^ (374/125 : ℝ) ≤ Real.exp (9 * (B : ℝ) * s) := by
    rw [Real.rpow_def_of_pos hA0]
    apply Real.exp_le_exp.2
    have h1 : Real.log A ≤ (B : ℝ) * Real.log ℓ := by
      have := Real.log_le_log hA0 hAB
      rwa [Real.log_pow] at this
    have hlA0 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
    have h2 : (B : ℝ) * Real.log ℓ ≤ (B : ℝ) * (3 * s) := mul_le_mul_of_nonneg_left hlogℓ3 hB0
    nlinarith
  have hβ2 : 1 ≤ β ^ 2 := by nlinarith
  have hAy0 : (0 : ℝ) ≤ A ^ (374/125 : ℝ) := Real.rpow_nonneg hA0.le _
  have hL0 : (0 : ℝ) ≤ (ℓ ^ 32) ^ (2 * h) := pow_nonneg (pow_nonneg hℓpos.le _) _
  have hprod : 32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h) * A ^ (374/125 : ℝ)
      ≤ Real.exp (224 * s) * Real.exp (72 * (j : ℝ) * s ^ 2) * Real.exp (1344 * s ^ 2)
        * Real.exp (9 * (B : ℝ) * s) := by
    have s1 := mul_le_mul hf1 hPsq (sq_nonneg _) (Real.exp_pos _).le
    have s2 := mul_le_mul s1 hL hL0 (by positivity)
    exact mul_le_mul s2 hAy hAy0 (by positivity)
  have hnn : 0 ≤ 32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
      * A ^ (374/125 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hL0) hAy0
  have hQ : 32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
      * A ^ (374/125 : ℝ) / β ^ 2
      ≤ Real.exp (224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s) := by
    calc 32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
          * A ^ (374/125 : ℝ) / β ^ 2
        ≤ 32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
          * A ^ (374/125 : ℝ) := div_le_self hnn hβ2
      _ ≤ Real.exp (224 * s) * Real.exp (72 * (j : ℝ) * s ^ 2) * Real.exp (1344 * s ^ 2)
          * Real.exp (9 * (B : ℝ) * s) := hprod
      _ = Real.exp (224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have hQ2 : 2 * (32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
      * A ^ (374/125 : ℝ) / β ^ 2) ≤ Real.exp ((ℓ - 1) / 25) := by
    have hY1 : (224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s) + 1
        ≤ (ℓ - 1) / 25 := by
      have hsle : s ≤ s ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right hs0p.le hs1
      have hYle : 224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s
          ≤ (1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) * s ^ 2 := by
        have e : (1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) * s ^ 2
            = 1568 * s ^ 2 + 72 * (j : ℝ) * s ^ 2 + 9 * ((B : ℝ) * s ^ 2) := by ring
        rw [e]
        linarith [mul_le_mul_of_nonneg_left hsle hB0]
      have hfin : (1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) * s ^ 2 + 1 ≤ (s ^ 3 - 1) / 25 := by
        have e2 : s * s ^ 2 = s ^ 3 := by ring
        have e3 : (25 * (1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) + 26) * s ^ 2
            = 25 * ((1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) * s ^ 2) + 26 * s ^ 2 := by ring
        have h4 := mul_le_mul_of_nonneg_right hs0 (sq_nonneg s)
        rw [e3, e2] at h4
        linarith
      rw [hℓs]
      linarith
    calc 2 * (32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
          * A ^ (374/125 : ℝ) / β ^ 2)
        ≤ 2 * Real.exp (224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hQ (by norm_num)
      _ ≤ Real.exp 1 * Real.exp (224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (1 + (224 * s + 72 * (j : ℝ) * s ^ 2 + 1344 * s ^ 2 + 9 * (B : ℝ) * s)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp ((ℓ - 1) / 25) := Real.exp_le_exp.2 (by linarith)
  have hEr : r ^ (24/25 : ℝ) = r * Real.exp ((ℓ - 1) / 25) := by
    calc r ^ (24/25 : ℝ) = Real.exp (Real.log r * (24/25)) := Real.rpow_def_of_pos hr0 _
      _ = Real.exp (Real.log r + (ℓ - 1) / 25) := by congr 1; linarith
      _ = Real.exp (Real.log r) * Real.exp ((ℓ - 1) / 25) := Real.exp_add _ _
      _ = r * Real.exp ((ℓ - 1) / 25) := by rw [Real.exp_log hr0]
  have hr19 : r ^ 19 ≤ 1 := pow_le_one₀ hr0.le hr1
  have h676 : (676 : ℝ) ≤ s ^ 2 := by
    have := mul_le_mul hs26 hs26 (by norm_num) (by linarith)
    rw [sq]
    linarith
  have hℓbig : 276 ≤ ℓ := by
    rw [hℓs]
    have e : s * s ^ 2 = s ^ 3 := by ring
    have := mul_le_mul_of_nonneg_left h676 hs0p.le
    linarith
  have hEge : 12 ≤ Real.exp ((ℓ - 1) / 25) := by
    have := Real.add_one_le_exp ((ℓ - 1) / 25)
    linarith
  have h6 : 6 * r ^ 20 ≤ r * Real.exp ((ℓ - 1) / 25) / 2 := by
    have e : r ^ 20 = r * r ^ 19 := by ring
    have a1 := mul_le_mul_of_nonneg_left hr19 hr0.le
    have a2 := mul_le_mul_of_nonneg_left hEge hr0.le
    rw [e]
    linarith
  have hrQ : r * (32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
      * A ^ (374/125 : ℝ) / β ^ 2) ≤ r * Real.exp ((ℓ - 1) / 25) / 2 := by
    have := mul_le_mul_of_nonneg_left hQ2 hr0.le
    linarith
  have key := alg_identity β r A hβ0 hr0 hA0
  have hT : (2 : ℝ) ^ (j * (m + 1) ^ 2) * (ℓ ^ 32) ^ (2 * h) *
        ((h : ℝ) * (16 * ((2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / r ^ 3) +
          (2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / r ^ 3)) /
            (r * A ^ (1/250 : ℝ)) ^ 2))
      = r * (32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
          * A ^ (374/125 : ℝ) / β ^ 2) := by
    have e1 : (2 : ℝ) ^ (j * (m + 1) ^ 2) * (ℓ ^ 32) ^ (2 * h) *
        ((h : ℝ) * (16 * ((2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / r ^ 3) +
          (2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / r ^ 3)) /
            (r * A ^ (1/250 : ℝ)) ^ 2))
        = 32 * (h : ℝ) * ((2 : ℝ) ^ (j * (m + 1) ^ 2)) ^ 2 * (ℓ ^ 32) ^ (2 * h)
          * (A ^ 4 / (β ^ 2 * A / r ^ 3 * (r * A ^ (1/250 : ℝ)) ^ 2)) := by
      ring
    rw [e1, key]
    ring
  rw [hT, hEr]
  linarith

private theorem numeric_threshold (β : ℝ) (hβ : 1 < β) (B j : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (A : ℝ) (m h : ℕ), 16 ≤ A → A ≤ ell n ^ B →
      (m : ℝ) + 1 ≤ 6 * ell n ^ (1/3 : ℝ) → 1 ≤ h → h ≤ m + 2 →
      6 * radius n ^ 20 + (2 : ℝ) ^ (j * (m + 1) ^ 2) * (ell n ^ 32) ^ (2 * h) *
          ((h : ℝ) * (16 * ((2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / radius n ^ 3) +
            (2 : ℝ) ^ (j * (m + 1) ^ 2) * A ^ 4 / (β ^ 2 * A / radius n ^ 3)) /
              (radius n * A ^ (1/250 : ℝ)) ^ 2))
        ≤ radius n ^ (24/25 : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 25 * (1568 + 72 * (j : ℝ) + 9 * (B : ℝ)) + 26 := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  refine ⟨⌈Real.exp (5 * (S ^ 3 - 1))⌉₊ + 1, fun n hn A m h hA hAB hm hh1 hh2 => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 5 * (S ^ 3 - 1) ≤ Real.log n := by
    have hc : Real.exp (5 * (S ^ 3 - 1)) ≤ (n : ℝ) := by
      have h1 : ((⌈Real.exp (5 * (S ^ 3 - 1))⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp (5 * (S ^ 3 - 1))⌉₊ ≤ n)
      exact le_trans (Nat.le_ceil _) h1
    calc 5 * (S ^ 3 - 1) = Real.log (Real.exp (5 * (S ^ 3 - 1))) := (Real.log_exp _).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) hc
  have hradlog : Real.log (radius n) = -(1/5) * Real.log n := by
    unfold radius
    exact Real.log_rpow hnpos _
  have hell : ell n = 1 - Real.log (radius n) := rfl
  have hℓbig : S ^ 3 ≤ ell n := by
    rw [hell, hradlog]
    linarith
  have hℓ0 : 0 < ell n := by
    have : 0 < S ^ 3 := pow_pos hSpos 3
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ell n ^ (1/3 : ℝ) := ⟨_, rfl⟩
  have hs3 : s ^ 3 = ell n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    norm_num
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.rpow_nonneg hℓ0.le _
  have hsS : S ≤ s := by
    by_contra hc
    rw [not_le] at hc
    have hq : 0 < S ^ 2 + S * s + s ^ 2 := by
      nlinarith [mul_pos hSpos hSpos, mul_nonneg hSpos.le hs0, sq_nonneg s]
    have hprod := mul_pos (sub_pos.2 hc) hq
    have hcube : s ^ 3 < S ^ 3 := by nlinarith [hprod]
    linarith
  have hm' : (m : ℝ) + 1 ≤ 6 * s := by
    rw [hs]
    exact hm
  have hlog_r : Real.log (radius n) = 1 - ell n := by
    rw [hell]
    ring
  have hr0 : 0 < radius n := radius_pos (by omega)
  have hr1 : radius n ≤ 1 := by
    unfold radius
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  exact numeric_core β hβ B j (ell n) (radius n) A s m h hr0 hr1 hlog_r hs3.symm
    (by rw [← hS]; exact hsS) hA hAB hm' hh1 hh2

public theorem GrowthReplacementRate : SKSharp.GrowthReplacementRateStatement := by
  unfold SKSharp.GrowthReplacementRateStatement SKSharp.GrowthNext
  intro p j
  refine Filter.Eventually.of_forall fun k => ?_
  obtain ⟨n₀, hn₀⟩ := numeric_threshold p.β p.hβ p.B j
  refine Filter.eventually_atTop.2 ⟨n₀, fun N hN R hR => ?_⟩
  have hR' : growthBase R j ∧ (growthUnary R j ∧ (growthSlotLoss R j ∧ growthTelescoping R j)) :=
    hR
  obtain ⟨hbase, hunary, hslot, htel⟩ := hR'
  have hb' : (growthScales R j ∧ growthRanks R j) ∧ (growthOrders R j ∧ growthMoments R j) :=
    hbase
  obtain ⟨⟨hsc, hrk⟩, hord, -⟩ := hb'
  obtain ⟨-, hDN, -, -, -, -, -, hA1, -, hH0, -, -, hMdef, -⟩ := hsc
  have hχ1 : R.χ.real univ ≤ 1 := by
    unfold growthRanks at hrk
    exact hrk.2.2.2.2.2.2.1
  have hm6 : (R.m : ℝ) + 1 ≤ 6 * (ell N) ^ (1/3 : ℝ) := by
    unfold growthOrders at hord
    dsimp only at hord
    exact hord.2.2.2.1
  have hL2 : (2 : ℝ) ≤ R.L := by
    unfold growthOrders at hord
    dsimp only at hord
    exact hord.2.2.2.2.2.1
  have hA16 : (16 : ℝ) ≤ R.A := R.floor
  have hshort : R.A ≤ ell N ^ p.B := R.short
  have hr : R.r = radius N := by
    show radius R.D.N = radius N
    rw [hDN]
  have hL : R.L = ell N ^ 32 := by
    show ell R.D.N ^ 32 = ell N ^ 32
    rw [hDN]
  have hH : R.H = radius N * R.A ^ (1/250 : ℝ) := by
    show rankWidth (radius R.D.N) R.A = radius N * R.A ^ (1/250 : ℝ)
    simp only [rankWidth, hDN]
  have hM : R.M = p.β ^ 2 * R.A / radius N ^ 3 := by
    rw [hMdef, hr]
  have hP : R.price j = (2 : ℝ) ^ (j * (R.m + 1) ^ 2) := rfl
  have hM0 : 0 < R.H := hH0
  unfold growthReplacement
  intro w
  have hs12 : w.seed = 1 ∨ w.seed = 2 := by
    rcases w.kind with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hh1 : 1 ≤ w.h := by
    show 1 ≤ R.m + w.seed
    omega
  have hh2 : w.h ≤ R.m + 2 := by
    show R.m + w.seed ≤ R.m + 2
    omega

  have hSlot : ∀ i : Fin w.h, SKSharp.Moving.Majorant R.χ
      (fun z => ∫ ω, w.slotLoss z i ω ∂Path.law R.D)
      (16 * (R.price j * R.A ^ 4 / R.M + R.price j * R.A ^ 4 / R.M) / R.H ^ 2) := by
    intro i
    obtain ⟨hUL, hUV⟩ := hunary (w.u i) (w.active i)
    refine maj_slot hM0 hUV hUL ?_
    filter_upwards [w.domain] with z hz
    exact (hslot w z hz i).2
  have hSum : SKSharp.Moving.Majorant R.χ
      (fun z => ∑ i : Fin w.h, ∫ ω, w.slotLoss z i ω ∂Path.law R.D)
      ((w.h : ℝ) * (16 * (R.price j * R.A ^ 4 / R.M + R.price j * R.A ^ 4 / R.M) / R.H ^ 2)) := by
    have e : ∑ _i : Fin w.h, (16 * (R.price j * R.A ^ 4 / R.M + R.price j * R.A ^ 4 / R.M) / R.H ^ 2)
        = (w.h : ℝ) * (16 * (R.price j * R.A ^ 4 / R.M + R.price j * R.A ^ 4 / R.M) / R.H ^ 2) := by
      simp
    rw [← e]
    exact maj_sum R.χ (fun i z => ∫ ω, w.slotLoss z i ω ∂Path.law R.D)
      (fun _ => 16 * (R.price j * R.A ^ 4 / R.M + R.price j * R.A ^ 4 / R.M) / R.H ^ 2)
      Finset.univ (fun i _ => hSlot i)
  have : IsFiniteMeasure R.χ := R.χfin
  have hc0 : SKSharp.Moving.Majorant R.χ (fun _ => 6 * R.r ^ 20) (6 * R.r ^ 20) :=
    maj_const _ (by positivity) hχ1
  have hScaled := SKSharp.Moving.Majorant.scale hSum
    (a := R.price j * R.L ^ (2 * w.h))
    (mul_nonneg (by rw [hP]; positivity) (pow_nonneg (by linarith) _))
  have hAdd := SKSharp.Moving.Majorant.add hc0 hScaled
  have hK : 6 * R.r ^ 20 + R.price j * R.L ^ (2 * w.h) *
      ((w.h : ℝ) * (16 * (R.price j * R.A ^ 4 / R.M + R.price j * R.A ^ 4 / R.M) / R.H ^ 2))
      ≤ R.r ^ (24/25 : ℝ) := by
    rw [hP, hM, hH, hL, hr]
    exact hn₀ N hN R.A R.m w.h hA16 hshort hm6 hh1 hh2
  have hT := htel w
  refine SKSharp.Moving.Majorant.enlarge (SKSharp.Moving.Majorant.mono hAdd ?_) hK
  filter_upwards [hT] with z hz
  exact hz.2

end SKSharp.Short.Proofs
