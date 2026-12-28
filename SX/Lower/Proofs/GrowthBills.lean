module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open SKSharp.Low

noncomputable section

private lemma real_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

private lemma two_le_pow_sq {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) :=
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ (k ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ hk)

private lemma pow_sq_mul (G k c : ℕ) :
    ((2 : ℝ) ^ (G * k)) ^ (c * k) = ((2 : ℝ) ^ (k ^ 2)) ^ (c * G) := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

private lemma moment_base (g k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7 ≤ (2 : ℝ) ^ ((g + 21) * k) := by
  have h1 : (k : ℝ) ^ 7 ≤ (2 : ℝ) ^ (7 * k) := by
    calc (k : ℝ) ^ 7 ≤ ((2 : ℝ) ^ k) ^ 7 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (real_le_two_pow k) 7
      _ = (2 : ℝ) ^ (7 * k) := by rw [← pow_mul, mul_comm]
  have hexp : g + 14 + 7 * k ≤ (g + 21) * k := by nlinarith [hk, Nat.zero_le g]
  calc (2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7 = (2 : ℝ) ^ g * 2 ^ 14 * (k : ℝ) ^ 7 := by ring
    _ ≤ (2 : ℝ) ^ g * 2 ^ 14 * (2 : ℝ) ^ (7 * k) := by gcongr
    _ = (2 : ℝ) ^ (g + 14 + 7 * k) := by rw [pow_add, pow_add]
    _ ≤ (2 : ℝ) ^ ((g + 21) * k) := pow_le_pow_right₀ (by norm_num) hexp

private lemma moment_bounds (g k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ((2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7) ^ (4 * k) ∧
    ((2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7) ^ (4 * k) ≤ ((2 : ℝ) ^ (k ^ 2)) ^ (4 * (g + 21)) ∧
    Real.sqrt (((2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7) ^ (4 * k)) ≤
      ((2 : ℝ) ^ (k ^ 2)) ^ (2 * (g + 21)) := by
  have hQ0 : 0 ≤ (2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7 := by positivity
  have hQ := moment_base g k hk
  have hP := pow_le_pow_left₀ hQ0 hQ (4 * k)
  have hS := pow_le_pow_left₀ hQ0 hQ (2 * k)
  have e1 := pow_sq_mul (g + 21) k 4
  have e2 := pow_sq_mul (g + 21) k 2
  have hsq : ((2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7) ^ (4 * k) =
      (((2 : ℝ) ^ g * (4 * (k : ℝ)) ^ 7) ^ (2 * k)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  refine ⟨pow_nonneg hQ0 _, ?_, ?_⟩
  · rw [← e1]
    exact hP
  · rw [hsq, Real.sqrt_sq (pow_nonneg hQ0 _), ← e2]
    exact hS

private lemma beta8_le (β x : ℝ) (hx : 2 ≤ x) :
    β ^ 8 ≤ x ^ ⌈β ^ 8⌉₊ :=
  le_trans (Nat.le_ceil _)
    ((real_le_two_pow _).trans (pow_le_pow_left₀ (by norm_num) hx _))

private lemma radius_facts {n : ℕ} (hn : 2 ≤ n) :
    0 < SKSharp.radius n ∧ SKSharp.radius n ≤ 1 ∧ (n : ℝ) * SKSharp.radius n ^ 5 = 1 := by
  have h5 : SKSharp.radius n ^ 5 = (n : ℝ)⁻¹ := SKSharp.radius_five n
  refine ⟨SKSharp.radius_pos (by omega), SKSharp.radius_le (by omega), ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [h5, mul_inv_cancel₀ hn0]

private lemma charge_eq {D : SKUpper.Trial} {n : ℕ} {r : ℝ} (hN : D.N = n)
    (hNr : (n : ℝ) * r ^ 5 = 1) :
    SKSharp.Heat.Spine.chargeRestOffset D = 16 * r ^ 20 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hNr
    exact zero_ne_one hNr
  have h2 : (2 : ℝ) / (D.N : ℝ) = 2 * r ^ 5 := by
    rw [hN, div_eq_iff hn0]
    linear_combination (-2 : ℝ) * hNr
  show ((2 : ℝ) / (D.N : ℝ)) ^ 4 = 16 * r ^ 20
  rw [h2]
  ring

private lemma old_bound {D : SKUpper.Trial} {n : ℕ} {r w : ℝ} {m : ℕ} (hN : D.N = n)
    (hNr : (n : ℝ) * r ^ 5 = 1) (hr : 0 < r) (hw : r ≤ w) (hm : m ≠ 0)
    (hs : 2 * r ^ 4 ≤ 1) :
    0 ≤ SKSharp.Heat.Spine.oldRestOffset D w m ∧
      SKSharp.Heat.Spine.oldRestOffset D w m ≤ 2 * r ^ 4 := by
  have hNr' : (D.N : ℝ) * r ^ 5 = 1 := by rw [hN]; exact hNr
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by
    rcases Nat.eq_zero_or_pos D.N with h | h
    · rw [h] at hNr'
      simp at hNr'
    · exact_mod_cast h
  have hwpos : 0 < w := lt_of_lt_of_le hr hw
  have hq : 0 ≤ 2 * r ^ 4 := by positivity
  have h1 : (D.N : ℝ) * r ≤ (D.N : ℝ) * w := mul_le_mul_of_nonneg_left hw hNpos.le
  have h2 : 2 * r ^ 4 * ((D.N : ℝ) * r) = 2 := by linear_combination 2 * hNr'
  have h3 : 2 ≤ 2 * r ^ 4 * ((D.N : ℝ) * w) := by
    have := mul_le_mul_of_nonneg_left h1 hq
    linarith
  have hle : 2 / ((D.N : ℝ) * w) ≤ 2 * r ^ 4 := by
    rw [div_le_iff₀ (mul_pos hNpos hwpos)]
    linarith
  have hnn : 0 ≤ 2 / ((D.N : ℝ) * w) :=
    div_nonneg (by norm_num) (mul_nonneg hNpos.le hwpos.le)
  unfold SKSharp.Heat.Spine.oldRestOffset
  simp only [hm, ↓reduceIte]
  refine ⟨pow_nonneg hnn m, ?_⟩
  calc (2 / ((D.N : ℝ) * w)) ^ m ≤ (2 * r ^ 4) ^ m := pow_le_pow_left₀ hnn hle m
    _ ≤ 2 * r ^ 4 := pow_le_of_le_one hq hs hm

private lemma iv4_le {D : SKUpper.Trial} {β x : ℝ} {B0 : ℕ} (hβD : D.β = β)
    (hρ0 : 0 ≤ D.ρ) (hρ1 : D.ρ ≤ 1) (hN : 1 ≤ D.N) (_hx : 2 ≤ x)
    (hβ8 : β ^ 8 ≤ x ^ B0) :
    0 ≤ (SKUpper.incidentVariance D) ^ 4 ∧ (SKUpper.incidentVariance D) ^ 4 ≤ x ^ B0 := by
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have ha : 0 ≤ ((D.N : ℝ) - 1) / (D.N : ℝ) := div_nonneg (by linarith) (by linarith)
  have hq : (1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ)) ≤ 1 := by
    have hb : ((D.N : ℝ) - 1) / (D.N : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [mul_nonneg hρ0 ha]
  have hq0 : 0 ≤ (1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ)) :=
    mul_nonneg (by linarith) ha
  have e : SKUpper.incidentVariance D =
      β ^ 2 * ((1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ))) := by
    unfold SKUpper.incidentVariance SKUpper.oldTime
    rw [hβD]
    ring
  have hiv0 : 0 ≤ SKUpper.incidentVariance D := by
    rw [e]
    exact mul_nonneg (sq_nonneg _) hq0
  have hiv1 : SKUpper.incidentVariance D ≤ β ^ 2 := by
    rw [e]
    nlinarith [sq_nonneg β]
  have h4 : (SKUpper.incidentVariance D) ^ 4 ≤ (β ^ 2) ^ 4 :=
    pow_le_pow_left₀ hiv0 hiv1 4
  refine ⟨pow_nonneg hiv0 4, ?_⟩
  calc (SKUpper.incidentVariance D) ^ 4 ≤ (β ^ 2) ^ 4 := h4
    _ = β ^ 8 := by ring
    _ ≤ x ^ B0 := hβ8

private lemma unweighted_real {x r ν I R c sJ : ℝ} {A B0 G : ℕ}
    (hx : 2 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hR0 : 0 ≤ R) (hR : R ≤ x ^ (B0 + 1))
    (hc0 : 0 ≤ c) (hc : c ≤ 16 * r ^ 3)
    (hsJ0 : 0 ≤ sJ) (hsJ : sJ ≤ x ^ (4 * G + 64) * r ^ 4)
    (hI0 : 0 ≤ I) (hI : I ≤ x ^ A * r ^ 3) :
    R * ((1 + ν) ^ 2 * (1 * sJ + (c * (1 + 1) + 0 * (16 + c))) + 10 * (1 + ν) * I)
      ≤ x ^ (B0 + 4 * G + A + 76) * r ^ 3 := by
  have hx1 : 1 ≤ x := by linarith
  have hr3 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num : (3:ℕ) ≤ 4)
  have hr3n : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  have hxnn : ∀ a : ℕ, 0 ≤ x ^ a := fun a => pow_nonneg (by linarith) a
  have h64 : (64 : ℝ) ≤ x ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
    norm_num at this
    linarith
  have h32 : (32 : ℝ) ≤ x ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
    norm_num at this
    linarith
  have hYY : 1 ≤ x ^ (4 * G + 64) := one_le_pow₀ hx1
  have h1 : sJ ≤ x ^ (4 * G + 64) * r ^ 3 :=
    hsJ.trans (mul_le_mul_of_nonneg_left hr3 (hxnn _))
  have hL0 : 0 ≤ 1 * sJ + (c * (1 + 1) + 0 * (16 + c)) := by
    nlinarith [mul_nonneg hc0 (show (0:ℝ) ≤ 1 + 1 by norm_num)]
  have hL : 1 * sJ + (c * (1 + 1) + 0 * (16 + c)) ≤ x ^ (4 * G + 70) * r ^ 3 := by
    have e : x ^ (4 * G + 70) = x ^ (4 * G + 64) * x ^ 6 := by
      rw [show 4 * G + 70 = (4 * G + 64) + 6 by omega, pow_add]
    have f1 : x ^ (4 * G + 64) * r ^ 3 * 64 ≤ x ^ (4 * G + 64) * r ^ 3 * x ^ 6 :=
      mul_le_mul_of_nonneg_left h64 (mul_nonneg (hxnn _) hr3n)
    have f2 : r ^ 3 ≤ x ^ (4 * G + 64) * r ^ 3 := le_mul_of_one_le_left hr3n hYY
    rw [e]
    linarith [f1, f2, h1, hc]
  have hnu : (1 + ν) ^ 2 ≤ x ^ 2 := by
    have h1' : (1 + ν) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2' : (2 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    linarith
  have hT1 : (1 + ν) ^ 2 * (1 * sJ + (c * (1 + 1) + 0 * (16 + c))) ≤
      x ^ (4 * G + 72) * r ^ 3 := by
    have e : x ^ (4 * G + 72) * r ^ 3 = x ^ 2 * (x ^ (4 * G + 70) * r ^ 3) := by
      rw [show 4 * G + 72 = 2 + (4 * G + 70) by omega, pow_add]
      ring
    rw [e]
    exact mul_le_mul hnu hL hL0 (hxnn 2)
  have hT2 : 10 * (1 + ν) * I ≤ x ^ (A + 5) * r ^ 3 := by
    have hI' : 10 * (1 + ν) * I ≤ 20 * I := by nlinarith
    have hq : 32 * (x ^ A * r ^ 3) ≤ x ^ 5 * (x ^ A * r ^ 3) :=
      mul_le_mul_of_nonneg_right h32 (mul_nonneg (hxnn A) hr3n)
    have e : x ^ (A + 5) * r ^ 3 = x ^ 5 * (x ^ A * r ^ 3) := by
      rw [pow_add]
      ring
    rw [e]
    have hIr : 0 ≤ x ^ A * r ^ 3 := mul_nonneg (hxnn A) hr3n
    linarith [hI', hI, hq]
  set Z : ℝ := x ^ (4 * G + A + 74) * r ^ 3 with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (hxnn _) hr3n
  have hz1 : x ^ (4 * G + 72) * r ^ 3 ≤ Z := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) hr3n
  have hz2 : x ^ (A + 5) * r ^ 3 ≤ Z := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) hr3n
  have hxZ : Z * 2 ≤ Z * x := mul_le_mul_of_nonneg_left hx hZ0
  have hU : (1 + ν) ^ 2 * (1 * sJ + (c * (1 + 1) + 0 * (16 + c))) + 10 * (1 + ν) * I ≤
      x * Z := by
    linarith [hT1, hT2, hz1, hz2, hxZ]
  have hxZ0 : 0 ≤ x * Z := mul_nonneg (by linarith) hZ0
  calc R * ((1 + ν) ^ 2 * (1 * sJ + (c * (1 + 1) + 0 * (16 + c))) + 10 * (1 + ν) * I)
      ≤ R * (x * Z) := mul_le_mul_of_nonneg_left hU hR0
    _ ≤ x ^ (B0 + 1) * (x * Z) := mul_le_mul_of_nonneg_right hR hxZ0
    _ = x ^ (B0 + 4 * G + A + 76) * r ^ 3 := by rw [hZ]; ring

private lemma frame_real {x r ν mass R c o sP sJ P prim sec I : ℝ} {A B0 G : ℕ}
    (hx : 2 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hm0 : 0 ≤ mass) (hm1 : mass ≤ 1)
    (hR0 : 0 ≤ R) (hR : R ≤ x ^ (B0 + 3))
    (hc0 : 0 ≤ c) (hc : c ≤ 16 * r ^ 3)
    (ho0 : 0 ≤ o) (ho : o ≤ 2 * r ^ 4)
    (hsP0 : 0 ≤ sP) (hsP : sP ≤ x ^ (2 * G)) (hP0 : 0 ≤ P) (hP : P ≤ x ^ (4 * G))
    (hsJ0 : 0 ≤ sJ) (hsJ : sJ ≤ x ^ (4 * G + 64) * r ^ 4)
    (hI0 : 0 ≤ I) (hI : I ≤ x ^ A * r ^ 3)
    (hprim : prim ≤ x ^ A) (hsec : sec ≤ r ^ 4) :
    R * ((1 + ν) ^ 2 * (sP * sJ + (c * (1 + P) + o * (16 + c))) * mass
        + 20 * (prim * I + 16 * sec)) ≤ x ^ (B0 + 6 * G + 2 * A + 78) * r ^ 3 := by
  have hx1 : 1 ≤ x := by linarith
  have hr3 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num : (3:ℕ) ≤ 4)
  have hr3n : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  have hr3le : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1
  have hxnn : ∀ a : ℕ, 0 ≤ x ^ a := fun a => pow_nonneg (by linarith) a
  have hY1 : 1 ≤ x ^ (6 * G + 64) := one_le_pow₀ hx1
  have hYP : x ^ (4 * G) ≤ x ^ (6 * G + 64) := pow_le_pow_right₀ hx1 (by omega)
  have hH : (97 : ℝ) ≤ x ^ 7 := by
    have : (2 : ℝ) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hx 7
    norm_num at this
    linarith
  have h512 : (512 : ℝ) ≤ x ^ 9 := by
    have : (2 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
    norm_num at this
    linarith
  have hYr : 0 ≤ x ^ (6 * G + 64) * r ^ 3 := mul_nonneg (hxnn _) hr3n

  have hA1 : sP * sJ ≤ x ^ (6 * G + 64) * r ^ 3 := by
    have e : x ^ (2 * G) * (x ^ (4 * G + 64) * r ^ 4) = x ^ (6 * G + 64) * r ^ 4 := by
      rw [show 6 * G + 64 = 2 * G + (4 * G + 64) by omega, pow_add]
      ring
    calc sP * sJ ≤ x ^ (2 * G) * (x ^ (4 * G + 64) * r ^ 4) :=
          mul_le_mul hsP hsJ hsJ0 (hxnn _)
      _ = x ^ (6 * G + 64) * r ^ 4 := e
      _ ≤ x ^ (6 * G + 64) * r ^ 3 := mul_le_mul_of_nonneg_left hr3 (hxnn _)
  have hA2 : c * (1 + P) ≤ 16 * r ^ 3 * (1 + x ^ (4 * G)) :=
    mul_le_mul hc (by linarith) (by linarith) (mul_nonneg (by norm_num) hr3n)
  have hA3 : o * (16 + c) ≤ 2 * r ^ 4 * 32 :=
    mul_le_mul ho (by linarith) (by linarith) (mul_nonneg (by norm_num) (pow_nonneg hr0 4))
  have hb1 : 16 * r ^ 3 * (1 + x ^ (4 * G)) ≤ 32 * (x ^ (6 * G + 64) * r ^ 3) := by
    have h2Y : 1 + x ^ (4 * G) ≤ 2 * x ^ (6 * G + 64) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2Y (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hr3n)]
  have hb2 : 2 * r ^ 4 * 32 ≤ 64 * (x ^ (6 * G + 64) * r ^ 3) := by
    have : r ^ 3 ≤ x ^ (6 * G + 64) * r ^ 3 := le_mul_of_one_le_left hr3n hY1
    linarith [hr3, this]
  have hb3 : 97 * (x ^ (6 * G + 64) * r ^ 3) ≤ x ^ 7 * (x ^ (6 * G + 64) * r ^ 3) :=
    mul_le_mul_of_nonneg_right hH hYr
  have hL : sP * sJ + (c * (1 + P) + o * (16 + c)) ≤ x ^ (6 * G + 71) * r ^ 3 := by
    have e : x ^ (6 * G + 71) * r ^ 3 = x ^ 7 * (x ^ (6 * G + 64) * r ^ 3) := by
      rw [show 6 * G + 71 = 7 + (6 * G + 64) by omega, pow_add]
      ring
    rw [e]
    linarith [hA1, hA2, hA3, hb1, hb2, hb3]
  have hL0 : 0 ≤ sP * sJ + (c * (1 + P) + o * (16 + c)) := by
    have k1 : 0 ≤ c * (1 + P) := mul_nonneg hc0 (by linarith)
    have k2 : 0 ≤ o * (16 + c) := mul_nonneg ho0 (by linarith)
    have k3 : 0 ≤ sP * sJ := mul_nonneg hsP0 hsJ0
    linarith
  have hnu : (1 + ν) ^ 2 ≤ x ^ 2 := by
    have h1' : (1 + ν) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2' : (2 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    linarith

  have hT1 : (1 + ν) ^ 2 * (sP * sJ + (c * (1 + P) + o * (16 + c))) * mass ≤
      x ^ (6 * G + 73) * r ^ 3 := by
    have e : x ^ (6 * G + 73) * r ^ 3 = x ^ 2 * (x ^ (6 * G + 71) * r ^ 3) := by
      rw [show 6 * G + 73 = 2 + (6 * G + 71) by omega, pow_add]
      ring
    rw [e]
    have step1 : (1 + ν) ^ 2 * (sP * sJ + (c * (1 + P) + o * (16 + c))) ≤
        x ^ 2 * (x ^ (6 * G + 71) * r ^ 3) :=
      mul_le_mul hnu hL hL0 (hxnn 2)
    exact mul_le_mul step1 hm1 hm0 (mul_nonneg (hxnn 2) (mul_nonneg (hxnn _) hr3n)) |>.trans
      (le_of_eq (mul_one _))

  have hT2 : 20 * (prim * I + 16 * sec) ≤ x ^ (2 * A + 9) * r ^ 3 := by
    have hXA : 1 ≤ x ^ A := one_le_pow₀ hx1
    have hXX : 1 ≤ x ^ A * x ^ A := one_le_mul_of_one_le_of_one_le hXA hXA
    have k1 : prim * I ≤ x ^ A * (x ^ A * r ^ 3) :=
      (mul_le_mul_of_nonneg_right hprim hI0).trans (mul_le_mul_of_nonneg_left hI (hxnn A))
    have k2 : 16 * sec ≤ 16 * r ^ 3 := by linarith
    have k3 : r ^ 3 ≤ x ^ A * x ^ A * r ^ 3 := le_mul_of_one_le_left hr3n hXX
    have hXXr : 0 ≤ x ^ A * x ^ A * r ^ 3 := mul_nonneg (mul_nonneg (hxnn _) (hxnn _)) hr3n
    have k4 : x ^ A * x ^ A * r ^ 3 * 512 ≤ x ^ A * x ^ A * r ^ 3 * x ^ 9 :=
      mul_le_mul_of_nonneg_left h512 hXXr
    have e : x ^ (2 * A + 9) * r ^ 3 = x ^ A * x ^ A * r ^ 3 * x ^ 9 := by
      rw [show 2 * A + 9 = A + A + 9 by omega, pow_add, pow_add]
      ring
    rw [e]
    linarith [k1, k2, k3, k4, hXXr]

  set Z : ℝ := x ^ (6 * G + 2 * A + 74) * r ^ 3 with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (hxnn _) hr3n
  have hz1 : x ^ (6 * G + 73) * r ^ 3 ≤ Z := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) hr3n
  have hz2 : x ^ (2 * A + 9) * r ^ 3 ≤ Z := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) hr3n
  have hxZ : Z * 2 ≤ Z * x := mul_le_mul_of_nonneg_left hx hZ0
  have hBr : (1 + ν) ^ 2 * (sP * sJ + (c * (1 + P) + o * (16 + c))) * mass +
      20 * (prim * I + 16 * sec) ≤ x * Z := by
    linarith [hT1, hT2, hz1, hz2, hxZ]
  have hxZ0 : 0 ≤ x * Z := mul_nonneg (by linarith) hZ0
  calc R * ((1 + ν) ^ 2 * (sP * sJ + (c * (1 + P) + o * (16 + c))) * mass +
          20 * (prim * I + 16 * sec))
      ≤ R * (x * Z) := mul_le_mul_of_nonneg_left hBr hR0
    _ ≤ x ^ (B0 + 3) * (x * Z) := mul_le_mul_of_nonneg_right hR hxZ0
    _ = x ^ (B0 + 6 * G + 2 * A + 78) * r ^ 3 := by rw [hZ]; ring

public theorem GrowthBills : SKSharp.Low.GrowthBillsStatement := by
  intro P g A
  refine ⟨⌈P.β ^ 8⌉₊ + 6 * (g + 21) + 2 * A + 80, fun X hGeo hBud => ?_⟩
  unfold SKSharp.Low.Sample.GrowthBills
  obtain ⟨hr0, hr1, hNr0⟩ := radius_facts X.hn
  have hr : X.r = SKSharp.radius X.n := rfl
  have hrpos : 0 < X.r := by rw [hr]; exact hr0
  have hrle : X.r ≤ 1 := by rw [hr]; exact hr1
  have hNr : (X.n : ℝ) * X.r ^ 5 = 1 := by rw [hr]; exact hNr0
  have hsmall : 2 * X.r ^ 4 ≤ 1 := hBud.small
  have hN1 : 1 ≤ X.D.N := by
    have h1 := X.hn
    have h2 := X.hN
    omega
  have hρ0 : 0 ≤ X.D.ρ := X.ht.1.le
  have hρ1 : X.D.ρ ≤ 1 := X.ht.2.le
  have hν0 : 0 ≤ (SKUpper.freeMeasure X.D).real Set.univ := MeasureTheory.measureReal_nonneg
  have hν1 : (SKUpper.freeMeasure X.D).real Set.univ ≤ 1 :=
    SKSharp.Heat.Spine.freeReal_mass X.D le_rfl
  have hm0 : 0 ≤ X.χ.real Set.univ := MeasureTheory.measureReal_nonneg
  have hm1 : X.χ.real Set.univ ≤ 1 := hGeo.mass_le
  have hI0 : 0 ≤ ∫ q, SKSharp.Heat.Spine.fourthReplica X.D q ∂(SKUpper.freeMeasure X.D) := by
    apply MeasureTheory.integral_nonneg
    intro q
    unfold SKSharp.Heat.Spine.fourthReplica
    exact MeasureTheory.integral_nonneg fun z => by positivity
  have hI : ∫ q, SKSharp.Heat.Spine.fourthReplica X.D q ∂(SKUpper.freeMeasure X.D) ≤
      (2 : ℝ) ^ A * X.r ^ 3 := hBud.fourth
  intro s hs
  have hk : 1 ≤ SKSharp.Low.depth s + 1 := by omega
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ ((SKSharp.Low.depth s + 1) ^ 2) := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by rw [hxdef]; exact two_le_pow_sq hk
  have hx1 : 1 ≤ x := by linarith
  have hprice : ∀ C : ℕ, SKSharp.Sides.price (SKSharp.Low.depth s) C = x ^ C := by
    intro C
    unfold SKSharp.Sides.price
    rw [hxdef, ← pow_mul]
    congr 1
    ring
  have hord : SKSharp.Low.growthOrder s = 2 * (SKSharp.Low.depth s + 1) := rfl
  have hβ8 : P.β ^ 8 ≤ x ^ ⌈P.β ^ 8⌉₊ := beta8_le P.β x hx2
  have hiv := iv4_le (B0 := ⌈P.β ^ 8⌉₊) X.hβ hρ0 hρ1 hN1 hx2 hβ8

  have hPeq : SKSharp.Low.growthMoment g s =
      ((2 : ℝ) ^ g * (4 * ((SKSharp.Low.depth s + 1 : ℕ) : ℝ)) ^ 7) ^ (4 * (SKSharp.Low.depth s + 1)) := by
    simp only [SKSharp.Low.growthMoment, SKSharp.Low.growthOrder]
    rw [show ((2 * (2 * (SKSharp.Low.depth s + 1)) : ℕ) : ℝ) =
        4 * ((SKSharp.Low.depth s + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [show 2 * (2 * (SKSharp.Low.depth s + 1)) = 4 * (SKSharp.Low.depth s + 1) by ring]
  have hMB := moment_bounds g (SKSharp.Low.depth s + 1) hk
  have hP0 : 0 ≤ SKSharp.Low.growthMoment g s := by rw [hPeq]; exact hMB.1
  have hPle : SKSharp.Low.growthMoment g s ≤ x ^ (4 * (g + 21)) := by
    rw [hPeq, hxdef]; exact hMB.2.1
  have hsP : Real.sqrt (SKSharp.Low.growthMoment g s) ≤ x ^ (2 * (g + 21)) := by
    rw [hPeq, hxdef]; exact hMB.2.2
  have hsP0 : 0 ≤ Real.sqrt (SKSharp.Low.growthMoment g s) := Real.sqrt_nonneg _

  have hsJeq : Real.sqrt (X.growthEighth g s) =
      ((2 : ℝ) ^ g * 8 ^ 7 * (X.r * x ^ 16)) ^ 4 := by
    have hJsq : X.growthEighth g s = (((2 : ℝ) ^ g * 8 ^ 7 * (X.r * x ^ 16)) ^ 4) ^ 2 := by
      unfold SKSharp.Low.Sample.growthEighth
      rw [hprice 16]
      ring
    have hT0 : 0 ≤ (2 : ℝ) ^ g * 8 ^ 7 * (X.r * x ^ 16) :=
      mul_nonneg (by positivity) (mul_nonneg hrpos.le (pow_nonneg (by linarith) 16))
    rw [hJsq]
    exact Real.sqrt_sq (pow_nonneg hT0 4)
  have hsJ0 : 0 ≤ Real.sqrt (X.growthEighth g s) := Real.sqrt_nonneg _
  have hbase : (2 : ℝ) ^ g * 8 ^ 7 ≤ x ^ (g + 21) := by
    have e : (2 : ℝ) ^ g * 8 ^ 7 = 2 ^ (g + 21) := by rw [pow_add]; ring
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) hx2 _
  have hsJ : Real.sqrt (X.growthEighth g s) ≤ x ^ (4 * (g + 21) + 64) * X.r ^ 4 := by
    rw [hsJeq]
    have e : x ^ (4 * (g + 21) + 64) * X.r ^ 4 = (x ^ (g + 21)) ^ 4 * x ^ 64 * X.r ^ 4 := by
      ring
    rw [e]
    calc ((2 : ℝ) ^ g * 8 ^ 7 * (X.r * x ^ 16)) ^ 4
        = ((2 : ℝ) ^ g * 8 ^ 7) ^ 4 * X.r ^ 4 * x ^ 64 := by ring
      _ ≤ (x ^ (g + 21)) ^ 4 * X.r ^ 4 * x ^ 64 := by gcongr
      _ = (x ^ (g + 21)) ^ 4 * x ^ 64 * X.r ^ 4 := by ring

  have hc := charge_eq (D := X.D) (r := X.r) X.hN hNr
  have hc0 : 0 ≤ SKSharp.Heat.Spine.chargeRestOffset X.D := by rw [hc]; positivity
  have hcle : SKSharp.Heat.Spine.chargeRestOffset X.D ≤ 16 * X.r ^ 3 := by
    rw [hc]
    have : X.r ^ 20 ≤ X.r ^ 3 := pow_le_pow_of_le_one hrpos.le hrle (by norm_num : (3:ℕ) ≤ 20)
    linarith
  have hR0 : 0 ≤ SKSharp.Heat.Spine.restMultiplier X.D 0 := by
    unfold SKSharp.Heat.Spine.restMultiplier
    exact mul_nonneg (by positivity) hiv.1
  have hR : SKSharp.Heat.Spine.restMultiplier X.D 0 ≤ x ^ (⌈P.β ^ 8⌉₊ + 1) := by
    unfold SKSharp.Heat.Spine.restMultiplier
    calc (2 : ℝ) ^ (0 + 1) * (SKUpper.incidentVariance X.D) ^ 4
        ≤ x * x ^ ⌈P.β ^ 8⌉₊ := mul_le_mul (by norm_num; linarith) hiv.2 hiv.1 (by linarith)
      _ = x ^ (⌈P.β ^ 8⌉₊ + 1) := by ring
  have hIx : ∫ q, SKSharp.Heat.Spine.fourthReplica X.D q ∂(SKUpper.freeMeasure X.D) ≤
      x ^ A * X.r ^ 3 :=
    hI.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx2 A)
      (pow_nonneg hrpos.le 3))
  have hmono1 : x ^ (⌈P.β ^ 8⌉₊ + 4 * (g + 21) + A + 76) * X.r ^ 3 ≤
      x ^ (⌈P.β ^ 8⌉₊ + 6 * (g + 21) + 2 * A + 80) * X.r ^ 3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) (pow_nonneg hrpos.le 3)
  have hmono2 : x ^ (⌈P.β ^ 8⌉₊ + 6 * (g + 21) + 2 * A + 78) * X.r ^ 3 ≤
      x ^ (⌈P.β ^ 8⌉₊ + 6 * (g + 21) + 2 * A + 80) * X.r ^ 3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by omega)) (pow_nonneg hrpos.le 3)
  refine ⟨?_, ?_⟩
  ·
    rw [hprice]
    have ho0 : SKSharp.Heat.Spine.oldRestOffset X.D 1 0 = 0 := by
      unfold SKSharp.Heat.Spine.oldRestOffset
      simp
    simp only [SKSharp.Heat.Spine.unweightedPaid, SKSharp.Heat.Spine.localBirthBudget,
      SKSharp.Heat.Spine.weightRestError]
    rw [Real.sqrt_one, ho0]
    have key := unweighted_real (x := x) (r := X.r)
      (ν := (SKUpper.freeMeasure X.D).real Set.univ)
      (I := ∫ q, SKSharp.Heat.Spine.fourthReplica X.D q ∂(SKUpper.freeMeasure X.D))
      (R := SKSharp.Heat.Spine.restMultiplier X.D 0)
      (c := SKSharp.Heat.Spine.chargeRestOffset X.D)
      (sJ := Real.sqrt (X.growthEighth g s)) (A := A) (B0 := ⌈P.β ^ 8⌉₊) (G := g + 21)
      hx2 hrpos.le hrle hν0 hν1 hR0 hR hc0 hcle hsJ0 hsJ hI0 hIx
    exact le_trans (le_of_eq (by ring)) (key.trans hmono1)
  ·
    intro B hB i
    have hm2 : (B i).j + 1 = 2 * (SKSharp.Low.depth s + 1) := (hB.order i).trans hord
    have hne : (B i).j + 1 ≠ 0 := by omega
    have ho := old_bound (D := X.D) (n := X.n) (r := X.r) (w := (B i).w) (m := (B i).j + 1)
      X.hN hNr hrpos (hB.lower i) hne hsmall
    have hRf0 : 0 ≤ SKSharp.Heat.Spine.restMultiplier X.D ((B i).j + 1) := by
      unfold SKSharp.Heat.Spine.restMultiplier
      exact mul_nonneg (by positivity) hiv.1
    have hRf : SKSharp.Heat.Spine.restMultiplier X.D ((B i).j + 1) ≤ x ^ (⌈P.β ^ 8⌉₊ + 3) := by
      unfold SKSharp.Heat.Spine.restMultiplier
      rw [hm2]
      have h2pow : (2 : ℝ) ^ (2 * (SKSharp.Low.depth s + 1) + 1) ≤ x ^ 3 := by
        rw [hxdef, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      calc (2 : ℝ) ^ (2 * (SKSharp.Low.depth s + 1) + 1) * (SKUpper.incidentVariance X.D) ^ 4
          ≤ x ^ 3 * x ^ ⌈P.β ^ 8⌉₊ :=
            mul_le_mul h2pow hiv.2 hiv.1 (pow_nonneg (by linarith) 3)
        _ = x ^ (⌈P.β ^ 8⌉₊ + 3) := by ring
    have hprim := hB.primary i
    rw [hprice A] at hprim
    have hsec := hB.secondary i
    have key := frame_real (x := x) (r := X.r)
      (ν := (SKUpper.freeMeasure X.D).real Set.univ) (mass := X.χ.real Set.univ)
      (R := SKSharp.Heat.Spine.restMultiplier X.D ((B i).j + 1))
      (c := SKSharp.Heat.Spine.chargeRestOffset X.D)
      (o := SKSharp.Heat.Spine.oldRestOffset X.D (B i).w ((B i).j + 1))
      (sP := Real.sqrt (SKSharp.Low.growthMoment g s))
      (sJ := Real.sqrt (X.growthEighth g s))
      (P := SKSharp.Low.growthMoment g s)
      (prim := SKSharp.Moving.primary (B i) (SKSharp.BudgetScale.threshold X.n))
      (sec := SKSharp.Moving.secondary (B i) (SKSharp.BudgetScale.threshold X.n))
      (I := ∫ q, SKSharp.Heat.Spine.fourthReplica X.D q ∂(SKUpper.freeMeasure X.D))
      (A := A) (B0 := ⌈P.β ^ 8⌉₊) (G := g + 21)
      hx2 hrpos.le hrle hν0 hν1 hm0 hm1 hRf0 hRf hc0 hcle ho.1 ho.2
      hsP0 hsP hP0 hPle (Real.sqrt_nonneg _) hsJ hI0 hIx hprim hsec
    simp only [SKSharp.Heat.Sites.frameBill, SKSharp.Heat.Spine.localBirthBudget,
      SKSharp.Heat.Spine.weightRestError]
    rw [hprice]
    exact le_trans (le_of_eq (by ring)) (key.trans hmono2)

end

end SKSharp.Lower.Proofs
