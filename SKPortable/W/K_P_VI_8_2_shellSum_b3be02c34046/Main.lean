module
public import SKPortable.Ledger

@[expose] public section

noncomputable section

open scoped BigOperators

namespace SKPortable

private lemma shellLeft_lt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {j : ℕ} (hj : j ∈ doublingNodes a b) : doublingLeft a j < b := by
  let x : ℝ := Real.logb 2 (b / a)
  let n : ℕ := ⌈x⌉₊
  have hjn : j < n := by simpa [doublingNodes, doublingCount, x, n] using hj
  have hn : 0 < n := by omega
  have hceil := (Nat.ceil_eq_iff (Nat.ne_of_gt hn)).mp (show ⌈x⌉₊ = n from rfl)
  have hjle : j ≤ n - 1 := by omega
  have hjx : (j : ℝ) < x := by
    exact lt_of_le_of_lt (by exact_mod_cast hjle) hceil.1
  have hp : (2 : ℝ) ^ (j : ℝ) < (2 : ℝ) ^ x :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hjx
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  calc
    doublingLeft a j = (2 : ℝ) ^ (j : ℝ) * a := by
      simp [doublingLeft, Real.rpow_natCast]
    _ < (2 : ℝ) ^ x * a := mul_lt_mul_of_pos_right hp ha
    _ = b := by
      dsimp [x]
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      field_simp

private lemma shellLeft_pos {a : ℝ} (ha : 0 < a) (j : ℕ) :
    0 < doublingLeft a j := by
  simp only [doublingLeft]
  positivity

private lemma shellWidth_le_left (a b : ℝ) (j : ℕ) :
    doublingRight a b j - doublingLeft a j ≤ doublingLeft a j := by
  have hnext : doublingLeft a (j + 1) = 2 * doublingLeft a j := by
    simp [doublingLeft, pow_succ]
    ring
  unfold doublingRight
  rw [hnext]
  have hm : min (2 * doublingLeft a j) b ≤ 2 * doublingLeft a j := min_le_left _ _
  linarith

private lemma shellDyadicPowSum {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 < r) :
    (∑ j ∈ doublingNodes a b, (doublingLeft a j) ^ r) ≤
      b ^ r / (1 - (2 : ℝ) ^ (-r)) := by
  let n := doublingCount a b
  let q : ℝ := (2 : ℝ) ^ (-r)
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hqpos : 0 < q := by positivity
  have hqone : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqden : 0 < 1 - q := sub_pos.mpr hqone
  have hrev : ∀ j ∈ Finset.range n,
      (doublingLeft a j) ^ r ≤ b ^ r * q ^ (n - 1 - j) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hnpos : 0 < n := by omega
    have hnm1 : n - 1 < n := by omega
    have hleft : doublingLeft a (n - 1) < b := by
      apply shellLeft_lt ha hab
      simpa [doublingNodes, n] using (Finset.mem_range.mpr hnm1)
    have hmul : doublingLeft a j * (2 : ℝ) ^ (n - 1 - j) = doublingLeft a (n - 1) := by
      simp only [doublingLeft]
      calc
        (2 : ℝ) ^ j * a * (2 : ℝ) ^ (n - 1 - j) =
            (2 : ℝ) ^ j * (2 : ℝ) ^ (n - 1 - j) * a := by ring
        _ = (2 : ℝ) ^ (j + (n - 1 - j)) * a := by rw [← pow_add]
        _ = (2 : ℝ) ^ (n - 1) * a := by congr 2; omega
    have hpow :
        (doublingLeft a j) ^ r * ((2 : ℝ) ^ (n - 1 - j)) ^ r < b ^ r := by
      have hp := Real.rpow_lt_rpow (shellLeft_pos ha (n - 1)).le hleft hr
      rw [← hmul] at hp
      have hpowpos : 0 < (2 : ℝ) ^ (n - 1 - j) := pow_pos (by norm_num) _
      simpa only [Real.mul_rpow (shellLeft_pos ha j).le hpowpos.le] using hp
    have hid : ((2 : ℝ) ^ (n - 1 - j)) ^ r * q ^ (n - 1 - j) = 1 := by
      dsimp [q]
      have hpowNat (k : ℕ) : ((2 : ℝ) ^ k) ^ r * ((2 : ℝ) ^ (-r)) ^ k = 1 := by
        have hk : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        have hk' : ((2 : ℝ) ^ (-r)) ^ k = ((2 : ℝ) ^ (-r)) ^ (k : ℝ) :=
          (Real.rpow_natCast _ _).symm
        rw [hk, hk', ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        rw [← Real.rpow_add (by norm_num)]
        have : (k : ℝ) * r + (-r) * (k : ℝ) = 0 := by ring
        rw [this, Real.rpow_zero]
      exact hpowNat _
    have hfactorpos : 0 < q ^ (n - 1 - j) := pow_pos hqpos _
    have hmul' := mul_lt_mul_of_pos_right hpow hfactorpos
    rw [mul_assoc, hid, mul_one] at hmul'
    exact le_of_lt hmul'
  have hsum := Finset.sum_le_sum hrev
  have hreflect :
      (∑ j ∈ Finset.range n, b ^ r * q ^ (n - 1 - j)) =
        b ^ r * ∑ j ∈ Finset.range n, q ^ j := by
    calc
      (∑ j ∈ Finset.range n, b ^ r * q ^ (n - 1 - j)) =
          ∑ j ∈ Finset.range n, b ^ r * q ^ j := by
            rw [← Finset.sum_range_reflect (fun j : ℕ => b ^ r * q ^ j) n]
      _ = b ^ r * ∑ j ∈ Finset.range n, q ^ j := by rw [Finset.mul_sum]
  have hgeom : (∑ j ∈ Finset.range n, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hqone) n]
    have hqn : 0 ≤ q ^ n := pow_nonneg hqpos.le n
    have hden : 0 < 1 - q := hqden
    have hform : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      rw [show q ^ n - 1 = -(1 - q ^ n) by ring,
        show q - 1 = -(1 - q) by ring, neg_div_neg_eq]
    rw [hform]
    rw [← one_div]
    apply (div_le_div_iff₀ hden hden).2
    simpa using mul_le_mul_of_nonneg_right (show 1 - q ^ n ≤ 1 by linarith) hden.le
  have hmain :
      (∑ j ∈ Finset.range n, (doublingLeft a j) ^ r) ≤ b ^ r * (1 - q)⁻¹ := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, b ^ r * q ^ (n - 1 - j) := hsum
      _ = b ^ r * ∑ j ∈ Finset.range n, q ^ j := hreflect
      _ ≤ b ^ r * (1 - q)⁻¹ := by
        exact mul_le_mul_of_nonneg_left hgeom (by positivity [hbpos])
  simpa [doublingNodes, n, q, div_eq_mul_inv] using hmain

private lemma shellOneSum {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ j ∈ doublingNodes a b, doublingLeft a j) ≤ 2 * b := by
  have h := shellDyadicPowSum ha hab (r := 1) (by norm_num)
  have hden : (1 : ℝ) - (2 : ℝ) ^ (-(1 : ℝ)) = (1 : ℝ) / 2 := by
    norm_num [Real.rpow_neg, Real.rpow_one]
  rw [Real.rpow_one, hden] at h
  norm_num at h ⊢
  nlinarith

public theorem W.K_P_VI_8_2_shellSum_b3be02c34046.main :
    ShellAllowanceSumStatement := by
  intro a b thermal padding cubic young ha hab hthermal hpadding hcubic hyoung
  dsimp only
  let term : ℝ → ℝ := fun t =>
    thermal / t + padding + cubic * t ^ (-(2 / 3 : ℝ)) + young * t ^ (-(10 / 13 : ℝ))
  have hpoint {j : ℕ} (hj : j ∈ doublingNodes a b) :
      (doublingRight a b j - doublingLeft a j) * term (doublingLeft a j) ≤
        thermal + padding * doublingLeft a j +
          cubic * (doublingLeft a j) ^ (1 / 3 : ℝ) +
          young * (doublingLeft a j) ^ (3 / 13 : ℝ) := by
    let t := doublingLeft a j
    let d := doublingRight a b j - t
    have ht : 0 < t := by dsimp [t]; exact shellLeft_pos ha j
    have hd : d ≤ t := by dsimp [d, t]; exact shellWidth_le_left a b j
    have ht1 : 0 < t ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos ht _
    have ht2 : 0 < t ^ (-(10 / 13 : ℝ)) := Real.rpow_pos_of_pos ht _
    have hthermal' : d * (thermal / t) ≤ thermal := by
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr ht.le)
      have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      calc
        d * (thermal * t⁻¹) = thermal * (d * t⁻¹) := by ring
        _ ≤ thermal * (t * t⁻¹) := by gcongr
        _ = thermal := by rw [htinv, mul_one]
    have hpad' : d * padding ≤ t * padding := mul_le_mul_of_nonneg_right hd hpadding
    have hcubic' : d * (cubic * t ^ (-(2 / 3 : ℝ))) ≤ cubic * t ^ (1 / 3 : ℝ) := by
      calc
        d * (cubic * t ^ (-(2 / 3 : ℝ))) ≤ t * (cubic * t ^ (-(2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right hd (mul_nonneg hcubic ht1.le)
        _ = cubic * t ^ (1 / 3 : ℝ) := by
          calc
            t * (cubic * t ^ (-(2 / 3 : ℝ))) =
                cubic * (t ^ (1 : ℝ) * t ^ (-(2 / 3 : ℝ))) := by
                  rw [Real.rpow_one]
                  ring
            _ = cubic * t ^ (1 + (-(2 / 3 : ℝ))) := by rw [← Real.rpow_add ht]
            _ = cubic * t ^ (1 / 3 : ℝ) := by congr 2; norm_num
    have hyoung' : d * (young * t ^ (-(10 / 13 : ℝ))) ≤ young * t ^ (3 / 13 : ℝ) := by
      calc
        d * (young * t ^ (-(10 / 13 : ℝ))) ≤ t * (young * t ^ (-(10 / 13 : ℝ))) :=
          mul_le_mul_of_nonneg_right hd (mul_nonneg hyoung ht2.le)
        _ = young * t ^ (3 / 13 : ℝ) := by
          calc
            t * (young * t ^ (-(10 / 13 : ℝ))) =
                young * (t ^ (1 : ℝ) * t ^ (-(10 / 13 : ℝ))) := by
                  rw [Real.rpow_one]
                  ring
            _ = young * t ^ (1 + (-(10 / 13 : ℝ))) := by rw [← Real.rpow_add ht]
            _ = young * t ^ (3 / 13 : ℝ) := by congr 2; norm_num
    dsimp [term, t, d]
    calc
      _ = (doublingRight a b j - doublingLeft a j) * (thermal / doublingLeft a j) +
          (doublingRight a b j - doublingLeft a j) * padding +
          (doublingRight a b j - doublingLeft a j) *
            (cubic * (doublingLeft a j) ^ (-(2 / 3 : ℝ))) +
          (doublingRight a b j - doublingLeft a j) *
            (young * (doublingLeft a j) ^ (-(10 / 13 : ℝ))) := by ring
      _ ≤ thermal + padding * doublingLeft a j +
          cubic * (doublingLeft a j) ^ (1 / 3 : ℝ) +
          young * (doublingLeft a j) ^ (3 / 13 : ℝ) := by
        have hc := hcubic'
        have hy := hyoung'
        have hp := hpad'
        have hth := hthermal'
        dsimp [t, d] at hc hy hp hth
        linarith
  have hsum := Finset.sum_le_sum (s := doublingNodes a b) (fun j hj => hpoint hj)
  have hpad := shellOneSum ha hab
  have hcub := shellDyadicPowSum ha hab (r := (1 / 3 : ℝ)) (by norm_num)
  have hyng := shellDyadicPowSum ha hab (r := (3 / 13 : ℝ)) (by norm_num)
  calc
    (∑ j ∈ doublingNodes a b,
        (doublingRight a b j - doublingLeft a j) * term (doublingLeft a j)) ≤
      ∑ j ∈ doublingNodes a b,
        (thermal + padding * doublingLeft a j +
          cubic * (doublingLeft a j) ^ (1 / 3 : ℝ) +
          young * (doublingLeft a j) ^ (3 / 13 : ℝ)) := hsum
    _ = (doublingCount a b : ℝ) * thermal +
        padding * ∑ j ∈ doublingNodes a b, doublingLeft a j +
        cubic * ∑ j ∈ doublingNodes a b, (doublingLeft a j) ^ (1 / 3 : ℝ) +
        young * ∑ j ∈ doublingNodes a b, (doublingLeft a j) ^ (3 / 13 : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, doublingNodes]
    _ ≤ (doublingCount a b : ℝ) * thermal + 2 * padding * b +
        cubic * b ^ (1 / 3 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
        young * b ^ (3 / 13 : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 13 : ℝ))) := by
      have hpad' : padding * (∑ j ∈ doublingNodes a b, doublingLeft a j) ≤ padding * (2 * b) :=
        mul_le_mul_of_nonneg_left hpad hpadding
      have hcub' : cubic * (∑ j ∈ doublingNodes a b, (doublingLeft a j) ^ (1 / 3 : ℝ)) ≤
          cubic * (b ^ (1 / 3 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcub hcubic
      have hyng' : young * (∑ j ∈ doublingNodes a b, (doublingLeft a j) ^ (3 / 13 : ℝ)) ≤
          young * (b ^ (3 / 13 : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 13 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hyng hyoung
      calc
        _ ≤ (doublingCount a b : ℝ) * thermal + padding * (2 * b) +
            cubic * (b ^ (1 / 3 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))) +
            young * (b ^ (3 / 13 : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 13 : ℝ)))) := by
              gcongr
        _ = (doublingCount a b : ℝ) * thermal + 2 * padding * b +
            cubic * b ^ (1 / 3 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
            young * b ^ (3 / 13 : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 13 : ℝ))) := by ring

end SKPortable
