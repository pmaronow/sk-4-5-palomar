module
public import SX.Short.Statements.MeanHigh

namespace SKSharp.Short.Proofs

private lemma yg_sum_sdiff (S J : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ S \ J, f j = ∑ j ∈ S, if j ∈ J then 0 else f j := by
  have hS : S \ J = S.filter (fun j => j ∉ J) := by
    ext j
    simp
  rw [hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ J <;> simp [h]

private lemma yg_sum_J (S J : Finset ℕ) (hJ : J ⊆ S) (g : ℕ → ℝ) :
    ∑ j ∈ J, g j = ∑ j ∈ S, if j ∈ J then g j else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hJ]

private lemma yg_two_abs (t x : ℝ) (ht : 0 < t) : 2 * |x| ≤ t + x ^ 2 / t := by
  have h : 2 * |x| - t ≤ x ^ 2 / t := by
    rw [le_div_iff₀ ht]
    nlinarith [sq_abs x, sq_nonneg (t - |x|)]
  linarith

private lemma yg_amgm3 (A x y : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A * x * y ≤ (A ^ 3 + x ^ 3 + y ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hA hx) hy)
    (add_nonneg (add_nonneg (sq_nonneg (A - x)) (sq_nonneg (x - y))) (sq_nonneg (y - A)))]

private lemma yg_pairsq (A x y : ℝ) (hA : 0 ≤ A) :
    2 * (A * x * y) ≤ A * x ^ 2 + A * y ^ 2 := by
  nlinarith [mul_nonneg hA (sq_nonneg (x - y))]

private lemma yg_sqcube (A x : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    A * x ^ 2 ≤ (A ^ 3 + 2 * x ^ 3) / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (A - x)) (by linarith : (0:ℝ) ≤ A + 2 * x)]

private lemma yg_key3 (A x y : ℝ) (px py : Prop) [Decidable px] [Decidable py]
    (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A * x * y ≤ 2 * (A ^ 3 + (if px then 0 else x ^ 3) + (if py then 0 else y ^ 3)) +
      ((if px then 2 * A * x ^ 2 else 0) + (if py then 2 * A * y ^ 2 else 0)) := by
  have P := yg_pairsq A x y hA
  have Qx := yg_sqcube A x hA hx
  have Qy := yg_sqcube A y hA hy
  have T := yg_amgm3 A x y hA hx hy
  have c1 : 0 ≤ A ^ 3 := pow_nonneg hA 3
  have c2 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have c3 : 0 ≤ y ^ 3 := pow_nonneg hy 3
  have c4 : 0 ≤ A * x ^ 2 := mul_nonneg hA (sq_nonneg x)
  have c5 : 0 ≤ A * y ^ 2 := mul_nonneg hA (sq_nonneg y)
  split_ifs <;> linarith

private lemma yg_key4 (A x y z : ℝ) (px py pz : Prop) [Decidable px] [Decidable py]
    [Decidable pz] (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx2 : x ≤ 2) (hy2 : y ≤ 2) (hz2 : z ≤ 2) :
    A * x * y * z ≤
      2 * (A ^ 3 + (if px then 0 else x ^ 3) + (if py then 0 else y ^ 3) +
        (if pz then 0 else z ^ 3)) +
      ((if px then 2 * A * x ^ 2 else 0) + (if py then 2 * A * y ^ 2 else 0) +
        (if pz then 2 * A * z ^ 2 else 0)) := by
  have hxy : 0 ≤ A * x * y := mul_nonneg (mul_nonneg hA hx) hy
  have hxz : 0 ≤ A * x * z := mul_nonneg (mul_nonneg hA hx) hz
  have hyz : 0 ≤ A * y * z := mul_nonneg (mul_nonneg hA hy) hz
  have Ez : A * x * y * z ≤ A * x * y * 2 := mul_le_mul_of_nonneg_left hz2 hxy
  have Ey : A * x * z * y ≤ A * x * z * 2 := mul_le_mul_of_nonneg_left hy2 hxz
  have Ex : A * y * z * x ≤ A * y * z * 2 := mul_le_mul_of_nonneg_left hx2 hyz
  have Pxy := yg_pairsq A x y hA
  have Pxz := yg_pairsq A x z hA
  have Pyz := yg_pairsq A y z hA
  have Qx := yg_sqcube A x hA hx
  have Qy := yg_sqcube A y hA hy
  have Qz := yg_sqcube A z hA hz
  have Txy := yg_amgm3 A x y hA hx hy
  have c1 : 0 ≤ A ^ 3 := pow_nonneg hA 3
  have c2 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have c3 : 0 ≤ y ^ 3 := pow_nonneg hy 3
  have c4 : 0 ≤ z ^ 3 := pow_nonneg hz 3
  have c5 : 0 ≤ A * x ^ 2 := mul_nonneg hA (sq_nonneg x)
  have c6 : 0 ≤ A * y ^ 2 := mul_nonneg hA (sq_nonneg y)
  have c7 : 0 ≤ A * z ^ 2 := mul_nonneg hA (sq_nonneg z)
  split_ifs <;> linarith

public theorem MeanYoung : SKSharp.Mean.YoungStatement := by
  intro a ha J hJ i hi hiJ t ht X hX
  have ha' : 3 ≤ a ∧ a ≤ 4 := Finset.mem_Icc.mp ha
  have hi' : i < a := Finset.mem_range.mp hi
  have hT : ∑ j ∈ J, 2 * |X i| * |X j| ^ 2 ≤ ∑ j ∈ J, (t + X i ^ 2 / t) * X j ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (yg_two_abs t (X i) ht) (sq_nonneg _)
  have hmain : |∏ j ∈ Finset.range a, X j| ≤
      2 * (∑ j ∈ Finset.range a \ J, |X j| ^ 3) + ∑ j ∈ J, 2 * |X i| * |X j| ^ 2 := by
    have e1 : ∑ j ∈ Finset.range a \ J, |X j| ^ 3 =
        ∑ j ∈ Finset.range a, if j ∈ J then 0 else |X j| ^ 3 :=
      yg_sum_sdiff _ _ _
    have e2 : ∑ j ∈ J, 2 * |X i| * |X j| ^ 2 =
        ∑ j ∈ Finset.range a, if j ∈ J then 2 * |X i| * |X j| ^ 2 else 0 :=
      yg_sum_J _ _ hJ _
    rw [e1, e2]
    rcases (by omega : a = 3 ∨ a = 4) with rfl | rfl
    · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key3 |X 0| |X 1| |X 2| (1 ∈ J) (2 ∈ J) (abs_nonneg _) (abs_nonneg _)
          (abs_nonneg _)]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key3 |X 1| |X 0| |X 2| (0 ∈ J) (2 ∈ J) (abs_nonneg _) (abs_nonneg _)
          (abs_nonneg _)]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key3 |X 2| |X 0| |X 1| (0 ∈ J) (1 ∈ J) (abs_nonneg _) (abs_nonneg _)
          (abs_nonneg _)]
    · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key4 |X 0| |X 1| |X 2| |X 3| (1 ∈ J) (2 ∈ J) (3 ∈ J) (abs_nonneg _)
          (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hX 1 (by simp)) (hX 2 (by simp))
          (hX 3 (by simp))]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key4 |X 1| |X 0| |X 2| |X 3| (0 ∈ J) (2 ∈ J) (3 ∈ J) (abs_nonneg _)
          (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hX 0 (by simp)) (hX 2 (by simp))
          (hX 3 (by simp))]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key4 |X 2| |X 0| |X 1| |X 3| (0 ∈ J) (1 ∈ J) (3 ∈ J) (abs_nonneg _)
          (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hX 0 (by simp)) (hX 1 (by simp))
          (hX 3 (by simp))]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul, zero_add, abs_mul, hiJ, ↓reduceIte]
        linarith [yg_key4 |X 3| |X 0| |X 1| |X 2| (0 ∈ J) (1 ∈ J) (2 ∈ J) (abs_nonneg _)
          (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hX 0 (by simp)) (hX 1 (by simp))
          (hX 2 (by simp))]
  linarith [hmain, hT]

end SKSharp.Short.Proofs
