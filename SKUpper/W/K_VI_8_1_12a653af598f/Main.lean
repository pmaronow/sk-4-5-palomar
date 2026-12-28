module
public import SKUpper.Statements.VI.TimeSumPowers

open scoped BigOperators

private lemma geometric_rpow_sum_bound (p : ℝ) (hp : 0 < p) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((2:ℝ)^(-p))^j) ≤
      1 / (1 - (2:ℝ)^(-p)) := by
  let q := (2:ℝ)^(-p)
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-p)
  have hbase : 1 < (2:ℝ)^p := Real.one_lt_rpow (by norm_num) hp
  have hq : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
    exact inv_lt_one_iff₀.mpr (Or.inr hbase)
  have hsum : (∑ j ∈ Finset.range n, q^j) =
      (1 - q^n) / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt hq)]
    field_simp [show q - 1 ≠ 0 by linarith,
      show 1 - q ≠ 0 by linarith]
    ring
  have hden : 0 < 1-q := sub_pos.mpr hq
  have hpow : 0 ≤ q^n := pow_nonneg (le_of_lt hqpos) n
  rw [show (∑ j ∈ Finset.range n, ((2:ℝ)^(-p))^j) =
      ∑ j ∈ Finset.range n, q^j by simp [q], hsum]
  exact (div_le_div_iff₀ hden hden).2 (by nlinarith)

private lemma halves_sum_bound (n : ℕ) :
    (∑ j ∈ Finset.range n, ((1/2:ℝ)^j)) ≤ 2 := by
  have hq : (1/2:ℝ) < 1 := by norm_num
  have hsum : (∑ j ∈ Finset.range n, ((1/2:ℝ)^j)) =
      (1 - (1/2:ℝ)^n) / (1 - (1/2:ℝ)) := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    field_simp
    ring
  have hpow : 0 ≤ (1/2:ℝ)^n := pow_nonneg (by norm_num) n
  have hden : 0 < 1-(1/2:ℝ) := by norm_num
  rw [hsum, div_le_iff₀ hden]
  norm_num at hden ⊢

private lemma doublingNodes_eq_range (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    SKUpper.doublingNodes a b =
      Finset.range ⌈Real.logb 2 (b / a)⌉₊ := by
  classical
  let x := Real.logb 2 (b / a)
  have hq : 0 < b / a := div_pos (lt_of_lt_of_le ha hab) ha
  have hpow (j : ℕ) :
      (2:ℝ)^j * a < b ↔ (j : ℝ) < x := by
    have hlog := not_congr
      (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2:ℝ)) hq
        (y := (j : ℝ)))
    have hlog' : (2:ℝ)^j < b/a ↔ (j:ℝ) < x := by
      simpa only [not_le, Real.rpow_natCast] using hlog.symm
    rw [← lt_div_iff₀ ha]
    simpa [x] using hlog'
  ext j
  simp only [SKUpper.doublingNodes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hactive⟩
    exact (Nat.lt_ceil).2 ((hpow j).1 hactive)
  · intro hj
    refine ⟨by omega, (hpow j).2 ((Nat.lt_ceil).1 hj)⟩

public theorem SKUpper.individualAllowanceSumExactDoublingSteps_of_deps :
    SKUpper.IndividualAllowanceSumExactDoublingStepsStatement := by
  intro a b ha hab
  have hnodes := doublingNodes_eq_range a b ha hab
  constructor
  · intro j hj
    have hactive : (2:ℝ)^j * a < b :=
      (Finset.mem_filter.mp hj).2
    have hp : 0 < (2:ℝ)^j := pow_pos (by norm_num) j
    have hpge : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hpow : (2:ℝ)^(j+1) = (2:ℝ)^j * 2 := by rw [pow_succ]
    change a ≤ (2:ℝ)^j*a ∧
      ((2:ℝ)^j*a < min ((2:ℝ)^(j+1)*a) b ∧
        (min ((2:ℝ)^(j+1)*a) b ≤ b ∧
          min ((2:ℝ)^(j+1)*a) b - (2:ℝ)^j*a ≤ (2:ℝ)^j*a))
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hpge) ha.le]
    · constructor
      · rw [lt_min_iff]
        constructor
        · rw [hpow]
          nlinarith [mul_pos hp ha]
        · exact hactive
      · constructor
        · exact min_le_right _ _
        · calc
            min ((2:ℝ)^(j+1)*a) b - (2:ℝ)^j*a ≤
                (2:ℝ)^(j+1)*a - (2:ℝ)^j*a :=
              sub_le_sub_right (min_le_left _ _) _
            _ = (2:ℝ)^j*a := by rw [hpow]; ring
  · refine ⟨?_, ?_⟩
    · have hq : 0 < b/a := div_pos (lt_of_lt_of_le ha hab) ha
      have hab' : (1:ℝ)*a ≤ b := by simpa using hab
      have hqle : 1 ≤ b/a := (le_div_iff₀ ha).2 hab'
      have hx : 0 ≤ Real.logb 2 (b/a) :=
        Real.logb_nonneg (by norm_num) hqle
      rw [hnodes]
      simp only [Finset.card_range]
      nlinarith [Nat.ceil_lt_add_one hx]
    · refine ⟨?_, ?_⟩
      · intro g
        let n := ⌈Real.logb 2 (b/a)⌉₊
        let F : ℕ → ℝ := fun k => g (min ((2:ℝ)^k*a) b)
        have hq : 0 < b/a := div_pos (lt_of_lt_of_le ha hab) ha
        have hratio : b/a ≤ (2:ℝ)^n := by
          have h := (Real.logb_le_iff_le_rpow (by norm_num) hq).1
            (Nat.le_ceil (Real.logb 2 (b/a)))
          simpa only [Real.rpow_natCast] using h
        have hbn : b ≤ (2:ℝ)^n*a := (div_le_iff₀ ha).1 hratio
        have hstart : F 0 = g a := by simp [F, min_eq_left hab]
        have hend : F n = g b := by
          simp [F, n, min_eq_right hbn]
        rw [hnodes]
        calc
          (∑ j ∈ Finset.range n,
              (g (SKUpper.doublingStep a b j).2 -
                g (SKUpper.doublingStep a b j).1)) =
              ∑ j ∈ Finset.range n, (F (j+1) - F j) := by
                apply Finset.sum_congr rfl
                intro j hj
                have hnode : j ∈ SKUpper.doublingNodes a b := by
                  rw [hnodes]
                  exact hj
                have hactive : (2:ℝ)^j*a < b :=
                  (Finset.mem_filter.mp hnode).2
                simp only [F, SKUpper.doublingStep]
                rw [min_eq_left (le_of_lt hactive)]
          _ = F n - F 0 := Finset.sum_range_sub F n
          _ = g b - g a := by rw [hend, hstart]
      · refine ⟨?_, ?_⟩
        · intro p hp
          let n := ⌈Real.logb 2 (b/a)⌉₊
          let q := (2:ℝ)^(-p)
          have hqpos : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-p)
          have hq : q < 1 := by
            dsimp [q]
            rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
            exact inv_lt_one_iff₀.mpr
              (Or.inr (Real.one_lt_rpow (by norm_num) hp))
          have hden : 0 < 1-q := sub_pos.mpr hq
          have hbpos : 0 < b := lt_of_lt_of_le ha hab
          have hbpow : 0 ≤ b^p := Real.rpow_nonneg (le_of_lt hbpos) p
          by_cases hnzero : n = 0
          · have hceilzero : ⌈Real.logb 2 (b/a)⌉₊ = 0 := by
              simpa only [n] using hnzero
            rw [hnodes, hceilzero]
            simp only [Finset.sum_range_zero]
            exact div_nonneg hbpow (le_of_lt hden)
          · have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
            have hprevlt : n-1 < ⌈Real.logb 2 (b/a)⌉₊ := by
              dsimp [n]
              omega
            have hlog : ((n-1:ℕ):ℝ) < Real.logb 2 (b/a) :=
              (Nat.lt_ceil).1 hprevlt
            have hqratio : 0 < b/a := div_pos hbpos ha
            have hprevpow : (2:ℝ)^(n-1) < b/a := by
              have hlogle := Real.logb_le_iff_le_rpow
                (by norm_num : 1 < (2:ℝ)) hqratio
                (y := ((n-1:ℕ):ℝ))
              have hnot : ¬ Real.logb 2 (b/a) ≤ ((n-1:ℕ):ℝ) :=
                not_le.mpr hlog
              have hnot' := (not_congr hlogle).mp hnot
              simpa only [not_le, Real.rpow_natCast] using hnot'
            have hlast : (2:ℝ)^(n-1)*a < b :=
              (lt_div_iff₀ ha).1 hprevpow
            have hpowid (k : ℕ) :
                ((2:ℝ)^k)^p = ((2:ℝ)^p)^k := by
              calc
                ((2:ℝ)^k)^p = (2:ℝ)^((k:ℝ)*p) :=
                  (Real.rpow_natCast_mul (by norm_num) k p).symm
                _ = (2:ℝ)^(p*(k:ℝ)) := by congr 1; ring
                _ = ((2:ℝ)^p)^k := Real.rpow_mul_natCast (by norm_num) p k
            have hratio (k : ℕ) :
                ((2:ℝ)^p)^k * q^k = 1 := by
              calc
                ((2:ℝ)^p)^k * q^k =
                    ((2:ℝ)^p * (2:ℝ)^(-p))^k := by
                      dsimp [q]
                      rw [← mul_pow]
                _ = 1 := by
                      rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
                      simp
            have hterm (j : ℕ) (hj : j < n) :
                ((2:ℝ)^j*a)^p ≤ b^p*q^(n-1-j) := by
              let k := n-1-j
              have hkexp : j+k = n-1 := by dsimp [k]; omega
              have hmul : ((2:ℝ)^j*a)*(2:ℝ)^k ≤ b := by
                calc
                  ((2:ℝ)^j*a)*(2:ℝ)^k =
                      ((2:ℝ)^j*(2:ℝ)^k)*a := by ring
                  _ = (2:ℝ)^(j+k)*a := by rw [← pow_add]
                  _ = (2:ℝ)^(n-1)*a := by rw [hkexp]
                  _ ≤ b := le_of_lt hlast
              have hleftpos : 0 < (2:ℝ)^j*a :=
                mul_pos (pow_pos (by norm_num) j) ha
              have hrightpos : 0 < (2:ℝ)^k := pow_pos (by norm_num) k
              have hraised := Real.rpow_le_rpow
                (le_of_lt (mul_pos hleftpos hrightpos)) hmul
                (le_of_lt hp)
              rw [Real.mul_rpow (le_of_lt hleftpos) (le_of_lt hrightpos)] at hraised
              rw [hpowid k] at hraised
              have hscaled := mul_le_mul_of_nonneg_right hraised
                (pow_nonneg (le_of_lt hqpos) k)
              have hcancel : ((2:ℝ)^j*a)^p =
                  ((2:ℝ)^j*a)^p * (((2:ℝ)^p)^k*q^k) := by
                rw [hratio k]
                ring
              nlinarith [hscaled, hcancel]
            rw [hnodes]
            simp only [SKUpper.doublingStep]
            calc
              (∑ j ∈ Finset.range n, ((2:ℝ)^j*a)^p) ≤
                  ∑ j ∈ Finset.range n, b^p*q^(n-1-j) :=
                Finset.sum_le_sum (by
                  intro j hj
                  exact hterm j (Finset.mem_range.mp hj))
              _ = b^p * ∑ j ∈ Finset.range n, q^(n-1-j) := by
                rw [← Finset.mul_sum]
              _ = b^p * ∑ j ∈ Finset.range n, q^j := by
                rw [Finset.sum_range_reflect]
              _ ≤ b^p / (1-q) := by
                rw [div_eq_mul_inv]
                simpa [q] using mul_le_mul_of_nonneg_left
                  (geometric_rpow_sum_bound p hp n) hbpow
        ·
          let n := ⌈Real.logb 2 (b/a)⌉₊
          rw [hnodes]
          simp only [SKUpper.doublingStep]
          have hterm (j : ℕ) :
              a / ((2:ℝ)^j*a) = (1/2:ℝ)^j := by
            have hp : 0 < (2:ℝ)^j := pow_pos (by norm_num) j
            calc
              a / ((2:ℝ)^j*a) = 1 / (2:ℝ)^j := by
                field_simp [ne_of_gt (mul_pos hp ha), ne_of_gt hp]
              _ = (1/2:ℝ)^j := by
                rw [div_pow]
                simp
          calc
            (∑ j ∈ Finset.range n, a / ((2:ℝ)^j*a)) =
                ∑ j ∈ Finset.range n, (1/2:ℝ)^j := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  exact hterm j
            _ ≤ 2 := halves_sum_bound n
