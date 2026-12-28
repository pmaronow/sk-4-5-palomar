module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

private theorem geom_identity (b : ℝ) (d : ℕ) :
    (1 - b)^2 * (∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i)
      = 1 - ((d:ℝ) + 1) * b^d + (d:ℝ) * b^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem geom_le (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (d : ℕ) :
    ∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i ≤ 1 / (1 - b)^2 := by
  have h1b : 0 < 1 - b := by linarith
  have hpos : 0 < (1 - b)^2 := pow_pos h1b 2
  rw [le_div_iff₀ hpos]
  have hid := geom_identity b d
  have hbd : 0 ≤ b^d := pow_nonneg hb0 d
  have hdb : (d:ℝ) * b ≤ (d:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg d) hb1.le
  have e : (d:ℝ) * b^(d+1) = (d:ℝ) * b * b^d := by
    rw [pow_succ]; ring
  have h1 : (d:ℝ) * b * b^d ≤ (d:ℝ) * b^d := mul_le_mul_of_nonneg_right hdb hbd
  have h2 : (d:ℝ) * b^d ≤ ((d:ℝ) + 1) * b^d :=
    mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]) hbd
  have h3 : (∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i) * (1 - b)^2
      = (1 - b)^2 * (∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i) := mul_comm _ _
  rw [h3, hid, e]
  linarith

private theorem piece_bound (d j : ℕ) (ℓ R V b : ℝ) (f : ℕ → ℝ)
    (hℓ : 0 ≤ ℓ + 1) (hR : 0 ≤ R) (hV : 0 ≤ V) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hrate : ((d:ℝ) + ℓ + 1)^2 * R^3 ≤ V)
    (hf : ∀ i < d, f i ≤ (j:ℝ) * ((i:ℝ) + 1) * (R^3 + V * b^i)) :
    ∑ i ∈ Finset.range d, f i ≤ (j:ℝ) * (1 + 1 / (1 - b)^2) * V := by
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hsplit : ∑ i ∈ Finset.range d, (j:ℝ) * ((i:ℝ) + 1) * (R^3 + V * b^i)
      = (j:ℝ) * R^3 * (∑ i ∈ Finset.range d, ((i:ℝ) + 1))
        + ((j:ℝ) * V) * (∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hle : ∑ i ∈ Finset.range d, f i
      ≤ ∑ i ∈ Finset.range d, (j:ℝ) * ((i:ℝ) + 1) * (R^3 + V * b^i) :=
    Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))
  have hS1 : ∑ i ∈ Finset.range d, ((i:ℝ) + 1) ≤ (d:ℝ) * d := by
    have h : ∑ i ∈ Finset.range d, ((i:ℝ) + 1) ≤ ∑ i ∈ Finset.range d, (d:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ d := Finset.mem_range.mp hi
      exact_mod_cast hi'
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hS2 : ∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i ≤ 1 / (1 - b)^2 :=
    geom_le b hb0 hb1 d
  have hsq : (d:ℝ) * d ≤ ((d:ℝ) + ℓ + 1)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) hℓ, mul_nonneg hℓ hℓ]
  have hR3 : 0 ≤ (j:ℝ) * R^3 := mul_nonneg hj (pow_nonneg hR 3)
  have hA : (j:ℝ) * R^3 * (∑ i ∈ Finset.range d, ((i:ℝ) + 1)) ≤ (j:ℝ) * V := by
    have h1 : (j:ℝ) * R^3 * (∑ i ∈ Finset.range d, ((i:ℝ) + 1))
        ≤ (j:ℝ) * R^3 * ((d:ℝ) + ℓ + 1)^2 :=
      mul_le_mul_of_nonneg_left (hS1.trans hsq) hR3
    have h2 : (j:ℝ) * (((d:ℝ) + ℓ + 1)^2 * R^3) ≤ (j:ℝ) * V :=
      mul_le_mul_of_nonneg_left hrate hj
    have h3 : (j:ℝ) * R^3 * ((d:ℝ) + ℓ + 1)^2 = (j:ℝ) * (((d:ℝ) + ℓ + 1)^2 * R^3) := by
      ring
    linarith [h1, h2, h3]
  have hB : ((j:ℝ) * V) * (∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i)
      ≤ ((j:ℝ) * V) * (1 / (1 - b)^2) :=
    mul_le_mul_of_nonneg_left hS2 (mul_nonneg hj hV)
  calc ∑ i ∈ Finset.range d, f i
      ≤ ∑ i ∈ Finset.range d, (j:ℝ) * ((i:ℝ) + 1) * (R^3 + V * b^i) := hle
    _ = (j:ℝ) * R^3 * (∑ i ∈ Finset.range d, ((i:ℝ) + 1))
        + ((j:ℝ) * V) * (∑ i ∈ Finset.range d, ((i:ℝ) + 1) * b^i) := hsplit
    _ ≤ (j:ℝ) * V + ((j:ℝ) * V) * (1 / (1 - b)^2) := by linarith [hA, hB]
    _ = (j:ℝ) * (1 + 1 / (1 - b)^2) * V := by ring

private theorem logSize_nonneg (N : ℕ) : 0 ≤ SKUpper.logSize N + 1 := by
  unfold SKUpper.logSize
  have h : (0:ℝ) ≤ Real.log (2 + (N:ℝ)) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  linarith

private theorem shortV_nonneg {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 ≤ x.v := by
  have hs : (0:ℝ) < x.D.s := x.O.floorRange.1
  exact mul_nonneg (pow_nonneg (by norm_num) _) hs.le

private theorem radiusV_nonneg {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 ≤ x.radiusV := by
  have hr : 0 ≤ x.r := (SKSharp.radius_pos x.O.positiveSize).le
  have hA : 0 ≤ x.A := by
    have := x.one
    linarith
  exact mul_nonneg hr (Real.rpow_nonneg (mul_nonneg hA (shortV_nonneg x)) _)

public theorem ShellSum : SKSharp.Shell.ShellSumStatement := by
  unfold SKSharp.Shell.ShellSumStatement SKSharp.Shell.Step
  intro s j
  obtain ⟨K, hKbd⟩ : ∃ K : ℕ, ∀ q ∈ SKSharp.Shell.low,
      (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^(q-3))^2) ≤ (K:ℝ) := by
    refine ⟨⌈(j:ℝ) * (1 + 1 / (1 - (2:ℝ)^((194/65:ℝ)-3))^2)
        + (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^((8/3:ℝ)-3))^2)⌉₊, ?_⟩
    intro q hq
    have hq' : q = 194/65 ∨ q = 8/3 := by simpa [SKSharp.Shell.low] using hq
    have h1 := Nat.le_ceil ((j:ℝ) * (1 + 1 / (1 - (2:ℝ)^((194/65:ℝ)-3))^2)
        + (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^((8/3:ℝ)-3))^2))
    have h2 : 0 ≤ (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^((194/65:ℝ)-3))^2) := by positivity
    have h3 : 0 ≤ (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^((8/3:ℝ)-3))^2) := by positivity
    rcases hq' with rfl | rfl
    · linarith
    · linarith
  refine Filter.eventually_atTop.2 ⟨K, fun k hk => Filter.eventually_atTop.2 ⟨0, fun n _ => ?_⟩⟩
  intro x _ _ hP
  obtain ⟨hr, hd⟩ := hP
  simp only [SKSharp.Shell.rates] at hr
  simp only [SKSharp.Shell.dyadic] at hd
  have hkR : (K:ℝ) ≤ (k:ℝ) := Nat.cast_le.2 hk
  unfold SKSharp.Shell.summed
  intro p hp
  have hp3 : p - 3 < 0 := by
    have hq' : p = 194/65 ∨ p = 8/3 := by simpa [SKSharp.Shell.low] using hp
    rcases hq' with rfl | rfl <;> norm_num
  have hb0 : (0:ℝ) ≤ (2:ℝ)^(p-3) := Real.rpow_nonneg (by norm_num) _
  have hb1 : (2:ℝ)^(p-3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp3
  have hV : 0 ≤ x.v * x.radiusV^p :=
    mul_nonneg (shortV_nonneg x) (Real.rpow_nonneg (radiusV_nonneg x) _)
  have hsum := piece_bound (SKSharp.Shell.depth x) j (SKUpper.logSize x.D.N) x.radiusV
    (x.v * x.radiusV^p) ((2:ℝ)^(p-3)) (fun i => SKSharp.Shell.weight x p i * SKSharp.Shell.binCost x i)
    (logSize_nonneg _) (radiusV_nonneg x) hV hb0 hb1 (hr.1 p hp)
    (fun i hi => hd p hp i hi)
  have hjK : (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^(p-3))^2) ≤ (k:ℝ) := (hKbd p hp).trans hkR
  have hfin := mul_le_mul_of_nonneg_right hjK hV
  calc ∑ i ∈ Finset.range (SKSharp.Shell.depth x), SKSharp.Shell.weight x p i * SKSharp.Shell.binCost x i
      ≤ (j:ℝ) * (1 + 1 / (1 - (2:ℝ)^(p-3))^2) * (x.v * x.radiusV^p) := hsum
    _ ≤ (k:ℝ) * (x.v * x.radiusV^p) := hfin
    _ = (k:ℝ) * x.v * x.radiusV^p := by ring

end SKSharp.Short.Proofs
