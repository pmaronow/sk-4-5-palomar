module
public import SX.Short.Statements.PrimitiveArms

open scoped Classical

namespace SKSharp.Short.Proofs

private theorem sqrt_pow_two_mul_aux {b T : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    Real.sqrt (b ^ (2 * n) * T) = b ^ n * Real.sqrt T := by
  have h2 : b ^ (2 * n) = (b ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [Real.sqrt_mul (pow_nonneg hb _), h2, Real.sqrt_sq (pow_nonneg hb _)]

private theorem rest_bound_aux (C b e T : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ e) (hT : 0 ≤ T)
    (m c S di dj a : ℕ) (hc : c ≤ 2) (hdi : 0 < di) (hdj : 0 < dj)
    (hsum : m + S + di + dj = a) :
    C * b ^ m * ((2 : ℝ) ^ c * b ^ S) * e *
        (Real.sqrt (b ^ (2 * (di - 1)) * T) * Real.sqrt (b ^ (2 * (dj - 1)) * T))
      ≤ 4 * (C * b ^ (a - 2)) * e * T := by
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT
  have hexp : b ^ (a - 2) = b ^ m * b ^ S * b ^ (di - 1) * b ^ (dj - 1) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have h4 : (2 : ℝ) ^ c ≤ 4 := by
    calc (2 : ℝ) ^ c ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hc
      _ = 4 := by norm_num
  have hEq : C * b ^ m * ((2 : ℝ) ^ c * b ^ S) * e *
        (Real.sqrt (b ^ (2 * (di - 1)) * T) * Real.sqrt (b ^ (2 * (dj - 1)) * T))
      = (C * e * T * (2 : ℝ) ^ c) * b ^ (a - 2) := by
    rw [sqrt_pow_two_mul_aux hb, sqrt_pow_two_mul_aux hb, hexp]
    calc C * b ^ m * ((2 : ℝ) ^ c * b ^ S) * e *
          (b ^ (di - 1) * Real.sqrt T * (b ^ (dj - 1) * Real.sqrt T))
        = (C * e * (2 : ℝ) ^ c * b ^ m * b ^ S * b ^ (di - 1) * b ^ (dj - 1)) *
            (Real.sqrt T * Real.sqrt T) := by ring
      _ = (C * e * T * (2 : ℝ) ^ c) * (b ^ m * b ^ S * b ^ (di - 1) * b ^ (dj - 1)) := by
            rw [hss]; ring
  rw [hEq]
  have hCe : 0 ≤ C * e * T := mul_nonneg (mul_nonneg hC he) hT
  have hbpow : 0 ≤ b ^ (a - 2) := pow_nonneg hb _
  calc (C * e * T * (2 : ℝ) ^ c) * b ^ (a - 2)
      ≤ (C * e * T * 4) * b ^ (a - 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCe) hbpow
    _ = 4 * (C * b ^ (a - 2)) * e * T := by ring

private theorem sum_facts {ι : Type} (B K : Finset ι) (d : ι → ℕ) (i j : ι)
    (hKB : K ⊆ B) (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) (m a : ℕ)
    (hpart : m + ∑ x ∈ B, d x = a) (hcK : K.card ≤ 4) :
    ((K.erase i).erase j).card ≤ 2 ∧
      m + ((∑ x ∈ (K.erase i).erase j, d x) + ∑ x ∈ B \ K, d x) + d i + d j = a := by
  have hj' : j ∈ K.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
  have h₁ : ∑ x ∈ K.erase i, d x + d i = ∑ x ∈ K, d x := Finset.sum_erase_add K d hi
  have h₂ : ∑ x ∈ (K.erase i).erase j, d x + d j = ∑ x ∈ K.erase i, d x :=
    Finset.sum_erase_add (K.erase i) d hj'
  have h₃ : ∑ x ∈ B \ K, d x + ∑ x ∈ K, d x = ∑ x ∈ B, d x := Finset.sum_sdiff hKB
  have htwo : 2 ≤ K.card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hne⟩
  have hcard : ((K.erase i).erase j).card + 2 = K.card := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega
  constructor
  · omega
  · omega

public theorem PrimitiveCharges : SKSharp.Primitive.ChargesStatement := by
  unfold SKSharp.Primitive.ChargesStatement
  intro β r o Z _ T d R σ u
  unfold SKSharp.Primitive.Charges
  obtain ⟨_ha2, ha4⟩ := Finset.mem_Icc.mp o.bound
  have hUsed : u.used.card ≤ 4 := by
    have h : u.used.card ≤ (SKSharp.Primitive.marksA o).card :=
      SKSharp.Heat.Cubic.usedChildren_card _ _ _ _
    have hc : (SKSharp.Primitive.marksA o).card = o.a := Finset.card_range o.a
    omega
  have hPart : (SKSharp.Heat.Cubic.exteriorPairSet u.arm (SKSharp.Primitive.marksA o)
      (fun i => SKSharp.Heat.MarkedNames.mark i false)
      (fun i => SKSharp.Heat.MarkedNames.mark i true)).card
        + ∑ j ∈ u.used, u.degree j = o.a :=
    (SKSharp.Heat.Cubic.armPairSet_partition_card u.arm (SKSharp.Primitive.marksA o)
      (fun i => SKSharp.Heat.MarkedNames.mark i false)
      (fun i => SKSharp.Heat.MarkedNames.mark i true)).trans
      (Finset.card_range o.a)
  have hT : 0 ≤ SKSharp.Primitive.total o R σ :=
    SKSharp.Heat.Sites.frozenReplicaTotal_nonneg r.D R.tree (SKSharp.Primitive.marksA o) σ 1
  refine ⟨?_, ?_⟩
  · calc u.changes.card ≤ u.used.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ u.used.card := Finset.card_powerset _
      _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hUsed
      _ = 16 := by norm_num
  · intro K hK i hi j hj hne
    have hKU : K ⊆ u.used := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hiU : i ∈ u.used := hKU hi
    have hjU : j ∈ u.used := hKU hj
    have hdi : 0 < u.degree i := SKSharp.Heat.Cubic.armPairSet_card_pos _ _ _ _ hiU
    have hdj : 0 < u.degree j := SKSharp.Heat.Cubic.armPairSet_card_pos _ _ _ _ hjU
    have hcK : K.card ≤ 4 := (Finset.card_le_card hKU).trans hUsed
    obtain ⟨hcard1, hsum⟩ := sum_facts u.used K u.degree i j hKU hi hj hne _ _ hPart hcK
    exact rest_bound_aux o.C o.b d.e (SKSharp.Primitive.total o R σ) o.nonneg o.pos.le d.he hT
      _ _ _ _ _ _ hcard1 hdi hdj hsum

end SKSharp.Short.Proofs
