module
public import SX.Short.Statements.PrimitiveBV

namespace SKSharp.Short.Proofs

open scoped Classical

private theorem phys_between {a b c : SKUpper.Level} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∈ SKUpper.physicalInterior) (hc : c ∈ SKUpper.physicalInterior) :
    b ∈ SKUpper.physicalInterior := by
  have ha' : 0 < (a:ℝ) ∧ (a:ℝ) < 1 := ha
  have hc' : 0 < (c:ℝ) ∧ (c:ℝ) < 1 := hc
  have h1 : (a:ℝ) ≤ (b:ℝ) := hab
  have h2 : (b:ℝ) ≤ (c:ℝ) := hbc
  show 0 < (b:ℝ) ∧ (b:ℝ) < 1
  exact ⟨lt_of_lt_of_le ha'.1 h1, lt_of_le_of_lt h2 hc'.2⟩

private theorem enter_unique {u : ℕ → SKUpper.Level} (hu : Monotone u) {i j : ℕ}
    (hi : u i ∉ SKUpper.physicalInterior ∧ u (i+1) ∈ SKUpper.physicalInterior)
    (hj : u j ∉ SKUpper.physicalInterior ∧ u (j+1) ∈ SKUpper.physicalInterior) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (phys_between (hu (Nat.succ_le_of_lt h)) (hu (Nat.le_succ j)) hi.2 hj.2) hj.1
  · exact h
  · exact absurd (phys_between (hu (Nat.succ_le_of_lt h)) (hu (Nat.le_succ i)) hj.2 hi.2) hi.1

private theorem leave_unique {u : ℕ → SKUpper.Level} (hu : Monotone u) {i j : ℕ}
    (hi : u i ∈ SKUpper.physicalInterior ∧ u (i+1) ∉ SKUpper.physicalInterior)
    (hj : u j ∈ SKUpper.physicalInterior ∧ u (j+1) ∉ SKUpper.physicalInterior) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (phys_between (hu (Nat.le_succ i)) (hu (Nat.succ_le_of_lt h)) hi.1 hj.1) hi.2
  · exact h
  · exact absurd (phys_between (hu (Nat.le_succ j)) (hu (Nat.succ_le_of_lt h)) hj.1 hi.1) hj.2

private theorem ext_abs_le {f : SKUpper.Level → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ SKUpper.physicalInterior, |f p| ≤ B) (p : SKUpper.Level) :
    |SKSharp.Primitive.extend f p| ≤ B := by
  by_cases hp : p ∈ SKUpper.physicalInterior
  · have h := hf p hp
    have e : SKSharp.Primitive.extend f p = f p := by
      simp [SKSharp.Primitive.extend, hp]
    rw [e]
    exact h
  · have e : SKSharp.Primitive.extend f p = 0 := by
      simp [SKSharp.Primitive.extend, hp]
    rw [e, abs_zero]
    exact hB

private theorem sum_le_one_mul {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ a b, p a → p b → a = b) {B : ℝ} (hB : 0 ≤ B) :
    ∑ i : Fin n, (if p i then B else 0) ≤ B := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter p).card ≤ 1 :=
    Finset.card_le_one.2 (fun a ha b hb =>
      hp a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
  have hc' : ((Finset.univ.filter p).card : ℝ) ≤ 1 := by exact_mod_cast hc
  exact mul_le_of_le_one_left hB hc'

private theorem pointwise {f : SKUpper.Level → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ SKUpper.physicalInterior, |f p| ≤ B) {x y : SKUpper.Level} (hxy : x ≤ y) :
    |SKSharp.Primitive.extend f y - SKSharp.Primitive.extend f x| ≤
      (if x ∈ SKUpper.physicalInterior ∧ y ∈ SKUpper.physicalInterior ∧ x < y
        then |f y - f x| else 0) +
      (if x ∉ SKUpper.physicalInterior ∧ y ∈ SKUpper.physicalInterior then B else 0) +
      (if x ∈ SKUpper.physicalInterior ∧ y ∉ SKUpper.physicalInterior then B else 0) := by
  by_cases hx : x ∈ SKUpper.physicalInterior <;> by_cases hy : y ∈ SKUpper.physicalInterior
  · have gx : SKSharp.Primitive.extend f x = f x := by
      simp [SKSharp.Primitive.extend, hx]
    have gy : SKSharp.Primitive.extend f y = f y := by
      simp [SKSharp.Primitive.extend, hy]
    rw [gx, gy]
    by_cases hlt : x < y
    · split_ifs <;> first | linarith | (exfalso; tauto)
    · have heq : x = y := le_antisymm hxy (not_lt.mp hlt)
      subst heq
      simp [hx]
  · have gx : SKSharp.Primitive.extend f x = f x := by
      simp [SKSharp.Primitive.extend, hx]
    have gy : SKSharp.Primitive.extend f y = 0 := by
      simp [SKSharp.Primitive.extend, hy]
    rw [gx, gy, zero_sub, abs_neg]
    split_ifs <;> first | linarith [hf x hx] | (exfalso; tauto)
  · have gx : SKSharp.Primitive.extend f x = 0 := by
      simp [SKSharp.Primitive.extend, hx]
    have gy : SKSharp.Primitive.extend f y = f y := by
      simp [SKSharp.Primitive.extend, hy]
    rw [gx, gy, sub_zero]
    split_ifs <;> first | linarith [hf y hy] | (exfalso; tauto)
  · have gx : SKSharp.Primitive.extend f x = 0 := by
      simp [SKSharp.Primitive.extend, hx]
    have gy : SKSharp.Primitive.extend f y = 0 := by
      simp [SKSharp.Primitive.extend, hy]
    rw [gx, gy]
    simp [hx, hy]

private theorem sum_comb {n : ℕ} {a c e l : Fin n → ℝ} {B : ℝ}
    (hpt : ∀ i, a i ≤ c i + e i + l i) (hc : ∑ i, c i ≤ 2*B) (he : ∑ i, e i ≤ B)
    (hl : ∑ i, l i ≤ B) : ∑ i, a i ≤ 4*B := by
  calc ∑ i, a i ≤ ∑ i, (c i + e i + l i) := Finset.sum_le_sum (fun i _ => hpt i)
    _ = ∑ i, c i + ∑ i, e i + ∑ i, l i := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 4*B := by linarith

private theorem closed_variation {f : SKUpper.Level → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hP : SKSharp.Primitive.PartitionBound f B) (n : ℕ) (u : ℕ → SKUpper.Level)
    (hu : Monotone u) :
    ∑ i ∈ Finset.range n,
      |SKSharp.Primitive.extend f (u (i+1)) - SKSharp.Primitive.extend f (u i)| ≤ 4*B := by
  have hfin : ∑ i ∈ Finset.range n,
      |SKSharp.Primitive.extend f (u (i+1)) - SKSharp.Primitive.extend f (u i)| =
      ∑ i : Fin n, |SKSharp.Primitive.extend f (u (i.val+1)) - SKSharp.Primitive.extend f (u i.val)| :=
    (Fin.sum_univ_eq_sum_range
      (fun i => |SKSharp.Primitive.extend f (u (i+1)) - SKSharp.Primitive.extend f (u i)|) n).symm
  rw [hfin]
  refine sum_comb (e := fun i : Fin n =>
      if (u i.val ∉ SKUpper.physicalInterior ∧ u (i.val+1) ∈ SKUpper.physicalInterior)
        then B else 0)
    (l := fun i : Fin n =>
      if (u i.val ∈ SKUpper.physicalInterior ∧ u (i.val+1) ∉ SKUpper.physicalInterior)
        then B else 0) ?_ (hP.2 n u hu) ?_ ?_
  · intro i
    exact pointwise hB hP.1 (hu (Nat.le_succ i.val))
  · exact sum_le_one_mul (fun i : Fin n =>
        u i.val ∉ SKUpper.physicalInterior ∧ u (i.val+1) ∈ SKUpper.physicalInterior)
      (fun a b ha hb => Fin.ext (enter_unique hu ha hb)) hB
  · exact sum_le_one_mul (fun i : Fin n =>
        u i.val ∈ SKUpper.physicalInterior ∧ u (i.val+1) ∉ SKUpper.physicalInterior)
      (fun a b ha hb => Fin.ext (leave_unique hu ha hb)) hB

private theorem closed_of_partition (f : SKUpper.Level → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hP : SKSharp.Primitive.PartitionBound f B) : SKSharp.Primitive.ClosedBound f B := by
  refine ⟨fun p => ext_abs_le hB hP.1 p, ?_⟩
  refine iSup_le ?_
  rintro ⟨n, u, hu, -⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (SKSharp.Primitive.extend f (u (i+1))) (SKSharp.Primitive.extend f (u i)) =
        ENNReal.ofReal
          |SKSharp.Primitive.extend f (u (i+1)) - SKSharp.Primitive.extend f (u i)| :=
    fun i _ => by rw [edist_dist, Real.dist_eq]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ i ∈ Finset.range n,
        ENNReal.ofReal |SKSharp.Primitive.extend f (u (i+1)) - SKSharp.Primitive.extend f (u i)|
      = ENNReal.ofReal (∑ i ∈ Finset.range n,
          |SKSharp.Primitive.extend f (u (i+1)) - SKSharp.Primitive.extend f (u i)|) :=
        (ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4*B) :=
        ENNReal.ofReal_le_ofReal (closed_variation hB hP n u hu)

public theorem PrimitiveEndJumps : SKSharp.Primitive.EndJumpsStatement := by
  intro f B hB hP
  exact closed_of_partition f B hB hP

end SKSharp.Short.Proofs
