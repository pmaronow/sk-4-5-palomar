module
public import SX.Short.Statements.PrimitiveBV

namespace SKSharp.Short.Proofs

open MeasureTheory Set
open scoped Classical

private theorem fresh_var_nonneg {β : ℝ} (r : SKSharp.Primitive.Row β) : 0 ≤ r.V :=
  integral_nonneg fun q => SKSharp.replicaVariance_nonneg r.D q

private theorem two_pow_sub_le {a : ℕ} (ha : a ∈ Finset.Icc 2 4) : (2:ℝ) ^ (a - 2) ≤ 4 := by
  rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
  interval_cases a <;> norm_num

private theorem phys_Ioo {q : SKUpper.Level} (hq : q ∈ SKUpper.physicalInterior) :
    q ∈ Ioo (0:SKUpper.Level) 1 :=
  ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

private theorem zero_strict {β : ℝ} {r : SKSharp.Primitive.Row β} {a : ℕ}
    {ha : a ∈ Finset.Icc 2 4} {p : SKUpper.Level} (hp : p ∈ SKUpper.physicalInterior) :
    SKSharp.Primitive.strict (SKSharp.Primitive.zeroOrder r a ha)
      (SKSharp.Primitive.zeroChart p) := by
  refine ⟨?_, ?_⟩
  · simp [SKSharp.Primitive.stamps]
  · intro q hq
    simp only [SKSharp.Primitive.stamps, List.ofFn_zero, List.nil_append,
      List.mem_singleton] at hq
    subst hq
    exact phys_Ioo hp

private noncomputable def windowFamily {β : ℝ} (r : SKSharp.Primitive.Row β) (a : ℕ)
    (ha : a ∈ Finset.Icc 2 4) (m : ℕ) (s : ℕ → SKUpper.Level)
    (hC : SKSharp.Primitive.Counting m s) :
    SKSharp.Primitive.Family (SKSharp.Primitive.zeroOrder r a ha) (Fin m) where
  χ := SKSharp.Primitive.sample m s
  fin := by
    unfold SKSharp.Primitive.sample
    infer_instance
  x := fun i => SKSharp.Primitive.zeroChart (s i.val)
  t := fun i => s (i.val + 1)
  lo := fun i => s i.val
  hi := fun i => s (i.val + 1)
  G := fun _ => fun _ => 1
  e := 2
  he := by norm_num
  mx := Measurable.of_discrete
  mt := Measurable.of_discrete
  ml := Measurable.of_discrete
  mh := Measurable.of_discrete
  mG := fun _ => Measurable.of_discrete
  good := by
    have hS : ∀ᵐ i ∂(SKSharp.Primitive.sample m s), SKSharp.Primitive.step m s i :=
      ae_restrict_mem (MeasurableSet.of_discrete)
    filter_upwards [hS] with i hi
    obtain ⟨h1, h2, h3⟩ := hi
    refine ⟨?_, fun _ _ _ => rfl, fun y => by simp⟩
    unfold SKSharp.shortFreshWindow
    refine ⟨?_, ?_, h3.le, phys_Ioo h2, le_rfl⟩
    · simp
    · intro q hq
      simp only [List.ofFn_zero, List.nil_append, List.mem_singleton] at hq
      subst hq
      exact ⟨phys_Ioo h1, le_rfl⟩
  occ := fun q => hC.1 q

public theorem PrimitivePartition : SKSharp.Primitive.PartitionStatement := by
  intro β r a ha hun hcount k hfull
  have hV : 0 ≤ r.V := fresh_var_nonneg r
  have hk : (0:ℝ) ≤ 2 ^ k := by positivity
  have h4 := two_pow_sub_le ha
  have hKV : 0 ≤ (2:ℝ) ^ k * r.V := mul_nonneg hk hV
  have hpow : (2:ℝ) ^ (k * (0 + 1) ^ 2) = 2 ^ k := by norm_num
  unfold SKSharp.Primitive.PartitionBound
  refine ⟨?_, ?_⟩
  · intro p hp
    have hv : |SKSharp.Primitive.value (SKSharp.Primitive.zeroOrder r a ha)
        (SKSharp.Primitive.zeroChart p) (fun _ => 1)| ≤
        (2:ℝ) ^ (k * (0 + 1) ^ 2) * (1 * 2 ^ (a - 2)) * r.V :=
      hfull.1.1 _ (zero_strict hp) (fun _ => 1) (fun y => by simp)
    rw [hpow] at hv
    rw [hun p]
    have hb : (2:ℝ) ^ k * (1 * 2 ^ (a - 2)) * r.V ≤ 4 * 2 ^ k * r.V := by
      nlinarith [mul_le_mul_of_nonneg_left h4 hKV]
    linarith
  · intro m x hmono
    have hC := hcount m x hmono
    have hP := (hfull.2 (windowFamily r a ha m x hC)).2
    have hcostEq : ∀ i : Fin m,
        (windowFamily r a ha m x hC).cost i =
          SKSharp.Primitive.fresh r a (x (i.val + 1)) - SKSharp.Primitive.fresh r a (x i.val) := by
      intro i
      have hsub : (fun _ : Fin 0 => x i.val) = (fun _ : Fin 0 => x (i.val + 1)) :=
        Subsingleton.elim _ _
      show SKSharp.Primitive.value (SKSharp.Primitive.zeroOrder r a ha)
          (((fun _ : Fin 0 => x i.val), x (i.val + 1))) (fun _ => 1) -
          SKSharp.Primitive.value (SKSharp.Primitive.zeroOrder r a ha)
          (SKSharp.Primitive.zeroChart (x i.val)) (fun _ => 1) = _
      rw [hsub, hun (x (i.val + 1)), hun (x i.val)]
    have hL := hC.2 (windowFamily r a ha m x hC).cost
    calc (∑ i : Fin m, if SKSharp.Primitive.step m x i then
            |SKSharp.Primitive.fresh r a (x (i.val + 1)) - SKSharp.Primitive.fresh r a (x i.val)|
            else 0)
        = SKSharp.UpperFlank.listAbs (SKSharp.Primitive.sample m x)
            (windowFamily r a ha m x hC).cost := by
          rw [hL]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcostEq i]
      _ ≤ (2:ℝ) ^ (k * (0 + 1) ^ 2) * 1 * 2 ^ (a - 2) * 2 * r.V := hP
      _ ≤ 2 * (4 * 2 ^ k * r.V) := by
          rw [hpow]
          nlinarith [mul_le_mul_of_nonneg_left h4 hKV]

end SKSharp.Short.Proofs
