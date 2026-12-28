module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

open SKSharp.Primitive

private theorem alpha_range {β : ℝ} (r : SKSharp.Primitive.Row β) :
    0 ≤ r.Q.alpha ∧ r.Q.alpha ≤ β ^ 2 := by
  have hα : r.Q.alpha = SKUpper.incidentVariance r.D :=
    SKSharp.Heat.CompactRow.ofTrial_alpha r.D r.hn r.hN r.ht r.hc
  have hN1 : (1:ℝ) ≤ (r.D.N:ℝ) := by
    rw [r.hN]
    push_cast
    have : (0:ℝ) ≤ (r.n:ℝ) := Nat.cast_nonneg _
    linarith
  have hq0 : 0 ≤ ((r.D.N:ℝ) - 1) / (r.D.N:ℝ) :=
    div_nonneg (by linarith) (by linarith)
  have hq1 : ((r.D.N:ℝ) - 1) / (r.D.N:ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hρ0 : 0 < r.D.ρ := r.ht.1
  have hρ1 : r.D.ρ < 1 := r.ht.2
  have hb : r.D.β ^ 2 = β ^ 2 := by rw [r.beta]
  have hI : SKUpper.incidentVariance r.D =
      r.D.β ^ 2 * (1 - r.D.ρ) * (((r.D.N:ℝ) - 1) / (r.D.N:ℝ)) := by
    unfold SKUpper.incidentVariance SKUpper.oldTime
    ring
  rw [hα, hI, hb]
  have hsq : 0 ≤ β ^ 2 := sq_nonneg β
  have hm : (1 - r.D.ρ) * (((r.D.N:ℝ) - 1) / (r.D.N:ℝ)) ≤ 1 := by
    have h1 : (1 - r.D.ρ) * (((r.D.N:ℝ) - 1) / (r.D.N:ℝ)) ≤ 1 * 1 :=
      mul_le_mul (by linarith) hq1 hq0 zero_le_one
    linarith
  constructor
  · exact mul_nonneg (mul_nonneg hsq (by linarith)) hq0
  · calc β ^ 2 * (1 - r.D.ρ) * (((r.D.N:ℝ) - 1) / (r.D.N:ℝ))
        = β ^ 2 * ((1 - r.D.ρ) * (((r.D.N:ℝ) - 1) / (r.D.N:ℝ))) := by ring
      _ ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left hm hsq
      _ = β ^ 2 := mul_one _

private theorem coeff_abs_le {β : ℝ} {r : SKSharp.Primitive.Row β} (o : SKSharp.Primitive.Order r) :
    |SKSharp.Primitive.coeff o| ≤ (1 + β ^ 2) ^ 4 := by
  have hα := alpha_range r
  have ha := Finset.mem_Icc.mp o.bound
  have hsq : 0 ≤ β ^ 2 := sq_nonneg β
  have hx0 : 0 ≤ r.Q.alpha / 2 := by linarith [hα.1]
  have hx1 : r.Q.alpha / 2 ≤ 1 + β ^ 2 := by linarith [hα.2]
  have hb1 : (1:ℝ) ≤ 1 + β ^ 2 := by linarith
  have hpow : (r.Q.alpha / 2) ^ o.a ≤ (1 + β ^ 2) ^ 4 :=
    (pow_le_pow_left₀ hx0 hx1 o.a).trans (pow_le_pow_right₀ hb1 ha.2)
  have hfac : (1:ℝ) ≤ (o.a.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnn : 0 ≤ (r.Q.alpha / 2) ^ o.a := pow_nonneg hx0 _
  show |(r.Q.alpha / 2) ^ o.a / (o.a.factorial : ℝ)| ≤ _
  rw [abs_of_nonneg (div_nonneg hnn (by positivity))]
  exact (div_le_self hnn hfac).trans hpow

private theorem activeRoutes_le {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o) :
    T.activeRoutes.length ≤ (38 * (o.h + 1)) ^ 8 := by
  have h1 : T.activeRoutes.length ≤ T.choices.length := List.length_filter_le _ _
  have h2 := SKSharp.Heat.Placement.route_count 0 T.L T.tree
  have hsize : T.tree.size = 3 * o.h + 3 := by
    show (SKSharp.jointTree T.y).size = _
    unfold SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_size]
    have : (SKSharp.jointPast T.y.1).length = o.h := by
      simp [SKSharp.jointPast]
    rw [this]
  have hL : T.L.length = 2 * o.a := by
    have h1' := congrArg List.length T.tagsL
    rw [List.length_map] at h1'
    rw [h1']
    rw [SKSharp.Cavity.tags_len (pair := fun i => SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName o.h) i)
      (fun i => by simp [SKSharp.Heat.MarkedNames.marks]) _]
    simp [SKSharp.Primitive.marksA]
  rw [hsize, hL] at h2
  have ha := Finset.mem_Icc.mp o.bound
  have hB : 2 * ((3 * o.h + 3) + 2 * (2 * o.a)) ≤ 38 * (o.h + 1) := by omega
  have h3 : (2 * ((3 * o.h + 3) + 2 * (2 * o.a))) ^ (2 * o.a) ≤ (38 * (o.h + 1)) ^ 8 :=
    calc (2 * ((3 * o.h + 3) + 2 * (2 * o.a))) ^ (2 * o.a)
        ≤ (38 * (o.h + 1)) ^ (2 * o.a) := Nat.pow_le_pow_left hB _
      _ ≤ (38 * (o.h + 1)) ^ 8 := Nat.pow_le_pow_right (by positivity) (by omega)
  exact h1.trans (h2.trans h3)

private theorem nat_pow_eight_le (n : ℕ) : n ^ 8 ≤ 2 ^ (8 * n ^ 2) := by
  have hlt : ∀ m : ℕ, m < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have : 0 < 2 ^ m := by positivity
      omega
  have h1 : n ^ 8 ≤ (2 ^ n) ^ 8 := Nat.pow_le_pow_left (le_of_lt (hlt n)) 8
  have h2 : (2 ^ n) ^ 8 = 2 ^ (8 * n) := by rw [← pow_mul, Nat.mul_comm]
  have h3 : 2 ^ (8 * n) ≤ 2 ^ (8 * n ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 8 (Nat.le_self_pow two_ne_zero n))
  rw [h2] at h1
  exact h1.trans h3

public theorem PrimitiveCount : SKSharp.Primitive.CountStatement := by
  unfold SKSharp.Primitive.CountStatement
  intro β _ k
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt
    (512 * 38 ^ 8 * (1 + β ^ 2) ^ 4 : ℝ) (by norm_num : (1:ℝ) < 2)
  have hc' : (512 * 38 ^ 8 * (1 + β ^ 2) ^ 4 : ℝ) ≤ 2 ^ c := hc.le
  refine ⟨k + c + 8, ?_⟩
  intro r o T
  have hcoef := coeff_abs_le (β := β) (r := r) o
  have hN := activeRoutes_le (β := β) (r := r) (o := o) T
  have hNR : ((T.activeRoutes.length : ℕ) : ℝ) ≤ (38 * ((o.h : ℝ) + 1)) ^ 8 := by
    have : ((T.activeRoutes.length : ℕ) : ℝ) ≤ (((38 * (o.h + 1)) ^ 8 : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at this
    exact this
  have hn8 : ((o.h : ℝ) + 1) ^ 8 ≤ (2 : ℝ) ^ (8 * (o.h + 1) ^ 2) := by
    have := nat_pow_eight_le (o.h + 1)
    exact_mod_cast this
  have hc2 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (c * (o.h + 1) ^ 2) := by
    apply pow_le_pow_right₀ (by norm_num)
    have h1 : 1 ≤ (o.h + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (o.h + 1) ^ 2 := Nat.mul_le_mul_left c h1
  have hexp : (2 : ℝ) ^ ((k + c + 8) * (o.h + 1) ^ 2)
      = (2 : ℝ) ^ (k * (o.h + 1) ^ 2) * (2 : ℝ) ^ (c * (o.h + 1) ^ 2)
          * (2 : ℝ) ^ (8 * (o.h + 1) ^ 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  show 512 * |SKSharp.Primitive.coeff o| * (T.activeRoutes.length : ℝ)
      * (2 : ℝ) ^ (k * (o.h + 1) ^ 2) ≤ (2 : ℝ) ^ ((k + c + 8) * (o.h + 1) ^ 2)
  rw [hexp]
  have hP : (0:ℝ) ≤ (2 : ℝ) ^ (k * (o.h + 1) ^ 2) := by positivity
  calc 512 * |SKSharp.Primitive.coeff o| * (T.activeRoutes.length : ℝ)
        * (2 : ℝ) ^ (k * (o.h + 1) ^ 2)
      ≤ 512 * (1 + β ^ 2) ^ 4 * (38 * ((o.h : ℝ) + 1)) ^ 8
          * (2 : ℝ) ^ (k * (o.h + 1) ^ 2) := by
        gcongr
    _ = (512 * 38 ^ 8 * (1 + β ^ 2) ^ 4) * ((o.h : ℝ) + 1) ^ 8
          * (2 : ℝ) ^ (k * (o.h + 1) ^ 2) := by ring
    _ ≤ (2 : ℝ) ^ c * ((o.h : ℝ) + 1) ^ 8 * (2 : ℝ) ^ (k * (o.h + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) hP
    _ ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ (8 * (o.h + 1) ^ 2) * (2 : ℝ) ^ (k * (o.h + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn8 (by positivity)) hP
    _ ≤ (2 : ℝ) ^ (c * (o.h + 1) ^ 2) * (2 : ℝ) ^ (8 * (o.h + 1) ^ 2)
          * (2 : ℝ) ^ (k * (o.h + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (by positivity)) hP
    _ = (2 : ℝ) ^ (k * (o.h + 1) ^ 2) * (2 : ℝ) ^ (c * (o.h + 1) ^ 2)
          * (2 : ℝ) ^ (8 * (o.h + 1) ^ 2) := by ring

end SKSharp.Short.Proofs
