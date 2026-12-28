module
public import SX.Short.Statements.Panel
public import LowerReplicaMoments
public import HeatFarEnvelope
public import MovingReadout
public import PathDelay
public import UWindowScale
public import ExactOrder
public import UPhysicalRoot

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem price_bounds (m a k : ℕ) (hk : 5 * a + 20 ≤ k) :
    32 * SKSharp.Sides.price m a ≤ SKSharp.Sides.price m k ∧ 1 ≤ SKSharp.Sides.price m a := by
  unfold SKSharp.Sides.price
  have hM : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h1 : (a + 5) * (m + 1) ^ 2 ≤ k * (m + 1) ^ 2 := Nat.mul_le_mul (by omega) le_rfl
  have hkey : a * (m + 1) ^ 2 + 5 ≤ k * (m + 1) ^ 2 := by nlinarith
  have h2 : (2:ℝ) ^ (a * (m + 1) ^ 2 + 5) ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hkey
  rw [pow_add] at h2
  have h5 : (2:ℝ) ^ 5 = 32 := by norm_num
  rw [h5] at h2
  exact ⟨by linarith, one_le_pow₀ (by norm_num)⟩

private theorem width_sq_le_one {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    x.W ^ 2 ≤ 1 := by
  have hN : x.D.N = n := x.time.1
  have hn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := x.size; omega)
  have hR0 : 0 < SKSharp.radius n := SKSharp.radius_pos (by have := x.size; omega)
  have hR1 : SKSharp.radius n ≤ 1 := by
    unfold SKSharp.radius
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hA0 : 0 ≤ x.A := div_nonneg x.penalty.1.le (sq_nonneg _)
  have hcap : x.A ≤ (SKSharp.radius n) ^ (-(7/20:ℝ)) := x.cap
  have hr : x.r = SKSharp.radius n := by
    show SKSharp.radius x.D.N = SKSharp.radius n
    rw [hN]
  have hW : x.W = SKSharp.radius n * x.A ^ (89/100:ℝ) := by
    show x.r * x.A ^ (89/100:ℝ) = _
    rw [hr]
  have hpow : x.A ^ (89/100:ℝ) ≤ (SKSharp.radius n) ^ ((-(7/20:ℝ)) * (89/100)) := by
    calc x.A ^ (89/100:ℝ) ≤ ((SKSharp.radius n) ^ (-(7/20:ℝ))) ^ (89/100:ℝ) :=
          Real.rpow_le_rpow hA0 hcap (by norm_num)
      _ = (SKSharp.radius n) ^ ((-(7/20:ℝ)) * (89/100)) := by
          rw [← Real.rpow_mul hR0.le]
  have hW0 : 0 ≤ x.W := by
    rw [hW]
    exact mul_nonneg hR0.le (Real.rpow_nonneg hA0 _)
  have hW1 : x.W ≤ 1 := by
    rw [hW]
    calc SKSharp.radius n * x.A ^ (89/100:ℝ)
        ≤ SKSharp.radius n * (SKSharp.radius n) ^ ((-(7/20:ℝ)) * (89/100)) :=
          mul_le_mul_of_nonneg_left hpow hR0.le
      _ = (SKSharp.radius n) ^ (1 + (-(7/20:ℝ)) * (89/100)) := by
          rw [Real.rpow_add hR0, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one hR0.le hR1 (by norm_num)
  exact pow_le_one₀ hW0 hW1

private theorem far_of_delayed {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (Z : Type) [MeasurableSpace Z] (a k : ℕ) (hk : 5 * a + 20 ≤ k) (hW : x.W ^ 2 ≤ 1)
    (hD : x.Delayed Z a) : x.Far Z k := by
  unfold SKSharp.ShortCase.Far
  intro χ hχ t ht hη m hm e he hE he8 q r p hp
  obtain ⟨b, u, hu, hd, hb, hw, hj, hprim, hsec, hE2⟩ := hD χ t ht hη m hm e he hE he8
  subst hj
  dsimp only
  have hh : 0 ≤ b.h := by
    rw [hb]
    exact Real.sqrt_nonneg _
  have hp' : ∀ᵐ z ∂χ, SKSharp.Moving.eligible b (t z) 0 (p z) := by
    refine hp.mono fun z hz => ?_
    have hc : |(p z : ℝ) - (t z : ℝ)| ≤ b.h := hz.trans_eq hb.symm
    have h := abs_le.mp hc
    have h1 : (t z : ℝ) - b.h ≤ (p z : ℝ) := by linarith [h.1]
    have h2 : (p z : ℝ) ≤ (t z : ℝ) + b.h := by linarith [h.2]
    exact Or.inr ⟨(SKSharp.Path.level_mono h1).trans_eq (SKSharp.Path.level_self (p z)),
      (SKSharp.Path.level_self (p z)).symm.trans_le (SKSharp.Path.level_mono h2)⟩
  have M1 := SKSharp.Heat.Spine.farEnvelope_majorant (D := x.D) (d := hd) (hu := hu)
    (hh := hh) (q := q) (s := r) (j := 2) (p := p) hp'
  rw [← hw] at hW hE2 ⊢
  have hI : (∫ z, |SKUpper.centeredOverlap x.D q z| ^ 2 ∂SKUpper.replicaLaw x.D q) =
      SKSharp.replicaVariance x.D q := by
    simp only [sq_abs]
    exact SKSharp.replica_centered_second x.D x.penalty.1 q
  have hV : 0 ≤ SKSharp.replicaVariance x.D q := SKSharp.replicaVariance_nonneg x.D q
  have hr12 : 0 ≤ x.r ^ 12 := by positivity
  have hk' : 5 * (a:ℝ) + 20 ≤ (k:ℝ) := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · refine SKSharp.Moving.Majorant.enlarge M1 ?_
    rw [hI]
    obtain ⟨hpk, hpa⟩ := price_bounds m a k hk
    have e1 : SKSharp.Moving.primary b u * SKSharp.replicaVariance x.D q ≤
        SKSharp.Sides.price m a * SKSharp.replicaVariance x.D q :=
      mul_le_mul_of_nonneg_right hprim hV
    have e2 : SKSharp.Moving.secondary b u * (2:ℝ) ^ 2 ≤ x.r ^ 12 * (2:ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsec (by norm_num)
    have e3 : 0 ≤ (SKSharp.Sides.price m k - 32 * SKSharp.Sides.price m a) *
        (SKSharp.replicaVariance x.D q + x.r ^ 12) :=
      mul_nonneg (by linarith) (by linarith)
    have e4 : 0 ≤ (SKSharp.Sides.price m a - 1) * x.r ^ 12 :=
      mul_nonneg (by linarith) hr12
    have e5 : 0 ≤ SKSharp.Sides.price m a * SKSharp.replicaVariance x.D q :=
      mul_nonneg (by linarith) hV
    nlinarith [e1, e2, e3, e4, e5, hr12]
  · intro h2
    have hWP := hE2 h2
    have M2 := SKSharp.Moving.Majorant.scale M1 (sq_nonneg b.w)
    refine SKSharp.Moving.Majorant.enlarge M2 ?_
    rw [hI]
    have hWS : b.w ^ 2 * SKSharp.Moving.secondary b u ≤ x.r ^ 12 :=
      calc b.w ^ 2 * SKSharp.Moving.secondary b u ≤ b.w ^ 2 * x.r ^ 12 :=
            mul_le_mul_of_nonneg_left hsec (sq_nonneg _)
        _ ≤ x.r ^ 12 := mul_le_of_le_one_left hr12 hW
    have e6 : (b.w ^ 2 * SKSharp.Moving.primary b u) * SKSharp.replicaVariance x.D q ≤
        ((a:ℝ) * x.star ^ 2) * SKSharp.replicaVariance x.D q :=
      mul_le_mul_of_nonneg_right hWP hV
    have e7 : 5 * (a:ℝ) * (x.star ^ 2 * SKSharp.replicaVariance x.D q) ≤
        (k:ℝ) * (x.star ^ 2 * SKSharp.replicaVariance x.D q) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) hV)
    have e8 : 20 * x.r ^ 12 ≤ (k:ℝ) * x.r ^ 12 :=
      mul_le_mul_of_nonneg_right (by linarith) hr12
    nlinarith [e6, e7, e8, hWS]

public theorem ShortFar : SKSharp.ShortFarStatement := by
  unfold SKSharp.ShortFarStatement
  intro Z _ s a
  filter_upwards [Filter.eventually_ge_atTop (5 * a + 20)] with k hk
  exact Filter.Eventually.of_forall fun n x _ hD =>
    far_of_delayed x Z a k hk (width_sq_le_one x) hD

end SKSharp.Short.Proofs
