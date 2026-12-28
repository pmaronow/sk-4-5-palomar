module
public import UpperTailSplit
public import LowerTopTail
public import LowerTwoPass

@[expose] public section

open MeasureTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.TwoCopy
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} {β a t ρ R : ℝ}

open LowerTruncation

lemma scheduledTilt_upper (hn : 0<n) :
    scheduledTilt n ≤ parameter n ^ 48 := by
  unfold scheduledTilt parameter radius
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

lemma drift_schedule (hβ : 1 < β) :
    ∀ᶠ n in (atTop : Filter ℕ), driftAdmissible n β (scheduledFloor n β) (parameter n^16) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    parameter_small_multiple (A:=128*(1+|β|)^4+1) (p:=32) (by decide)] with n hn hsmall
  let x := parameter n
  have hx := parameter_pos hn
  have hpow : 0 ≤ scheduledFloor n β := by
    have := zero_lt_one.trans hβ
    unfold scheduledFloor scheduledTilt
    positivity
  have hb : scheduledFloor n β ≤ x^48 := (div_le_self
    (show 0 ≤ scheduledTilt n by unfold scheduledTilt; positivity) hβ.le).trans
    (scheduledTilt_upper hn)
  unfold driftAdmissible
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpow hb 2)
    (show 0 ≤ 128*(1+|β|)^4 by positivity)) (le_refl _)).trans ?_
  rw [← parameter_pow n,← pow_mul,← pow_mul,← pow_mul]
  have hd : parameter n ^ (64*4) ≤ parameter n ^ (48*2) :=
    pow_le_pow_of_le_one hx.le (parameter_le hn) (by decide)
  refine (add_le_add le_rfl hd).trans ?_
  have h := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hx.le 64)
  unfold x
  convert h using 1 <;> ring

theorem upper_replica_tail (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, ∀ᶠ n in (atTop : Filter ℕ),
      ∀ D : Trial, D.N = n → D.β = β → hardStart n ≤ D.ρ → D.ρ ≤ parameter n^32 →
        D.s = scheduledFloor n β → ∀ q : Level,
        (vectorConditionalReplicaLaw (n:=D.N) D.profile.val D.β (oldTime D) D.s
          (oldTimeBound D) q).real
          {z | J.q+K*parameter n^8 ≤ QuantitativePaper.overlap D.N z.2.1 z.2.2} ≤ radius n^d := by
  obtain ⟨K,hK,h⟩ := high_at hβ J
  refine ⟨K,hK,fun d => ?_⟩
  filter_upwards [h d,drift_schedule hβ,eventually_gt_atTop (0:ℕ),
    parameter_small_multiple (A:=4) (p:=32) (by decide)] with n hn hd hn' hv
  intro D hN hB hr hρ hs q
  subst n
  subst β
  have hx := parameter_pos hn'
  rw [← hs] at hd
  have hp : D.ρ ≤ (parameter D.N^16)^2 := by rwa [← pow_mul]
  have ht : 1-D.ρ ≤ 1 := oldTimeBound D
  have hh := hn hd hr hp (by positivity) (by linarith) D.profile.val q ht
  rw [show (16:ℕ)=8*2 by decide,pow_mul,Real.sqrt_sq (by positivity)] at hh
  exact hh

end
end SKSharp.TwoCopy
