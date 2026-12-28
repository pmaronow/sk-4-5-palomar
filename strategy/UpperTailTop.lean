module
public import UpperTailScale
public import LowerGlobalFromFlanks

@[expose] public section

open MeasureTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.TwoCopy
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} {β a t ρ R : ℝ}

open LowerTruncation

open SKSharp.Path

theorem upper_top_control (hβ : 1 < β) (J : Core β) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∀ᶠ n in (atTop : Filter ℕ),
      ∀ D : Trial, D.N = n → D.β = β → hardStart n ≤ D.ρ → D.ρ ≤ parameter n^32 →
        D.s = scheduledFloor n β → ∀ q : Level,
        expectedSelfOverlap D q ≤ J.q+C*parameter n^2 ∧
        (law D) {z | J.q+C*parameter n^2 < ‖x D q z‖^2} ≤ ENNReal.ofReal (radius n^d) := by
  obtain ⟨K,hK,h⟩ := upper_replica_tail hβ J
  refine ⟨K+1,by positivity,fun d => ?_⟩
  filter_upwards [h (d+1),eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro D hN hB hr hρ hs q
  have hu := hn D hN hB hr hρ hs q
  have hx := parameter_pos hn'
  have h₁ := parameter_le hn'
  have hr' := radius_pos hn'
  have hb : 0 < D.ρ := (pow_pos hr' 2).trans_le hr
  let u := J.q+K*parameter n^8
  let v := parameter n^2
  have hU : 0 ≤ u := add_nonneg J.top.1.le (by positivity)
  have hV : 0 < v := by unfold v; positivity
  have hR : radius n ≤ v := by
    rw [← parameter_pow n]
    exact pow_le_pow_of_le_one hx.le h₁ (by decide)
  have hL : u+v ≤ J.q + (K+1)*parameter n^2 := by
    unfold u v
    rw [add_mul,one_mul,← add_assoc]
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le h₁ (by decide)) hK.le)) le_rfl
  constructor
  · have ht : SKUpper.oldTime D < 1 := sub_lt_self 1 hb
    refine (mean_le_cutoff_add_tail D.positiveSize D.profile.val D.β (SKUpper.oldTime D) D.s
      D.positiveBeta.ne' ht q hU).trans ((add_le_add le_rfl (hu.trans ?_)).trans hL)
    exact (pow_le_of_le_one hr'.le (radius_le hn') (Nat.succ_ne_zero d)).trans hR
  · let S := {z : Sample D | u+v ≤ selfOverlap D q z}
    have he : (physicalLaw D).real S ≤ radius n^d := by
      refine (selfOverlap_tail_le hb q hU hV).trans ((div_le_div_of_nonneg_right hu hV.le).trans ?_)
      rw [div_le_iff₀ hV,pow_succ]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    refine (measure_mono (μ:=law D) (t:=S) ?_).trans (ofReal_event _ he)
    intro z hz
    change u+v ≤ selfOverlap D q z
    rw [selfOverlap_eq_normSq D q z]
    exact hL.trans (le_of_lt hz)

end
end SKSharp.TwoCopy
