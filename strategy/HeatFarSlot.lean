module
public import HeatFarUniform
public import HeatCubicEndpointFamily
public import HeatWorldMoment
public import HeatShiftMotion
public import KCompactClockGate

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

variable {a c x y : X} {T : CompactTree X} {n : ℕ} {q : Level}

open Placement
variable {L : List Level} {γ : Z × Times → Times} {lo hi : Z → Level} {m j : ℕ} {w : ℝ}

def weightedSlot (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) (a c x y : X)
    (t : Level) (T : CompactTree X) (γ : Times) :=
  if StrictAt 0 (T.retimeClocks γ) then weightedPair D ht w m j a c x y t (T.retimeClocks γ) else 0

theorem weightedSlot_nonneg (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) (a c x y : X)
    (t : Level) (T : CompactTree X) (γ : Times) :
    0≤weightedSlot D ht w m j a c x y t T γ := by
  unfold weightedSlot
  split
  · exact weightedPair_nonneg ..
  exact le_rfl

theorem localPower_le (D : Trial) (q : Level) (w : ℝ) (m : ℕ) (σ : PairSpin D) :
    localPower D q w m σ≤(2/|w|)^m := by
  have h := (abs_sub _ _).trans (add_le_add (abs_vectorOverlap_le_one D.positiveSize σ.1 σ.2)
    ((abs_of_nonneg (mean01 D q).1).trans_le (mean01 D q).2))
  unfold localPower
  rw [abs_div]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num at h; exact h) (abs_nonneg _)) _

theorem weightedSlot_bound (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) (a c x y : X)
    (t : Level) (T : CompactTree X) (γ : Times) :
    ‖weightedSlot D ht w m j a c x y t T γ‖ ≤ (2/|w|)^m*(2:ℝ)^j := by
  rw [Real.norm_eq_abs,abs_of_nonneg (weightedSlot_nonneg ..)]
  unfold weightedSlot
  split
  · let S := shapeOf (T.retimeClocks γ)
    let _ := outcomeSingleton (S := Configuration D.N) S.1
    let P := spinLaw (trialCompleted D ht) D.profile.val D.s S.1 S.2
    let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
    let A := (2/|w|)^m*(2:ℝ)^j
    refine (integral_mono_of_nonneg (μ:=P)
      (.of_forall fun _ => mul_nonneg (localPower_nonneg ..) (localPower_nonneg ..))
      (integrable_const A) (.of_forall fun _ => mul_le_mul (localPower_le ..) (localPower_one_le ..)
        (localPower_nonneg ..) (by positivity))).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  positivity

theorem PairNames.retime (h : PairNames T a c x y) (γ : Times) :
    PairNames (T.retimeClocks γ) a c x y := by
  constructor
  · exact h.distinct
  · rw [retime_labels]; exact h.nodup
  · rw [retime_labels]; exact h.left
  · rw [retime_labels]; exact h.right
  · rw [retime_labels]; exact h.first
  · rw [retime_labels]; exact h.second
  · rw [retime_shareLeaf]; exact h.localPair
  rw [retime_shareLeaf]; exact h.charged

end
end SKSharp.Heat.Spine
