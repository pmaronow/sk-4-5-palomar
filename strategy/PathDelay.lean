module
public import PathJoint
public import PathCeiling

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def level (u : ℝ) : Level := projIcc 0 1 zero_le_one u

abbrev history (D : Trial) (u : ℝ) := past D (level u)

lemma level_self (u : Level) : level u = u := projIcc_val zero_le_one u
lemma level_mono : Monotone level := monotone_projIcc zero_le_one
lemma history_mono (D : Trial) : Monotone (history D) := (pastMono D).comp level_mono

structure DelayData {T : Type*} [MeasurableSpace T] (D : Trial) (χ : Measure T)
    (t : T → Level) (h L w : ℝ) (n j : ℕ) (B δ : ℝ) : Prop where
  hN : 2 ≤ D.N
  ht : 0 < D.ρ
  hm : Measurable t
  marginal : Delay.Marginal χ (fun z => (t z : ℝ)) L
  hh : 0 ≤ h
  hb : 0 ≤ B
  he : 0 < δ
  clock : ∀ᵐ z ∂χ, let b := level ((t z:ℝ)+h)
    t z < b ∧ |2/w| * riskRadius D (t z) b ((j+1)*(n+2)) ≤ δ
  score : ∀ᵐ z ∂χ, MomentBound (law D) (2*((j+1)*(n+2))) (fun ω => Y D (t z) ω/w) B
  pair : ∀ᵐ z ∂χ, replicaMoment D (t z) w (2*((j+1)*(n+2))) ≤ B^(2*((j+1)*(n+2)))

namespace DelayData

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T}
  [IsFiniteMeasure χ] {t : T → Level} {h L w B δ a : ℝ} {n j : ℕ}

def penalty (n j : ℕ) (a h L B δ : ℝ) :=
  Delay.loss n a ((B+δ)^(j+1)) (((j:ℝ)+1)*δ*(B+δ)^j) h L

variable (d : DelayData D χ t h L w n j B δ)
include d

omit [IsFiniteMeasure χ] in
lemma penalty_pos (ha : 0 < a) : 0 < penalty n j a h L B δ := by
  have := d.hb
  have := d.he
  have := d.hh
  have := d.marginal.bound
  unfold penalty Delay.loss
  positivity

lemma score_gap (ha : 0 < a) :
    MomentBound (law D) (n+2)
      ((fun ω => ∫ z, absScore D (t z) w (j+1) ω ∂χ) -
       (fun ω => ∫ z, partnerScore D (t z) w (j+1) ω ∂χ))
      (2 * penalty n j a h L B δ) := by
  have hf := absScore_joint (χ := χ) D d.hm w (j+1)
  have hg := partnerScore_joint (χ := χ) D d.hm w (j+1)
  have hb := d.hb
  have he := d.he
  have hp := d.penalty_pos ha
  refine ⟨(Delay.average_bounded hf).sub (Delay.average_bounded hg),by positivity,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n+2 ≠ 0)) (pow_nonneg hp.le _))
  refine d.marginal.average (P := law D) (n := n) d.hh ha (by positivity) (by positivity)
    (history_mono D) (fun s => pastLe d.hN d.ht _) hf hg ?_
  filter_upwards [d.clock,d.score] with z hc hs
  have h1 : level ((t z:ℝ)-h) ≤ t z :=
    (level_mono (sub_le_self _ d.hh)).trans_eq (level_self _)
  exact ⟨past D (t z),pastMono D h1,pastMono D hc.1.le,
    nearY d.hN d.ht hc.1 hs hc.2 (partnerScore_cond d.hN d.ht _ _ _)⟩

lemma leaf_moments :
    MomentBound (law D) (n+2) (fun ω => ∫ z, oneLeaf D (t z) w (2*j) ω ∂χ) (B^(2*j)) := by
  refine MomentBound.integrate d.marginal.mass (by omega) (oneLeaf_joint D d.hm w (2*j))
    (pow_nonneg d.hb _) ?_
  filter_upwards [d.pair] with z hz
  have hk : (2*j)*(n+2) ≤ 2*((j+1)*(n+2)) := by rw [mul_assoc,add_mul,one_mul]; omega
  exact (((Xmoment d.hN d.ht d.hb hz).abs.lower hk).power).kernel

omit [IsFiniteMeasure χ] in
lemma leaf_near :
    ∀ᵐ z ∂χ, ∀ l : MeasurableSpace (Point D),
      Delay.Near (law D) n (oneLeaf D (t z) w (j+1))
        ((law D)[oneLeaf D (t z) w (j+1)|l]) ((B+δ)^(j+1)) (((j:ℝ)+1)*δ*(B+δ)^j)
        l (history D ((t z:ℝ)+h)) := by
  filter_upwards [d.clock,d.pair] with z hc hp l
  have h1 : |w⁻¹| ≤ |2/w| := by
    rw [div_eq_mul_inv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_nonneg w⁻¹]
  exact nearX d.hN d.ht hc.1 d.hb hp
    ((mul_le_mul_of_nonneg_right h1 riskRadius_nonneg).trans hc.2) (.refl _ _)

end DelayData

end
end SKSharp.Path
