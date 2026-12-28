module
public import SidesReceive
public import FlankClosure

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

def guard (D : Trial) (l r : Level) (W : ℝ) (ω : Point D) :=
  W + 4 * disp D l r ω + 2 * devPeak D l r ω

lemma guard_size (d : Frame D l r π σ W) (hn : 0 < n)
    (hd : MomentBound (law D) n (disp D l r) C)
    (hv : MomentBound (law D) n (devPeak D l r) C) :
    MomentBound (law D) n (guard D l r W) (W+6*C) := by
  have h := (((MomentBound.const (law D) n W).add (hd.scale 4) hn).add (hv.scale 2) hn)
  rw [abs_of_nonneg d.nonneg,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2),show W+4*C+2*C = W+6*C by ring] at h
  exact h

lemma covers (d : Frame D l r π σ W) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    Covers D a b (guard D l r W) := by
  intro ω
  have hS (z) (hz : z ∈ Icc l r) :
      |‖x D z ω‖^2 - expectedSelfOverlap D z| ≤ devPeak D l r ω := by
    rw [← selfOverlap_eq_normSq]
    exact le_devPeak D ω ⟨z,hz⟩
  have hP (z) (hz : z ∈ Icc l r) : ‖x D z ω - x D l ω‖^2 ≤ disp D l r ω :=
    leDisp D ω ⟨z,hz⟩
  have hS₀ := (abs_nonneg _).trans (hS a ha)
  have hD₀ := (sq_nonneg _).trans (hP a ha)
  have ha' := d.bracket ha
  have hb' := d.bracket hb
  have he : ‖x D b ω - x D a ω‖^2 ≤ 4 * disp D l r ω := by
    rw [show x D b ω - x D a ω = (x D b ω - x D l ω) - (x D a ω - x D l ω) by abel]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    linarith only [hP b hb,hP a ha,sq_nonneg (‖x D b ω - x D l ω‖ - ‖x D a ω - x D l ω‖)]
  have he' : 2 * ⟪x D a ω,x D b ω - x D a ω⟫_ℝ =
      ‖x D b ω‖^2 - ‖x D a ω‖^2 - ‖x D b ω - x D a ω‖^2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (x D b ω)]
    ring
  unfold guard
  refine ⟨by linarith only [hS a ha,d.nonneg,hS₀,hD₀],?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [d.width,hS₀,hD₀,ha'.1,ha'.2,hb'.1,hb'.2,
      (abs_le.mp (hS a ha)).1,(abs_le.mp (hS a ha)).2]
  rw [abs_le]
  constructor <;> linarith only [he,he',sq_nonneg (‖x D b ω - x D a ω‖),d.width,
    hS₀,hD₀,d.nonneg,ha'.1,ha'.2,hb'.1,hb'.2,(abs_le.mp (hS a ha)).1,
    (abs_le.mp (hS a ha)).2,(abs_le.mp (hS b hb)).1,(abs_le.mp (hS b hb)).2]

lemma side_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (w : ℝ) (n : ℕ) :
    Measurable[past D a] (sidePair D a w n) := by
  let F := fun σ (z : Branch D) => |(overlap D.N σ z.2 - expectedSelfOverlap D a)/w|^n
  let G := fun z : Branch D => read D a (F z.2) z.1
  refine (read_known hN ht le_rfl (F := G) fun σ => ?_).measurable
  refine (read_known hN ht le_rfl (F := F σ) fun τ => ?_).measurable
  change Measurable[past D a] (fun _ : Point D => |(overlap D.N σ τ - expectedSelfOverlap D a)/w|^n)
  exact measurable_const

end
end SKSharp.Sides
