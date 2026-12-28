module
public import SidesDraw
public import LowerTruncateAverage
public import PathSpine

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

def linear (D : Trial) (a : Level) (k : ℕ) (i : Configuration D.N) (ω : Point D) :=
  |⟪x D a ω,arm D a i ω⟫_ℝ|^k

def axis (D : Trial) (a q : Level) (k : ℕ) (ω : Point D) :=
  ∫ i, linear D a k i ω ∂draw D q ω

def shiftPower (D : Trial) (a q : Level) (k : ℕ) (ω : Point D) :=
  |‖x D a ω‖^2 - expectedSelfOverlap D q|^k

def rawPair (D : Trial) (q : Level) (k : ℕ) (i j : Configuration D.N) (_ : Point D) :=
  |overlap D.N i j - expectedSelfOverlap D q|^k

lemma rawPair_eq (D : Trial) (q : Level) (k : ℕ) :
    drawPair D q (rawPair D q k) = sidePair D q 1 k := by
  ext ω
  simp only [drawPair,rawPair,sidePair,div_one]

lemma translate (D : Trial) (a q : Level) (i j : Configuration D.N) (ω : Point D) :
    overlap D.N i j - expectedSelfOverlap D q =
    ⟪arm D a i ω,arm D a j ω⟫_ℝ + ⟪x D a ω,arm D a i ω⟫_ℝ +
      ⟪x D a ω,arm D a j ω⟫_ℝ + (‖x D a ω‖^2 - expectedSelfOverlap D q) := by
  rw [← spin_overlap]
  simp only [arm,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm (unitSpin D i) (x D a ω)]
  ring

lemma fourth_price (k : ℕ) {v x y z u : ℝ} (h : v = x+y+z+u) :
    |v|^k ≤ 4^k * (|x|^k+|y|^k+|z|^k+|u|^k) := by
  have h₁ := LowerTruncation.add_pow_le k (abs_nonneg x) (abs_nonneg y)
  have h₂ := LowerTruncation.add_pow_le k (abs_nonneg z) (abs_nonneg u)
  have h₃ := LowerTruncation.add_pow_le k (add_nonneg (abs_nonneg x) (abs_nonneg y))
    (add_nonneg (abs_nonneg z) (abs_nonneg u))
  have he : |v| ≤ |x|+|y|+(|z|+|u|) := by
    rw [h,add_assoc (x+y)]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  refine ((pow_le_pow_left₀ (abs_nonneg _) he k).trans h₃).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans_eq ?_
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  ring

lemma translate_bounds (D : Trial) (a q : Level) (k : ℕ) (i j : Configuration D.N) (ω : Point D) :
    rawPair D q k i j ω ≤ 4^k *
      (centered D a k i j ω + linear D a k i ω + linear D a k j ω + shiftPower D a q k ω) ∧
    centered D a k i j ω ≤ 4^k *
      (rawPair D q k i j ω + linear D a k i ω + linear D a k j ω + shiftPower D a q k ω) := by
  have h := translate D a q i j ω
  refine ⟨fourth_price k h,?_⟩
  have he : ⟪arm D a i ω,arm D a j ω⟫_ℝ =
      (overlap D.N i j-expectedSelfOverlap D q) + -⟪x D a ω,arm D a i ω⟫_ℝ +
      -⟪x D a ω,arm D a j ω⟫_ℝ + -(‖x D a ω‖^2-expectedSelfOverlap D q) := by linarith
  simpa only [centered,rawPair,linear,shiftPower,abs_neg] using fourth_price k he

end
end SKSharp.Sides
