module
public import SidesTests
public import FlankPatch

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

variable {G : Point D → ℝ}

def Covers (D : Trial) (a b : Level) (G : Point D → ℝ) : Prop :=
  ∀ ω, |‖x D a ω‖^2 - expectedSelfOverlap D a| ≤ G ω ∧
    |‖x D a ω‖^2 - expectedSelfOverlap D b| ≤ G ω ∧
    |⟪x D a ω,x D b ω - x D a ω⟫_ℝ| ≤ G ω

lemma Covers.nonneg (h : Covers D a b G) (ω : Point D) : 0 ≤ G ω :=
  (abs_nonneg _).trans (h ω).1

lemma Covers.axial_le (h : Covers D a b G) (n : ℕ) (ω : Point D) :
    axial D a a n ω ≤ 2^n * (G ω^n + axial D a b n ω) := by
  have he : ⟪x D a ω,residual D a ω⟫_ℝ =
      ⟪x D a ω,x D b ω - x D a ω⟫_ℝ + ⟪x D a ω,residual D b ω⟫_ℝ := by
    rw [← inner_add_right,Path.residual,Path.residual]
    congr 1
    abel
  have ha := (abs_add_le _ _).trans (add_le_add (h ω).2.2
    (le_refl |⟪x D a ω,residual D b ω⟫_ℝ|))
  unfold axial
  rw [he]
  exact (pow_le_pow_left₀ (abs_nonneg _) ha n).trans
    (LowerTruncation.add_pow_le n (h.nonneg ω) (abs_nonneg _))

lemma Covers.test_axial (h : Covers D a b G) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hg : MemLp G ⊤ (law D)) (hk : 2 ≤ k) (hR : riskRadius D a b k ≤ B)
    (hm : Measurable[past D a] H) (hH : MemLp H ⊤ (law D)) (hn : ∀ ω, 0 ≤ H ω) :
    tested D H (axial D a a (2*k)) ≤ 2^(2*k) *
      (tested D H (fun ω => G ω^(2*k)) + tested D H (fun _ => B^(2*k))) := by
  have hp := Power.boundedPow hg (2*k)
  have ha := axial_bound hN ht a b (2*k)
  have hz : tested D H (axial D a b (2*k)) ≤ tested D H (fun _ => B^(2*k)) := by
    rw [test_const]
    exact (projWeighted hN ht hab (Thermal.xAdapted hN ht a) (meanNorm D _) hk
      hm.stronglyMeasurable hH hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ riskRadius_nonneg hR _) (integral_nonneg hn))
  refine (test_mono hH hn (axial_bound hN ht _ _ _) ((hp.add ha).const_mul (2^(2*k)))
    (.of_forall (h.axial_le _))).trans ?_
  rw [test_scale,test_add hH hp ha]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) (by positivity)

lemma test_shift (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hg : MemLp G ⊤ (law D)) (hH : MemLp H ⊤ (law D)) (hn : ∀ ω, 0 ≤ H ω)
    (h : ∀ ω, |‖x D a ω‖^2 - expectedSelfOverlap D q| ≤ G ω) (n : ℕ) :
    tested D H (shiftPower D a q n) ≤ tested D H (fun ω => G ω^n) :=
  test_mono hH hn (shift_bounded hN ht _ _ n) (Power.boundedPow hg n)
    (.of_forall fun ω => pow_le_pow_left₀ (abs_nonneg _) (h ω) n)

end
end SKSharp.Sides
