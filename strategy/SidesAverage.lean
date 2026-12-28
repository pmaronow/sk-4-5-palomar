module
public import SidesTranslate

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

lemma sample_bound (D : Trial) (q : Level) {F : Configuration D.N → Point D → ℝ}
    (h : ∀ i, MemLp (F i) ⊤ (law D)) :
    MemLp (fun ω => ∫ i, F i ω ∂draw D q ω) ⊤ (law D) := by
  simp only [integral_fintype Integrable.of_finite,smul_eq_mul]
  exact memLp_finsetSum _ (fun i _ => Delay.bounded_mul (weight_bound D q i) (h i))

lemma pair_bound (D : Trial) (q : Level)
    {F : Configuration D.N → Configuration D.N → Point D → ℝ}
    (h : ∀ i j, MemLp (F i j) ⊤ (law D)) :
    MemLp (drawPair D q F) ⊤ (law D) :=
  sample_bound D q (F := fun i ω => ∫ j, F i j ω ∂draw D q ω)
    (fun i => sample_bound D q (h i))

lemma translate_pair (D : Trial) (a q : Level) (k : ℕ)
    {K J : Configuration D.N → Configuration D.N → Point D → ℝ}
    (h : ∀ i j ω, K i j ω ≤ 4^k *
      (J i j ω + linear D a k i ω + linear D a k j ω + shiftPower D a q k ω)) (ω : Point D) :
    drawPair D q K ω ≤ 4^k *
      (drawPair D q J ω + axis D a q k ω + axis D a q k ω + shiftPower D a q k ω) := by
  let μ := draw D q ω
  calc
    _ ≤ ∫ i, ∫ j, 4^k * (J i j ω + linear D a k i ω +
        linear D a k j ω + shiftPower D a q k ω) ∂μ ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite fun i =>
        integral_mono Integrable.of_finite Integrable.of_finite fun j => h i j ω
    _ = _ := by
      simp only [μ,drawPair,axis,integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
        integral_const,probReal_univ,one_smul]

lemma shift_bounded (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a q : Level) (k : ℕ) :
    MemLp (shiftPower D a q k) ⊤ (law D) := by
  have h : MemLp (fun ω => ‖x D a ω‖) ⊤ (law D) :=
    MemLp.of_bound (xMeas hN ht a).norm.aestronglyMeasurable 1
      (.of_forall fun ω => by rw [norm_norm]; exact meanNorm _ _ _)
  exact Power.boundedPow ((Power.boundedPow h 2).sub (memLp_const (expectedSelfOverlap D q))).abs _

lemma linear_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (k : ℕ)
    (i : Configuration D.N) : StronglyMeasurable[past D a] (linear D a k i) := by
  let _ : MeasurableSpace (Point D) := past D a
  have ha := Thermal.xAdapted hN ht a
  exact ((ha.inner (𝕜 := ℝ) (measurable_const.sub ha)).abs.pow_const k).stronglyMeasurable

lemma linear_bound (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (k : ℕ) (i : Configuration D.N) :
    MemLp (linear D a k i) ⊤ (law D) := by
  have hm := (linear_known hN ht a k i).mono (pastLe hN ht a)
  refine MemLp.of_bound hm.aestronglyMeasurable ((2:ℝ)^k) ?_
  filter_upwards with ω
  have ha : ‖arm D a i ω‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [unitSpin_norm]; linarith only [meanNorm D a ω])
  rw [Real.norm_eq_abs,linear,abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) k
  exact (mul_le_of_le_one_left (norm_nonneg _) (meanNorm D _ _)).trans ha

end
end SKSharp.Sides
