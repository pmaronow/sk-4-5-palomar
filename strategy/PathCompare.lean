module
public import PathCross

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

lemma split_power (j : ℕ) {x y z c γ : ℝ} (hγ : 0 < γ)
    (he : x = (y+z)/2+c) :
    |x|^(j+1) ≤ (|y|^(j+1)+|z|^(j+1))/2 +
      (j+1:ℝ)*(c^2/γ + γ*|x|^(2*j)) := by
  have hx : |x| ≤ (|y|+|z|)/2+|c| := by
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hc : |x|^j*|c| ≤ c^2/γ + γ*|x|^(2*j) := by
    rw [show 2*j = j*2 by omega,pow_mul,div_add' _ _ _ hγ.ne']
    apply (le_div_iff₀ hγ).mpr
    nlinarith only [sq_nonneg (γ*|x|^j-|c|),sq_abs c,sq_nonneg c,sq_nonneg (γ*|x|^j)]
  have hu := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (j+1:ℝ)*|x|^j)
  have hv := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (j+1:ℝ))
  have hy := Prefix.young j (abs_nonneg x) (abs_nonneg y)
  have hz := Prefix.young j (abs_nonneg x) (abs_nonneg z)
  simp only [pow_succ |x|] at hy hz hu hv ⊢
  linarith only [hu,hv,hy,hz]

def absScore (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :=
  |Y D a ω / w|^j

def partnerScore (D : Trial) (a : Level) (w : ℝ) (j : ℕ) :=
  read D a (fun z => |otherScore D a z / w|^j)

lemma otherScore_bound (D : Trial) (a : Level) (z : Branch D) : |otherScore D a z| ≤ 4 := by
  have h : |⟪x D a z.1,unitSpin D z.2⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [unitSpin_norm,mul_one]; exact meanNorm _ _ _)
  have hm := pow_le_pow_left₀ (norm_nonneg _) (meanNorm D a z.1) 2
  rw [otherScore,abs_le]
  constructor <;> linarith [mean01 D a,abs_le.mp h,sq_nonneg ‖x D a z.1‖]

variable {D : Trial} {a : Level} {γ v : ℝ}

lemma partnerScore_cond (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (w : ℝ) (j : ℕ) :
    partnerScore D a w j =ᵐ[law D] (law D)[absScore D a w j|past D a] := by
  have hm (σ : Configuration D.N) : StronglyMeasurable[past D a]
      (fun ω => |otherScore D a (ω,σ)/w|^j) := by
    let _ : MeasurableSpace (Point D) := past D a
    have h := Thermal.xAdapted hN ht a
    exact (((((measurable_const.mul (h.inner (𝕜 := ℝ) (measurable_const (a := unitSpin D σ)))).sub
      (h.norm.pow_const (2:ℕ))).sub measurable_const).div_const w).abs.pow_const j).stronglyMeasurable
  refine redraw hN ht (F := fun z => |otherScore D a z/w|^j) hm (fun σ => ?_)
  refine MemLp.of_bound ((hm σ).mono (pastLe hN ht a)).aestronglyMeasurable
    ((4/|w|)^j) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |otherScore D a (ω,σ)/w|^j),abs_div]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (otherScore_bound _ _ _) (abs_nonneg _)) _

theorem oneLeaf_compare (ht : 0 < D.ρ) (hv : 0 < v) (ha : v ≤ cdf D a)
    (hγ : 0 < γ) (w : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂law D, oneLeaf D a w (j+1) ω ≤
      (absScore D a w (j+1) ω + partnerScore D a w (j+1) ω)/2 +
      (j+1:ℝ)*((v*w^2*γ)⁻¹ * innovation D a ω + γ * oneLeaf D a w (2*j) ω) := by
  filter_upwards [cross_le D ht a] with ω hω
  have hs (σ : Configuration D.N) := split_power j (x := X D a (ω,σ)/w)
    (y := Y D a ω/w) (z := otherScore D a (ω,σ)/w) (c := cross D a (ω,σ)/w) hγ (by
      rw [X_eq_scores]; ring)
  unfold oneLeaf partnerScore read absScore
  refine (integral_mono (μ := draw D a ω) Integrable.of_finite Integrable.of_finite hs).trans ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_div,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul,integral_div]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  simp_rw [div_pow,integral_div]
  let c := read D a (fun z => cross D a z ^ 2) ω
  have hc : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
  have h : v*c ≤ innovation D a ω := (mul_le_mul_of_nonneg_right ha hc).trans hω
  change c/w^2/γ ≤ _
  have h' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hv).mpr
    ((mul_comm _ _).trans_le h)) (by positivity : 0 ≤ (w^2 * γ)⁻¹)
  convert h' using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

end
end SKSharp.Path
