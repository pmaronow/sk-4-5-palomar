module
public import SX.Long.Statements.TaylorParity

namespace SKSharp.Long.Proofs

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon
open SKSharp.Heat SKSharp.Scalar SKUpper
open scoped Classical

noncomputable section

private theorem speed_bounds (D : SKUpper.Trial) (β : ℝ) (hDβ : D.β = β) (hβ : 0 < β)
    (hρ : D.ρ ∈ Set.Ioo (0:ℝ) 1) :
    0 < SKUpper.scalarSpeed D ∧ SKUpper.scalarSpeed D ≤ β ^ 2 := by
  obtain ⟨h0, h1⟩ := hρ
  have hN : (1:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
  rw [hDβ]
  have hb2 : 0 < β ^ 2 := pow_pos hβ 2
  have hr : 0 ≤ 1 - D.ρ := by linarith
  have hinc : 0 ≤ β ^ 2 * (1 - D.ρ) * ((D.N:ℝ) - 1) / (D.N:ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg hb2.le hr) (sub_nonneg.2 hN)) (by linarith)
  have hinc1 : β ^ 2 * (1 - D.ρ) * ((D.N:ℝ) - 1) / (D.N:ℝ) ≤ β ^ 2 * (1 - D.ρ) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < (D.N:ℝ))]
    nlinarith [mul_nonneg hb2.le hr]
  constructor
  · nlinarith [mul_pos hb2 h0]
  · nlinarith [hinc1]

private theorem odd_square_transition_bound (b t : ℝ) (μ : Paper.ParisiMeasure)
    (s : Paper.Overlap) (hβ : b ≠ 0) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hcoef : 2*b^2+2*b^4 ≤ t) {f : ℝ → ℝ}
    (hodd : Function.Odd f) (hlip : LipschitzWith t.toNNReal f)
    (hbound : ∀ x, ‖f x‖ ≤ 1) :
    SKSharp.Scalar.compactTransition b μ 0 s (fun y => f y ^ 2) 0 ≤ t^3*(s:ℝ) := by
  have htransitionOdd := scalarTransition_odd b hβ μ 0 s hs hlip.continuous.measurable hodd
  have hmean : compactTransition b μ 0 s f 0 = 0 := by
    rw [compactTransition_of_le b μ hs]
    have h := htransitionOdd 0
    simp only [neg_zero] at h
    linarith
  have hcov := compactTransition_covariance_lip_bound b hβ μ 0 s hs hlip hlip
    (B₁ := 1) (B₂ := 1) hbound hbound 0
  have hprod : f*f = fun y => f y ^ 2 := by
    funext y
    simp [pow_two]
  rw [hprod, hmean] at hcov
  have hcov' : |compactTransition b μ 0 s (fun y => f y ^ 2) 0| ≤
      (t:ℝ)^2*(2*b^2+2*b^4)*(s:ℝ) := by
    simpa [Real.coe_toNNReal t ht] using hcov
  have hcoeff : ((t.toNNReal:ℝ)^2)*(2*b^2+2*b^4) ≤ t^3 := by
    rw [Real.coe_toNNReal t ht]
    calc
      t^2*(2*b^2+2*b^4) ≤ t^2*t := mul_le_mul_of_nonneg_left hcoef (sq_nonneg t)
      _ = t^3 := by ring
  calc
    compactTransition b μ 0 s (fun y => f y ^ 2) 0 ≤
        ((t.toNNReal:ℝ)^2)*(2*b^2+2*b^4)*(s:ℝ) := by
      have := le_abs_self (compactTransition b μ 0 s (fun y => f y ^ 2) 0)
      exact this.trans (by simpa only [Real.coe_toNNReal t ht] using hcov')
    _ ≤ t^3*(s:ℝ) := by
      exact mul_le_mul_of_nonneg_right hcoeff hs

public theorem TaylorChildSquare : SKSharp.Long.Taylor.ChildSquareStatement := by
  unfold SKSharp.Long.Taylor.ChildSquareStatement SKSharp.Long.Across
  intro β hβ K R hR
  refine ⟨max 1 (2*β^2+2*β^4), 0, le_max_left _ _, le_rfl, ?_⟩
  refine Filter.Eventually.of_forall ?_
  intro n d hdβ _hK hR' hn t ht hbase hchild
  rw [Real.rpow_zero, mul_one] at ht
  have htcoef : 2*β^2+2*β^4 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by
    linarith [le_max_left (1:ℝ) (2*β^2+2*β^4)]
  have hDβ : d.D.β = β := d.hDB.trans hdβ
  have hspeed := speed_bounds d.D β hDβ (by linarith) d.ht
  have hbpos : 0 < Real.sqrt (SKUpper.scalarSpeed d.D) := Real.sqrt_pos.mpr hspeed.1
  have hbsq : (Real.sqrt (SKUpper.scalarSpeed d.D))^2 = SKUpper.scalarSpeed d.D :=
    Real.sq_sqrt hspeed.1.le
  have hb2 : (Real.sqrt (SKUpper.scalarSpeed d.D))^2 ≤ β^2 := by
    calc
      (Real.sqrt (SKUpper.scalarSpeed d.D))^2 = SKUpper.scalarSpeed d.D := hbsq
      _ ≤ β^2 := hspeed.2
  have hb4 : (Real.sqrt (SKUpper.scalarSpeed d.D))^4 ≤ β^4 := by
    calc
      (Real.sqrt (SKUpper.scalarSpeed d.D))^4 =
          ((Real.sqrt (SKUpper.scalarSpeed d.D))^2)^2 := by ring
      _ ≤ (β^2)^2 := pow_le_pow_left₀ (sq_nonneg _) hb2 2
      _ = β^4 := by ring
  unfold SKSharp.Long.Taylor.ChildSquare
  intro b₀ μ T s keep hsize hfwd hodd f
  have hb₀ : b₀ = Real.sqrt (SKUpper.scalarSpeed d.D) := rfl
  have hμ : μ = SKUpper.imageProfile d.D := rfl
  have hchildT := hchild T s keep hsize hfwd hodd
  rcases hchildT with ⟨hoddF, hlip⟩
  subst b₀
  subst μ
  have hnorm : ∀ x, ‖maskedScalarTree (Real.sqrt (SKUpper.scalarSpeed d.D))
      (SKUpper.imageProfile d.D) s keep T x‖ ≤ 1 :=
    fun x => norm_maskedScalarTree_le_one _ _ s keep T x
  have hcoefb : 2*(Real.sqrt (SKUpper.scalarSpeed d.D))^2+
      2*(Real.sqrt (SKUpper.scalarSpeed d.D))^4 ≤ t := by
    nlinarith [htcoef, hb2, hb4]
  exact odd_square_transition_bound (Real.sqrt (SKUpper.scalarSpeed d.D)) t
    (SKUpper.imageProfile d.D) s hbpos.ne' s.property.1 ht0 hcoefb hoddF hlip hnorm

end
end SKSharp.Long.Proofs
