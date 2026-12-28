module
public import SX.Long.Statements.ExteriorMotion

@[expose] public section
open MeasureTheory Filter SKUpper

namespace SKSharp.Long.Exterior
noncomputable section

theorem movement_of_cases (p : PriorStatement) (s : RouteSplitStatement)
    (c : ClassesStatement) (c₀ : IdleStatement) (c₁ : LaterStatement)
    (c₂ : MixedStatement) (c₃ : SeparateStatement) (c₄ : RepeatedStatement)
    (g : PrescribedGainStatement) (c₅ : PrescribedChargeStatement) : MovementPriceStatement := by
  intro d t h w
  have hp := p d t h
  have hi := (s d w h.support).1
  rcases c w with h₀ | h₁ | h₂ | h₃ | h₄ | h₅
  · exact c₀ d t h hp w h₀ hi
  · exact c₁ d t h hp w h₁ hi
  · exact c₂ d t h hp w h₂ hi
  · exact c₃ d t h hp w h₃ hi
  · exact c₄ d t h hp w h₄ hi
  exact c₅ d t h hp w h₅ (g d t h w h₅) hi

theorem residual_of_bounds (s : RouteSplitStatement)
    (a : ErrorBoundStatement) (b : LossBoundStatement) : ResidualPriceStatement := by
  intro d t h w
  have hi := (s d w h.support).2.1
  obtain ⟨hj,hb⟩ := b d t h w
  refine ⟨hi,?_⟩
  obtain ⟨hM,hv,hH,hu,hΔ,hD⟩ := h.scale.pos
  have ht : 160 ≤ t := le_trans (by norm_num) h.scale.large
  have ht' : 0 ≤ t := le_trans (by norm_num) ht
  have h₀ : 0 ≤ 4*t*d.H := by positivity
  have hs := d.D.floorRange.1
  have hc : d.H^2 * paddedDefect d.D ≤ cost d := by
    unfold cost
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ ∫ z, 4*t*d.H*|w.loss d z| ∂d.π := by
      apply integral_mono_ae hi.abs (hj.abs.const_mul _)
      filter_upwards [a d t h w] with z hz
      exact hz.trans (mul_le_mul_of_nonneg_left (le_abs_self _) h₀)
    _ ≤ 4*t*d.H*(40*d.H*paddedDefect d.D) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb h₀
    _ = (160*t)*(d.H^2*paddedDefect d.D) := by ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_right ht ht').trans_eq (sq t).symm) hc
      (by positivity) (sq_nonneg _)

theorem motion_of_prices (s : RouteSplitStatement) (a : ResidualPriceStatement)
    (b : MovementPriceStatement) : MotionStatement := by
  intro d t h w
  obtain ⟨hi,ha⟩ := a d t h w
  obtain ⟨hj,hb⟩ := b d t h w
  rw [(s d w h.support).2.2]
  refine ⟨hi.add hj,?_⟩
  have ht : 2 ≤ t := le_trans (by norm_num) h.scale.large
  have hle : t^2 ≤ t^4 := pow_le_pow_right₀ (le_trans (by norm_num) ht) (by norm_num)
  have hsum : t^2 + t^4 ≤ t^5 := by
    calc
      _ ≤ t^4+t^4 := add_le_add_left hle _
      _ = 2*t^4 := by ring
      _ ≤ t^5 := (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t^4)).trans_eq (by ring)
  calc
    _ ≤ ∫ z, (|w.error d z| + |w.shift d z|) ∂d.π :=
      integral_mono (hi.add hj).abs (hi.abs.add hj.abs) (fun _ => abs_add_le _ _)
    _ ≤ t^2*cost d + t^4*cost d := by
      rw [integral_add hi.abs hj.abs]
      exact add_le_add ha hb
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hsum h.scale.rate.1

theorem motion_of_group (h : MotionPartsStatement) : MotionStatement := by
  obtain ⟨s,a,b,c,p,h₀,h₁,h₂,h₃,h₄,g,h₅⟩ := h
  exact motion_of_prices s (residual_of_bounds s a b)
    (movement_of_cases p s c h₀ h₁ h₂ h₃ h₄ g h₅)

end
end SKSharp.Long.Exterior
