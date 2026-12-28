module
public import KSpineOutsideLinearity

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X E : Type} [MeasurableSpace E]

theorem SpineTestMeasurable.specialize {F : E → Spine X → ℝ} (hF : SpineTestMeasurable F) (e : E) :
    SpineTestMeasurable (fun _ : Unit => F e) := by
  intro S
  exact (hF S).comp ((measurable_const (a := e)).prodMk measurable_snd)

set_option maxHeartbeats 1100000 in
theorem Spine.outsideTwo_sub_norm_le (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C M : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (x y : X) (a : ClockLevel) (S : Spine X) (f g : Spine X → ℝ)
    (hf : SpineTestMeasurable (fun _ : Unit => f)) (hg : SpineTestMeasurable (fun _ : Unit => g))
    (hB₀ : 0≤B) (hC₀ : 0≤C) (hM₀ : 0≤M) (hB : ∀ P,‖f P‖≤B) (hC : ∀ P,‖g P‖≤C)
    (hM : ∀ P,‖f P-g P‖≤M) :
    ‖S.outside w x a (fun P => P.outside w y a f)-S.outside w x a (fun P => P.outside w y a g)‖≤
      (1+2*b+m)^2*(S.size:ℝ)^2*((S.size+2:ℕ):ℝ)^2*M := by
  let K := (1+2*b+m)*((S.size+2:ℕ):ℝ)^2
  have hK : 0≤K := by dsimp only [K]; positivity [hw.b_nonneg,hw.m_nonneg]
  have hScale (P : Spine X) (hp : P.size≤S.size+2) : (1+2*b+m)*(P.size:ℝ)^2≤K := by
    have hp' : (P.size:ℝ)≤((S.size+2:ℕ):ℝ) := by exact_mod_cast hp
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' 2) (by positivity [hw.b_nonneg,hw.m_nonneg])
  have hfb (P : Spine X) (hp : P.size≤S.size+2) : ‖P.outside w y a f‖≤K*B :=
    (P.outside_bound w hw hB₀ y a f (fun Q _ => hB Q)).trans (mul_le_mul_of_nonneg_right (hScale P hp) hB₀)
  have hgb (P : Spine X) (hp : P.size≤S.size+2) : ‖P.outside w y a g‖≤K*C :=
    (P.outside_bound w hw hC₀ y a g (fun Q _ => hC Q)).trans (mul_le_mul_of_nonneg_right (hScale P hp) hC₀)
  have hfg (P : Spine X) (hp : P.size≤S.size+2) : ‖P.outside w y a f-P.outside w y a g‖≤K*M :=
    (P.outside_sub_norm_le w hw hL hR y a f g hf hg hB₀ hC₀ hM₀ (fun Q _ => hB Q) (fun Q _ => hC Q)
      (fun Q _ => hM Q)).trans (mul_le_mul_of_nonneg_right (hScale P hp) hM₀)
  exact (S.outside_sub_norm_le w hw hL hR x a _ _
    (hf.outside_each w hL hR y a) (hg.outside_each w hL hR y a)
    (mul_nonneg hK hB₀) (mul_nonneg hK hC₀) (mul_nonneg hK hM₀) hfb hgb hfg).trans_eq (by dsimp only [K]; ring)

end
end SKSharp.Heat
