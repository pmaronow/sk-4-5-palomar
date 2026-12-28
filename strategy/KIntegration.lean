module
public import KDiagonal

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

theorem continuousAt_moving_primitive {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (F : X → ℝ → ℝ)
    {C : ℝ} (hC : ∀ x t, ‖F x t‖ ≤ C) (hm : ∀ x, Measurable (F x))
    {x₀ : X} (hc : ∀ᵐ t ∂volume, ContinuousAt (fun x => F x t) x₀)
    {b : X → ℝ} (hb : ContinuousAt b x₀) :
    ContinuousAt (fun x => ∫ t in (0:ℝ)..b x, F x t) x₀ := by
  have hi (x : X) (a z : ℝ) : IntervalIntegrable (F x) volume a z :=
    (intervalIntegrable_const (c := C)).mono_fun' (hm x).aestronglyMeasurable (.of_forall (hC x))
  have hf : ContinuousAt (fun x => ∫ t in (0:ℝ)..b x₀, F x t) x₀ :=
    intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => C) (.of_forall fun x => (hm x).aestronglyMeasurable)
      (.of_forall fun x => .of_forall fun t _ => hC x t) intervalIntegrable_const (hc.mono fun _ h _ => h)
  let H (x : X) := ∫ t in b x₀..b x, F x t
  have h0 : H x₀ = 0 := intervalIntegral.integral_same
  have hbound (x : X) : ‖H x‖ ≤ C*|b x-b x₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hC x t)
  have hz : Tendsto (fun x => C*|b x-b x₀|) (𝓝 x₀) (𝓝 0) := by
    have hh : ContinuousAt (fun x => C*|b x-b x₀|) x₀ :=
      (hb.sub (continuousAt_const (y := b x₀))).abs.const_mul C
    simpa only [ContinuousAt,sub_self,abs_zero,mul_zero] using hh
  have hH : ContinuousAt H x₀ := by
    rw [ContinuousAt,h0]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun x => norm_nonneg _) hbound hz
  have he : (fun x => ∫ t in (0:ℝ)..b x, F x t) =
      (fun x => (∫ t in (0:ℝ)..b x₀, F x t)+H x) := by
    funext x
    exact (intervalIntegral.integral_add_adjacent_intervals (hi x 0 (b x₀)) (hi x (b x₀) (b x))).symm
  rw [he]
  exact hf.add hH

theorem continuous_moving_primitive {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (F : X → ℝ → ℝ)
    {C : ℝ} (hC : ∀ x t, ‖F x t‖ ≤ C) (hm : ∀ x, Measurable (F x))
    (hc : ∀ t, Continuous (fun x => F x t)) {b : X → ℝ} (hb : Continuous b) :
    Continuous (fun x => ∫ t in (0:ℝ)..b x, F x t) :=
  continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_moving_primitive F hC hm (.of_forall fun t => (hc t).continuousAt) hb.continuousAt

theorem hasDerivAt_moving_primitive (F : ℝ → ℝ → ℝ) (y : ℝ)
    (hF : ContinuousAt (Function.uncurry F) (y,y))
    (hi : ∀ z a b : ℝ, IntervalIntegrable (F z) volume a b)
    {D : ℝ} (hD : HasDerivAt (fun z => ∫ t in (0:ℝ)..y, F z t) D y) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..z, F z t) (D+F y y) y := by
  have hd := (hasDerivAt_moving_integral (Function.uncurry F) y hF hi).neg
  have he : (fun z => -(∫ t in z..y, (Function.uncurry F) (z,t))) =
      (fun z => ∫ t in y..z, F z t) := by
    funext z
    exact (intervalIntegral.integral_symm (f := F z) (a := z) (b := y)).symm
  change HasDerivAt (fun z => -(∫ t in z..y, (Function.uncurry F) (z,t)))
    (- -F y y) y at hd
  rw [he,neg_neg] at hd
  have hf : (fun z => ∫ t in (0:ℝ)..z, F z t) =
      ((fun z => ∫ t in (0:ℝ)..y, F z t) + fun z => ∫ t in y..z, F z t) := by
    funext z
    exact (intervalIntegral.integral_add_adjacent_intervals (hi z 0 y) (hi z y z)).symm
  rw [hf]
  exact hD.add hd

end
end SKSharp.Scalar
