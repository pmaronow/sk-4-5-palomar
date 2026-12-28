module
public import EnergySpineReadout

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat.Spine
noncomputable section

variable {n : ℕ} {X : Type}
variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

theorem sideKernel_singleton_adapted (u : ClockLevel) (S : Spine X) (a : ClockLevel)
    (hS : S.ordered a) (hu : S.cut a ≤ u) (z : SideOutcome n S) :
    Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal]
      (fun ω => S.sideKernel D μ ω {z}) := by
  induction S generalizing a with
  | hole => exact measurable_const
  | fork q l s r hs =>
    let L := forestKernel D μ q (forestShapeOf l).1 (forestShapeOf l).2
    let R := forestKernel D μ q (forestShapeOf r).1 (forestShapeOf r).2
    let _ : IsMarkovKernel L := forestKernel_markov D μ q _ _
    let _ : IsMarkovKernel R := forestKernel_markov D μ q _ _
    let _ := s.sideKernel_markov D μ
    let _ := forestOutcomeSingleton (S := Configuration n) (forestShapeOf l).1
    let _ := forestOutcomeSingleton (S := Configuration n) (forestShapeOf r).1
    let _ := forestOutcomeSingleton (S := Configuration n) s.sideShape
    let Xq := anisotropicNativeObservation D μ q
    let hXq := measurable_anisotropicNativeObservation D μ q
    have hX := (adapted_anisotropicNativeObservation D μ q).mono
      ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono ((s.le_cut hS.2).trans hu))) le_rfl
    have hL : Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal] (fun ω => L (Xq ω) {z.1}) :=
      (L.measurable_coe (measurableSet_singleton _)).comp hX
    have hR : Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal] (fun ω => R (Xq ω) {z.2.1}) :=
      (R.measurable_coe (measurableSet_singleton _)).comp hX
    have he (ω : AnisotropicDisorderBrownianSample n) :
        (.fork q l s r : Spine X).sideKernel D μ ω {z} =
          L (Xq ω) {z.1} * (R (Xq ω) {z.2.1} * s.sideKernel D μ ω {z.2.2}) := by
      change (L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ s.sideKernel D μ)) ω {z} = _
      rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
        ← show {z.1} ×ˢ {z.2} = {z} from Set.singleton_prod_singleton, Measure.prod_prod,
        ← show {z.2.1} ×ˢ {z.2.2} = {z.2} from Set.singleton_prod_singleton, Measure.prod_prod]
    have hP : Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal]
        (fun ω => L (Xq ω) {z.1} * (R (Xq ω) {z.2.1} * s.sideKernel D μ ω {z.2.2})) :=
      hL.mul (hR.mul (hs q hS.2 hu z.2.2))
    simpa only [he] using hP

theorem sideRead_adapted (u : ClockLevel) (S : Spine X) (a : ClockLevel)
    (hS : S.ordered a) (hu : S.cut a ≤ u) (F : SideOutcome n S → ℝ) :
    Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal]
      (fun ω => ∫ z, F z ∂S.sideKernel D μ ω) := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := S.sideKernel_markov D μ
  have he (ω : AnisotropicDisorderBrownianSample n) :
      (∫ z, F z ∂S.sideKernel D μ ω) = ∑ z, (S.sideKernel D μ ω {z}).toReal * F z :=
    integral_fintype Integrable.of_finite
  rw [show (fun ω => ∫ z, F z ∂S.sideKernel D μ ω) =
    fun ω => ∑ z, (S.sideKernel D μ ω {z}).toReal * F z from funext he]
  exact Finset.measurable_sum _ fun z _ =>
    (S.sideKernel_singleton_adapted D μ u a hS hu z).ennreal_toReal.mul measurable_const

theorem sideRead_bound (S : Spine X) {F : SideOutcome n S → ℝ} {C : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ C) (ω : AnisotropicDisorderBrownianSample n) :
    ‖∫ z, F z ∂S.sideKernel D μ ω‖ ≤ C := by
  let _ := S.sideKernel_markov D μ
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := S.sideKernel D μ ω) (.of_forall hF)

theorem sideRead_sq_le (S : Spine X) (F : SideOutcome n S → ℝ)
    (ω : AnisotropicDisorderBrownianSample n) :
    (∫ z, F z ∂S.sideKernel D μ ω)^2 ≤ ∫ z, F z^2 ∂S.sideKernel D μ ω := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := S.sideKernel_markov D μ
  exact (Even.convexOn_pow (𝕜 := ℝ) (show Even (2:ℕ) from ⟨1, rfl⟩)).map_integral_le
    (by fun_prop) isClosed_univ (.of_forall fun _ => Set.mem_univ _)
      Integrable.of_finite Integrable.of_finite

end
end SKSharp.Heat.Spine
