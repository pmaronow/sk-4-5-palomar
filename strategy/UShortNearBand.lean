module
public import UShortSelectedBand

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem restrict_integral_loss {X : Type*} [MeasurableSpace X] {ν ζ : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure ζ] (hζ : ζ ≤ ν) {f : X → ℝ} (hf : Integrable f ν)
    (hf₀ : ∀ x, 0 ≤ f x) {E : ℝ} (h : (∫ x,f x ∂ν) ≤ (∫ x,f x ∂ζ)+E) (S : Set X) :
    (∫ x,f x ∂ν.restrict S) ≤ (∫ x,f x ∂ζ.restrict S)+E := by
  let κ := ν-ζ
  have he : κ+ζ=ν := Measure.sub_add_cancel_of_le hζ
  have hκ : κ ≤ ν := by rw [← he]; exact Measure.le_add_right le_rfl
  have hκI := hf.mono_measure hκ
  have hζI := hf.mono_measure hζ
  have hκB : (∫ x,f x ∂κ) ≤ E := by
    have hA := integral_add_measure hκI hζI
    rw [he] at hA
    linarith only [h,hA]
  have hR : (∫ x,f x ∂κ.restrict S) ≤ E :=
    (integral_mono_measure Measure.restrict_le_self (.of_forall hf₀) hκI).trans hκB
  have hA := integral_add_measure (hκI.restrict (s:=S)) (hζI.restrict (s:=S))
  rw [← Measure.restrict_add,he] at hA
  linarith only [hR,hA]

theorem early_near_band_from_near_survivor (O D : Trial) (hρ : 0 < D.ρ) {r A top G L E F X : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hρA : D.ρ = r^2*A)
    (b : ℕ) (far : ℝ) (U : Finset (ℝ×ℝ)) {S : Set Level} (hS : MeasurableSet S)
    (hBase : let ν := (baseBand O D top A b).restrict (hardNear D b far)
      D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D b far)) ≤ D.ρ*integratedVariance D ν+E)
    (hGeom : let H := rankWidth r A
      let ν := baseBand O D top A b
      let ζ := coarseRetainedBand O D top A (width r A) b U
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ν) ≤
        (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ζ)+L*r^2*A^(-(1001/1000:ℝ)))
    (hTail : (∫ q, clipTailAt D (rankWidth r A) q ∂baseBand O D top A b) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hMask : let ζ := (coarseRetainedBand O D top A (width r A) b U).restrict (hardNear D b far)
      D.ρ*integratedVariance D (ζ.restrict Sᶜ) ≤ F)
    (hSurvivor : let ζ := (coarseRetainedBand O D top A (width r A) b U).restrict (hardNear D b far)
      D.ρ*integratedVariance D (ζ.restrict S) ≤ X*r^4*A^(-(1/1000:ℝ))) :
    D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D b far)) ≤
      (X+L+G)*r^4*A^(-(1/1000:ℝ))+(E+F) := by
  let ν := baseBand O D top A b
  let ζ := coarseRetainedBand O D top A (width r A) b U
  let S₀ := hardNear D b far
  let H := rankWidth r A
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D)
    ((baseBand_le O D top A b).2.trans Measure.restrict_le_self)
  have hζ : ζ ≤ ν := coarseRetainedBand_le.trans Measure.restrict_le_self
  let _ : IsFiniteMeasure ζ := isFiniteMeasure_of_le ν hζ
  have hH : 0 ≤ H := by unfold H rankWidth; positivity
  have hClipI : Integrable (clippedPhysicalVarianceAt D (H^2)) ν := by
    apply Integrable.of_bound (clippedPhysicalVariance_measurable D _).aestronglyMeasurable (H^2)
    exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using clipped_nonneg_bound D (sq_nonneg H) q
  have hClip₀ q : 0 ≤ clippedPhysicalVarianceAt D (H^2) q := by
    unfold clippedPhysicalVarianceAt
    exact integral_nonneg fun z => le_min (sq_nonneg _) (sq_nonneg _)
  have hClip := restrict_integral_loss hζ hClipI hClip₀ hGeom S₀
  have hTailI := clipTailAt_integrable D H ν
  have hTail₀ : ∀ q, 0 ≤ clipTailAt D H q := by
    intro q
    unfold clipTailAt
    exact integral_nonneg fun z => by split_ifs <;> positivity
  have hTail' := (integral_mono_measure (Measure.restrict_le_self (μ:=ν) (s:=S₀)) (.of_forall hTail₀) hTailI).trans hTail
  have h := recover_base_variance D hρ hH (ν.restrict S₀) (ζ.restrict S₀) hS hClip hTail' hMask
  have hTherm : D.ρ*(L*r^2*A^(-(1001/1000:ℝ))) ≤ L*r^4*A^(-(1/1000:ℝ)) := by
    rw [hρA]
    exact ordered_tail_scale hr hA le_rfl
  have hTail'' : D.ρ*(G*r^2*A^(-(1001/1000:ℝ))) ≤ G*r^4*A^(-(1/1000:ℝ)) := by
    rw [hρA]
    exact ordered_tail_scale hr hA le_rfl
  change D.ρ*integratedVariance D ((freeMeasure D).restrict S₀) ≤
    D.ρ*integratedVariance D (ν.restrict S₀)+E at hBase
  change D.ρ*integratedVariance D ((ζ.restrict S₀).restrict S) ≤ _ at hSurvivor
  linarith only [hBase,h,hSurvivor,hTherm,hTail'']

end
end SKSharp.UpperFlank
