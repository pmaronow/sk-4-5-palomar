module
public import UTrialObjective
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

open Set MeasureTheory Filter SKUpper

namespace SKSharp
noncomputable section

private theorem timeSumMinimum_mono_on_node {n : ℕ} {β σ ρ : ℝ}
    (hn : 2 ≤ n) (hβ : 1 < β) (D : Trial) (hD : AtTimeSumNode n β σ D)
    (hσρ : σ ≤ ρ) (hρ : ρ ≤ 1) :
    timeSumMinimum n β σ ≤ timeSumMinimum n β ρ := by
  have hσ : σ ∈ Icc (0:ℝ) 1 := hD.2.2.1 ▸ D.timeRange
  have hFloor : scheduledFloor n β ∈ Ioc (0:ℝ) (1/2) := hD.2.2.2 ▸ D.floorRange
  obtain ⟨O,hN,hB,hTime,hS,hOrd⟩ := native.attainment n β ρ (scheduledFloor n β)
    hn hβ ⟨hσ.1.trans hσρ,hρ⟩ hFloor
  let O' := atFieldTime O σ hσ
  have hTest := fieldMinimum_le_trial O'
  have hMono := (native.derivative O).2.1 hσ ⟨hσ.1.trans hσρ,hρ⟩ hσρ
  have hEq := ordinary_fieldMinimum_eq O hOrd
  change fieldMinimum O.N O.β σ O.s ≤ fieldFunctional O.N O.β σ O.s O.profile.val at hTest
  have hEq' : fieldFunctional O.N O.β ρ O.s O.profile.val = fieldMinimum O.N O.β ρ O.s := by
    simpa only [hTime] using hEq.symm
  have h := hTest.trans (hMono.trans_eq hEq')
  simpa only [timeSumMinimum,hN,hB,hTime,hS] using h

theorem paidTrial_transfer {n : ℕ} {β σ ρ : ℝ} (hn : 2 ≤ n) (hβ : 1 < β)
    (D : Trial) (hD : AtTimeSumNode n β σ D) (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hρ : ρ < 1) :
    ∃ E : Trial, AtTimeSumNode n β ρ E ∧
      fieldFunctional E.N E.β E.ρ E.s E.profile.val-timeSumMinimum n β ρ+
        ρ*(β^2/4*defect E) ≤
      (2*ρ/σ)*(fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β σ+
        σ*(β^2/4*defect D)) := by
  have hρ₀ := hσ.trans_le hσρ
  let E := atFieldTime D ρ ⟨hρ₀.le,hρ.le⟩
  have hE : AtTimeSumNode n β ρ E := ⟨hD.1,hD.2.1,rfl,hD.2.2.2⟩
  refine ⟨E,hE,?_⟩
  have hβ₀ := zero_lt_one.trans hβ
  let c := β^2/4
  have hc : 0 < c := div_pos (sq_pos_of_pos hβ₀) (by norm_num)
  have hObj₀ : 0 ≤ fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β σ := by
    have hEq : fieldMinimum D.N D.β D.ρ D.s = timeSumMinimum n β σ := by
      rw [hD.1,hD.2.1,hD.2.2.1,hD.2.2.2]
      rfl
    rw [← hEq]
    exact sub_nonneg.mpr (fieldMinimum_le_trial D)
  have hDef₀ : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hT : fieldFunctional E.N E.β E.ρ E.s E.profile.val-fieldFunctional D.N D.β D.ρ D.s D.profile.val ≤
      (ρ-σ)*(c*defect D) := by
    have hh := (native.secant D).2 (hD.2.2.1.symm ▸ hσ) ρ ⟨hD.2.2.1.symm ▸ hσρ,hρ.le⟩
    rw [hD.2.1,hD.2.2.1] at hh
    simpa only [c,E,atFieldTime,hD.2.1,hD.2.2.1] using hh
  have hAntitone : defect E ≤ defect D := by
    obtain hEq | hlt := hσρ.eq_or_lt
    · have heq : E = D := by
        have hTime : D.ρ = ρ := hD.2.2.1.trans hEq
        unfold E
        cases D
        cases hTime
        rfl
      rw [heq]
    · have hst : D.ρ < ρ := hD.2.2.1.symm ▸ hlt
      have hd := (native.derivative E).2.2 (show E.ρ ∈ Ioo 0 1 from ⟨hρ₀,hρ⟩)
      have hLeft := (native.secant D).1.le_slope_of_hasDerivAt D.timeRange E.timeRange hst hd
      rw [slope_def_field] at hLeft
      change D.β^2/4*defect E ≤
        (fieldFunctional D.N D.β ρ D.s D.profile.val-fieldFunctional D.N D.β D.ρ D.s D.profile.val)/(ρ-D.ρ) at hLeft
      rw [le_div_iff₀ (sub_pos.mpr hst)] at hLeft
      have hL : (c*defect E)*(ρ-σ) ≤
          fieldFunctional E.N E.β E.ρ E.s E.profile.val-fieldFunctional D.N D.β D.ρ D.s D.profile.val := by
        simpa only [c,E,atFieldTime,hD.2.1,hD.2.2.1] using hLeft
      apply le_of_mul_le_mul_left _ hc
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
      exact hL.trans (hT.trans_eq (mul_comm (ρ-σ) (c*defect D)))
  have hMin := timeSumMinimum_mono_on_node hn hβ D hD hσρ hρ.le
  let u := fieldFunctional D.N D.β D.ρ D.s D.profile.val-timeSumMinimum n β σ
  have hu : 0 ≤ u := hObj₀
  have hRate : 1 ≤ 2*ρ/σ := (one_le_div hσ).2 (by linarith only [hσρ,hρ₀])
  have hDu := mul_le_mul_of_nonneg_left hAntitone (show 0 ≤ ρ*c by positivity)
  have hOld : u+2*ρ*(c*defect D) ≤ (2*ρ/σ)*(u+σ*(c*defect D)) := by
    rw [mul_add,show (2*ρ/σ)*(σ*(c*defect D)) = 2*ρ*(c*defect D) by field_simp]
    exact add_le_add_left (le_mul_of_one_le_left hu hRate) _
  have hCut := mul_nonneg hσ.le (mul_nonneg hc.le hDef₀)
  have hRise : fieldFunctional E.N E.β E.ρ E.s E.profile.val-timeSumMinimum n β ρ ≤
      u+(ρ-σ)*(c*defect D) := by unfold u; linarith only [hT,hMin]
  calc
    _ ≤ u+2*ρ*(c*defect D) := by
      change fieldFunctional E.N E.β E.ρ E.s E.profile.val-timeSumMinimum n β ρ+ρ*(c*defect E) ≤ _
      linarith only [hRise,hDu,hCut]
    _ ≤ _ := hOld

end
end SKSharp
