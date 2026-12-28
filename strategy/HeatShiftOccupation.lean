module
public import HeatShiftMotion
public import HeatCubicCellArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology ENNReal

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Path

variable {Z : Type} [MeasurableSpace Z]

theorem measureReal_mono_eventually (μ : Measure Z) [IsFiniteMeasure μ] {s t : Set Z}
    (h : ∀ᵐ z ∂μ,z∈s → z∈t) : μ.real s≤μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

set_option maxHeartbeats 2200000 in

theorem occupied_monotone_increment (χ : Measure Z) [IsFiniteMeasure χ]
    (lo hi u v : Z→ClockLevel) (hu : Measurable u) (hv : Measurable v)
    (hDom : ∀ᵐ z ∂χ,lo z≤u z ∧ u z≤v z ∧ v z≤hi z)
    {e C : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (lo z) (hi z)}≤e)
    (F : ClockLevel→ℝ) (hF : Monotone F) (hF₀ : ∀ q,0≤F q) (hF₁ : ∀ q,F q≤C) :
    (∫ z,(F (v z)-F (u z)) ∂χ)≤e*C := by
  have hC : 0≤C := (hF₀ 0).trans (hF₁ 0)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 C)
  let J : Set (Z×ℝ) := {z | F (u z.1)<z.2 ∧ z.2≤F (v z.1)}
  let f : Z×ℝ→ℝ := J.indicator (fun _ => 1)
  have hJ : MeasurableSet J := (measurableSet_lt (hF.measurable.comp (hu.comp measurable_fst)) measurable_snd).inter
    (measurableSet_le measurable_snd (hF.measurable.comp (hv.comp measurable_fst)))
  have hf : Integrable f (χ.prod μ) := Integrable.of_bound (measurable_const.indicator hJ).aestronglyMeasurable (1:ℝ)
    (.of_forall fun z => by
      unfold f
      by_cases hz : z∈J
      · rw [indicator_of_mem hz,norm_one]
      · rw [indicator_of_notMem hz,norm_zero]; norm_num)
  have hLeft : (∫ z,F (v z)-F (u z) ∂χ)=∫ z,∫ y,f (z,y) ∂μ ∂χ := by
    apply integral_congr_ae
    filter_upwards [hDom] with z hz
    let S := Ioc (F (u z)) (F (v z))
    have hS : S⊆Ioc 0 C := fun y hy => ⟨(hF₀ _).trans_lt hy.1,hy.2.trans (hF₁ _)⟩
    have hEq : (fun y => f (z,y))=S.indicator (fun _ => (1:ℝ)) := rfl
    rw [hEq]
    have hM : MeasurableSet S := measurableSet_Ioc
    rw [show (∫ y,S.indicator (fun _ => (1:ℝ)) y ∂μ)=μ.real S from integral_indicator_one hM]
    unfold μ
    rw [measureReal_def,Measure.restrict_apply hM,inter_eq_left.mpr hS]
    unfold S
    rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (hF hz.2.1))]
  have hY (y : ℝ) : (∫ z,f (z,y) ∂χ)≤e := by
    let S : Set ℝ := {x | ∃ q : ClockLevel,(q:ℝ)=x ∧ y≤F q}
    let U : Set Z := {z | F (u z)<y ∧ y≤F (v z)}
    have hU : MeasurableSet U :=
      (measurableSet_lt (hF.measurable.comp hu) measurable_const).inter
        (measurableSet_le measurable_const (hF.measurable.comp hv))
    have hEq : (fun z => f (z,y))=U.indicator (fun _ => (1:ℝ)) := rfl
    rw [hEq,show (∫ z,U.indicator (fun _ => (1:ℝ)) z ∂χ)=χ.real U from integral_indicator_one hU]
    by_cases hs : S.Nonempty
    · have hLow : ∀ a∈S,(0:ℝ)≤a := by
        rintro a ⟨q,rfl,_⟩
        exact q.property.1
      have hBd : BddBelow S := ⟨0,hLow⟩
      have h0 : 0 ≤ sInf S := le_csInf hs hLow
      have h1 : sInf S≤1 := by
        obtain ⟨x,q,rfl,_⟩ := hs
        exact (csInf_le hBd (show (q:ℝ)∈S from ⟨q,rfl,‹_›⟩)).trans q.property.2
      let q : ClockLevel := ⟨sInf S,⟨h0,h1⟩⟩
      refine (measureReal_mono_eventually χ (t := {z | q∈Icc (lo z) (hi z)}) ?_).trans (hOcc q)
      filter_upwards [hDom] with z hz hzU
      have h0' : (u z:ℝ) ≤ sInf S := by
        apply le_csInf hs
        rintro x ⟨c,rfl,hc⟩
        change u z≤c
        by_contra h
        exact (not_lt_of_ge (hc.trans (hF (le_of_lt (lt_of_not_ge h))))) hzU.1
      have h1' : sInf S≤(v z:ℝ) := csInf_le hBd ⟨v z,rfl,hzU.2⟩
      exact ⟨hz.1.trans h0',h1'.trans hz.2.2⟩
    · have hUempty : U=∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => hs ⟨v z,v z,rfl,hz.2⟩)
      rw [hUempty,measureReal_empty]
      exact measureReal_nonneg.trans (hOcc 0)
  rw [hLeft,integral_integral_swap (f := fun z y => f (z,y)) hf]
  have h := integral_mono_of_nonneg (μ := μ)
    (.of_forall fun y => integral_nonneg fun z => indicator_nonneg (fun _ _ => zero_le_one) (z,y))
    (integrable_const e) (.of_forall hY)
  refine h.trans_eq ?_
  rw [integral_const,smul_eq_mul]
  have hμ : μ.real univ=C := by
    unfold μ
    rw [measureReal_restrict_apply_univ,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hC]
  rw [hμ,mul_comm]

end
end SKSharp.Heat.Placement
