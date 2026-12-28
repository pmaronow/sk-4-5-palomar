module
public import DelayMarked

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

def Majorant {T : Type*} [MeasurableSpace T] (χ : Measure T) (f : T → ℝ) (C : ℝ) :=
  ∃ g : T → ℝ, Integrable g χ ∧ (∫ z, g z ∂χ) ≤ C ∧
    ∀ᵐ z ∂χ, 0 ≤ g z ∧ f z ≤ g z

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {H : T → Ω → ℝ} {Z : Ω → ℝ} {t : T → ℝ} {a b c L K M C E : ℝ}

variable {F G : T → ℝ}

namespace Majorant

omit [IsFiniteMeasure χ] in
theorem enlarge (h : Majorant χ F K) (hK : K ≤ C) : Majorant χ F C :=
  let ⟨g,hg,h₁,h₂⟩ := h
  ⟨g,hg,h₁.trans hK,h₂⟩

omit [IsFiniteMeasure χ] in
theorem mono (h : Majorant χ F C) (hF : G ≤ᵐ[χ] F) : Majorant χ G C := by
  obtain ⟨g,hg,h₁,h₂⟩ := h
  refine ⟨g,hg,h₁,?_⟩
  filter_upwards [h₂,hF] with z hz hf
  exact ⟨hz.1,hf.trans hz.2⟩

omit [IsFiniteMeasure χ] in
theorem add (h : Majorant χ F C) (h' : Majorant χ G E) :
    Majorant χ (F+G) (C+E) := by
  obtain ⟨f,hf,h₁,h₂⟩ := h
  obtain ⟨g,hg,h₃,h₄⟩ := h'
  refine ⟨f+g,hf.add hg,?_,?_⟩
  · rw [integral_add' hf hg]
    exact add_le_add h₁ h₃
  filter_upwards [h₂,h₄] with z h₅ h₆
  exact ⟨add_nonneg h₅.1 h₆.1,add_le_add h₅.2 h₆.2⟩

omit [IsFiniteMeasure χ] in
theorem scale (h : Majorant χ F C) (ha : 0 ≤ a) :
    Majorant χ (fun z => a * F z) (a*C) := by
  obtain ⟨f,hf,h₁,h₂⟩ := h
  exact ⟨_,hf.const_mul a,(integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h₁ ha),
    h₂.mono fun z h => ⟨mul_nonneg ha h.1,mul_le_mul_of_nonneg_left h.2 ha⟩⟩

omit [IsFiniteMeasure χ] in
theorem bound (h : Majorant χ F C) (hn : 0 ≤ᵐ[χ] F) : (∫ z, F z ∂χ) ≤ C :=
  let ⟨_,hg,h₁,h₂⟩ := h
  (integral_mono_of_nonneg hn hg (h₂.mono fun _ h => h.2)).trans h₁

omit [IsFiniteMeasure χ] in
theorem indicator (h : Majorant χ F C) (s : Set T) : Majorant χ (s.indicator F) C := by
  obtain ⟨g,hg,h₁,h₂⟩ := h
  refine ⟨g,hg,h₁,h₂.mono fun z hz => ⟨hz.1,?_⟩⟩
  by_cases h : z ∈ s
  · rw [Set.indicator_of_mem h]; exact hz.2
  rw [Set.indicator_of_notMem h]
  exact hz.1

theorem constant (h : Delay.Marginal χ t L) (ht : Measurable t) (hab : a ≤ b) (hC : 0 ≤ C) :
    Majorant χ ((t ⁻¹' Ioc a b).indicator (fun _ => C)) (L*(b-a)*C) := by
  have hs := ht (measurableSet_Ioc (a := a) (b := b))
  have hp : χ.real (t ⁻¹' Ioc a b) ≤ L*(b-a) := by
    have hw₀ := h.dominates (Ioc a b)
    rw [Measure.map_apply ht measurableSet_Ioc,Measure.smul_apply,smul_eq_mul] at hw₀
    have hw := hw₀.trans (mul_le_mul_right
      (Measure.restrict_le_self (μ:=volume) (s:=Ioc (0:ℝ) 1) (Ioc a b)) _)
    rw [Real.volume_Ioc] at hw
    have h' := ENNReal.toReal_mono (by finiteness) hw
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h.bound,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h'
    exact h'
  refine ⟨_,(integrable_const C).indicator hs,?_,.of_forall fun z => ⟨?_,le_rfl⟩⟩
  · rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hp hC
  exact Set.indicator_nonneg (fun _ _ => hC) z

end Majorant

end
end SKSharp.Moving
