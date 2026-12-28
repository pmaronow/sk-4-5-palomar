module
public import HeatCubicWindow

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

variable {Z : Type} [MeasurableSpace Z]

def pocket (u : Z → ℝ) (s h x : ℝ) : Set Z := {q | |u q-(x+s)|≤h}

theorem pocket_measurable (u : Z → ℝ) (hu : Measurable u) (s h x : ℝ) :
    MeasurableSet (pocket u s h x) :=
  measurableSet_le (hu.sub measurable_const).abs measurable_const

omit [MeasurableSpace Z] in
theorem pocket_slice (u : Z → ℝ) (s h : ℝ) (q : Z) :
    {x : ℝ | q∈pocket u s h x}=Icc (u q-s-h) (u q-s+h) := by
  ext x
  change |u q-(x+s)|≤h ↔ _≤x ∧ x≤_
  rw [abs_le]
  constructor <;> intro H <;> constructor <;> linarith only [H.1,H.2]

theorem movingPocket_integral (u : Z → ℝ) (hu : Measurable u) (s : ℝ)
    {h : ℝ} (hh : 0≤h) (χ : Measure ℝ) [IsFiniteMeasure χ]
    (hχ : χ≤volume) (ν : Measure Z) [IsFiniteMeasure ν] (f : Z → ℝ)
    (hf : Measurable f) (h₀ : ∀ q,0≤f q) {B : ℝ} (hB : ∀ q,f q≤B) :
    (∫ x, ∫ q in pocket u s h x,f q ∂ν ∂χ)≤2*h*∫ q,f q ∂ν := by
  let F (x : ℝ) (q : Z) := (pocket u s h x).indicator f q
  have hF : Measurable (Function.uncurry F) := by
    have hm : MeasurableSet {z : ℝ×Z | |u z.2-(z.1+s)|≤h} :=
      measurableSet_le ((hu.comp measurable_snd).sub (measurable_fst.add_const s)).abs measurable_const
    exact (hf.comp measurable_snd).indicator hm
  have hF₀ (x : ℝ) (q : Z) : 0≤F x q := indicator_nonneg (fun q _ => h₀ q) _
  have hFB (p : ℝ×Z) : ‖Function.uncurry F p‖ ≤ max 0 B := by
    rw [Function.uncurry_apply_pair,Real.norm_of_nonneg (hF₀ p.1 p.2)]
    unfold F
    exact indicator_apply_le' (fun _ => (hB p.2).trans (le_max_right _ _)) (fun _ => le_max_left _ _)
  have hi : Integrable (Function.uncurry F) (χ.prod ν) := Integrable.of_bound hF.aestronglyMeasurable _ (.of_forall hFB)
  have hfI : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun q => by rw [Real.norm_of_nonneg (h₀ q)]; exact hB q)
  have hSlice (q : Z) : (∫ x,F x q ∂χ)≤2*h*f q := by
    let C := Icc (u q-s-h) (u q-s+h)
    have hrepr : (fun x => F x q) = C.indicator (fun _ => f q) := by
      funext x
      have hP : q∈pocket u s h x ↔ x∈C := by
        change x∈{x | q∈pocket u s h x} ↔ _
        rw [pocket_slice]
      unfold F
      by_cases H : x∈C
      · rw [indicator_of_mem (hP.mpr H),indicator_of_mem H]
      · rw [indicator_of_notMem (fun G => H (hP.mp G)),indicator_of_notMem H]
    have hVol : volume.real C = 2*h := by
      change (volume.real (Icc (u q-s-h) (u q-s+h))) = _
      rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
      ring
    have hFin : volume C ≠ ∞ := by
      dsimp only [C]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hC : χ.real C ≤ 2*h := hVol ▸ ENNReal.toReal_mono hFin (hχ C)
    rw [hrepr,integral_indicator measurableSet_Icc,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    exact mul_le_mul_of_nonneg_right hC (h₀ q)
  simp_rw [← integral_indicator (pocket_measurable u hu s h _)]
  change (∫ x,∫ q,F x q ∂ν ∂χ)≤_
  rw [integral_integral_swap hi,← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun q => integral_nonneg fun x => hF₀ x q)
    (hfI.const_mul _) (.of_forall hSlice)

end
end SKSharp.Heat.Cubic
