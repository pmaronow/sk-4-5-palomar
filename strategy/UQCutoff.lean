module
public import UWindowPrices
public import UActualOrderedBand

@[expose] public section

open Set MeasureTheory SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem exterior_cutoff_below_top (D : Trial) {top C Δ v u : ℝ}
    (controls : CDFControls D top C Δ)
    (q : Level) (hq : cdf D q ≤ 2*v) (hu : 0 < u)
    (hRange : C*(2*v+Δ)+u+2*Δ ≤ top) :
    ∃ b : Level, q < b ∧ (b:ℝ)-(q:ℝ) = u ∧ (b:ℝ)+2*Δ ≤ top := by
  have hQ := (controls.growth q q.property).trans
    (mul_le_mul_of_nonneg_left (add_le_add hq (le_rfl (a := Δ))) (zero_le_one.trans controls.constant))
  have hT : (q:ℝ)+u+2*Δ ≤ top := by linarith only [hQ,hRange]
  have hb : (q:ℝ)+u ∈ Icc (0:ℝ) 1 := ⟨by positivity [q.property.1],
    by linarith only [hT,controls.width_nonneg,controls.top_mem.2]⟩
  refine ⟨⟨(q:ℝ)+u,hb⟩,?_,?_,hT⟩
  · change (q:ℝ) < (q:ℝ)+u
    linarith only [hu]
  · change (q:ℝ)+u-(q:ℝ) = u
    ring

theorem exterior_cutoff_mass (D : Trial) {top C Δ u : ℝ}
    (controls : CDFControls D top C Δ)
    (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    {q b : Level} (hqb : q ≤ b) (hU : (b:ℝ)-(q:ℝ) ≤ u) (hb : (b:ℝ)+2*Δ ≤ top) :
    (freeMeasure D).real (Ioc q b) ≤ C*(u+Δ) := by
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hν := (actualFree_interval_price D atomless hqb).trans
    (controls.increment q b q.property.1 hqb hb)
  refine (measureReal_mono (μ := freeMeasure D) (Ioc_subset_Icc_self)).trans (hν.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add hU (le_rfl (a := Δ))) (zero_le_one.trans controls.constant)

end
end SKSharp.UpperFlank
