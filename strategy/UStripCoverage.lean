module
public import URankScheduledGeometry

@[expose] public section

open MeasureTheory Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section

theorem strip_marginal_mass {T : Type*} [MeasurableSpace T]
    {χ : Measure T} [IsFiniteMeasure χ] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p δ : T → ℝ} {E : Set T} {G : Set ℝ} {K H a y : ℝ}
    (hp : Measurable p) (hDom : χ.map p ≤ μ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hCoarse : ∀ x ∈ G, ∀ l u : ℝ, x ∈ Icc l u →
      μ.real (Icc l u) ≤ K*(u-l+H))
    (hE : ∀ᵐ z ∂χ.restrict E, p z ∈ G ∧ p z ≤ y ∧ y ≤ p z+δ z ∧ δ z ≤ 2*a) :
    χ.real E ≤ K*(2*a+H) := by
  let χE := χ.restrict E
  let I := Icc (y-2*a) y
  by_cases h0 : χE = 0
  · rw [← measureReal_restrict_apply_univ,show χ.restrict E = 0 from h0]
    simpa [measureReal_def] using (mul_nonneg hK (add_nonneg (mul_nonneg (by norm_num) ha) hH))
  have hP : ∀ᵐ z ∂χE, p z ∈ G ∧ p z ∈ I := hE.mono fun z hz =>
    ⟨hz.1,by refine ⟨?_,hz.2.1⟩; linarith only [hz.2.2.1,hz.2.2.2]⟩
  have : (ae χE).NeBot := ae_neBot.mpr h0
  obtain ⟨z,hz,hzI⟩ := hP.exists
  let η := χE.map p
  have hη : ∀ᵐ t ∂η, t ∈ I :=
    (ae_map_iff hp.aemeasurable measurableSet_Icc).mpr (hP.mono fun _ h => h.2)
  have hν : η ≤ μ := (Measure.map_mono Measure.restrict_le_self hp).trans hDom
  have hC : μ.real I ≤ K*(2*a+H) := by
    have h := hCoarse (p z) hz _ _ hzI
    have he : y-(y-2*a)+H = 2*a+H := by ring
    rwa [he] at h
  calc
    _ = χE.real univ := (measureReal_restrict_apply_univ E).symm
    _ = η.real univ := by
      dsimp only [η]
      rw [measureReal_def,measureReal_def,Measure.map_apply hp MeasurableSet.univ,preimage_univ]
    _ = (η.restrict I).real univ := by rw [Measure.restrict_eq_self_of_ae_mem hη]
    _ = η.real I := measureReal_restrict_apply_univ I
    _ ≤ μ.real I := ENNReal.toReal_mono (measure_ne_top _ _) (hν I)
    _ ≤ _ := hC

end
end SKSharp.UpperFlank
