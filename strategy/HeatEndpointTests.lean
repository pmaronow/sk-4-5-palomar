module
public import HeatCompactRunLimit
public import HeatCompactClip

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape QuantitativeFollowup QuantitativePaper

variable {X : Type} {n : ℕ}

abbrev EndpointObservable (n : ℕ) (X : Type) :=
  (t : CompactShape X) → clocks t → Outcome (Configuration n) t → ℝ

def endpointValue (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (φ : ClockLevel → ClockLevel) (F : EndpointObservable n X) (T : CompactTree X) : ℝ :=
  let d := shapeOf T
  ∫ σ, F d.1 d.2 σ ∂spinLaw D μ a d.1 (mapClocks φ d.1 (clip 0 d.1 d.2))

theorem endpointValue_realize (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (φ : ClockLevel → ClockLevel) (F : EndpointObservable n X) (t : CompactShape X) (q : clocks t) :
    endpointValue D μ a φ F (realize t q) =
      ∫ σ, F t q σ ∂spinLaw D μ a t (mapClocks φ t (clip 0 t q)) := by
  unfold endpointValue
  rw [shapeOf_realize t q]

theorem endpointValue_ordered (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (φ : ClockLevel → ClockLevel) (F : EndpointObservable n X) (t : CompactShape X) (q : clocks t)
    (hq : clockOrdered 0 t q) :
    endpointValue D μ a φ F (realize t q) =
      ∫ σ, F t q σ ∂spinLaw D μ a t (mapClocks φ t q) := by
  rw [endpointValue_realize,clip_eq t _ _ hq]

variable {L : Type*} {l : Filter L} [l.IsCountablyGenerated]

theorem endpointValue_tendsto (D : AnisotropicSpinModel n) (a : ℝ)
    {μs : L → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure} (hμ : Tendsto μs l (𝓝 μ))
    {φ : ClockLevel → ClockLevel} (hm : Monotone φ) (h0 : φ 0 = 0) (hφ : Continuous φ)
    (F : L → EndpointObservable n X) (G : EndpointObservable n X) (t : CompactShape X)
    {q : L → clocks t} {Q : clocks t} (hq : clockTendsto l t q Q)
    (hF : ∀ σ, Tendsto (fun k => F k t (q k) σ) l (𝓝 (G t Q σ))) :
    Tendsto (fun k => endpointValue D (μs k) a φ (F k) (realize t (q k))) l
      (𝓝 (endpointValue D μ a φ G (realize t Q))) := by
  have hc : Continuous (fun q : clocks t => mapClocks φ t (clip 0 t q)) :=
    (continuous_mapClocks hφ t).comp ((continuous_clip t).comp (continuous_const.prodMk continuous_id))
  have he : ∀ q : clocks t, clockOrdered 0 t (mapClocks φ t (clip 0 t q)) := fun q => by
    have h := mapClocks_ordered hm t _ _ (clip_ordered 0 t q)
    rwa [h0] at h
  have hq' : clockTendsto l t (fun k => mapClocks φ t (clip 0 t (q k))) (mapClocks φ t (clip 0 t Q)) :=
    (clockTendsto_iff t _ _).mpr (hc.continuousAt.tendsto.comp ((clockTendsto_iff t _ _).mp hq))
  simp_rw [endpointValue_realize]
  exact spinLaw_moment_tendsto D hμ a t hq' (fun k => he (q k)) (he Q) (fun k => F k t (q k)) (G t Q) hF

def endpointTests (D : AnisotropicSpinModel n) (a : ℝ) {μs : L → Paper.ParisiMeasure}
    {μ : Paper.ParisiMeasure} (hμ : Tendsto μs l (𝓝 μ))
    {φ : ClockLevel → ClockLevel} (hm : Monotone φ) (h0 : φ 0 = 0) (hφ : Continuous φ)
    (F : L → EndpointObservable n X) (G : EndpointObservable n X)
    (hcont : ∀ k t σ, Continuous (fun q => F k t q σ))
    (hB : ∀ m, ∃ C ≥ 0, ∀ k t, t.size ≤ m → ∀ q σ, ‖F k t q σ‖ ≤ C)
    (hF : ∀ t {q : L → clocks t} {Q : clocks t}, clockTendsto l t q Q →
      ∀ σ, Tendsto (fun k => F k t (q k) σ) l (𝓝 (G t Q σ))) : TreeTests l X where
  grid k := endpointValue D (μs k) a φ (F k)
  limit := endpointValue D μ a φ G
  measurable k t := by
    let _ := clockSecondCountable t
    let _ := clockBorel t
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro q
    exact endpointValue_tendsto D a tendsto_const_nhds hm h0 hφ (fun _ => F k) (F k) t
      ((clockTendsto_iff t _ _).mpr tendsto_id) (fun σ => (hcont k t σ).continuousAt.tendsto)
  bounded m := by
    obtain ⟨C,hC,hb⟩ := hB m
    refine ⟨C,hC,fun k t ht => ?_⟩
    have h := size_realize (shapeOf t).1 (shapeOf t).2
    rw [realize_shapeOf] at h
    unfold endpointValue
    let _ := spinLaw_probability D (μs k) a (shapeOf t).1 (mapClocks φ _ (clip 0 _ (shapeOf t).2))
    simpa using norm_integral_le_of_norm_le_const
      (μ := spinLaw D (μs k) a (shapeOf t).1 (mapClocks φ _ (clip 0 _ (shapeOf t).2)))
      (.of_forall (hb k (shapeOf t).1 (h ▸ ht) (shapeOf t).2))
  converge t q Q hq := endpointValue_tendsto D a hμ hm h0 hφ F G t hq (hF t hq)

end
end SKSharp.Heat
