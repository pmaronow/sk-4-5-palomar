module
public import HeatCompact
public import FRSB.MeasureApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {L : Type*} {l : Filter L} [l.IsCountablyGenerated]

theorem tendsto_birth_restrict {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (round : L → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
    (s : L → Set ClockLevel) (S : Set ClockLevel) (hs : ∀ k, MeasurableSet (s k)) (hS : MeasurableSet S)
    (F : L → ClockLevel → ℝ) (G : ClockLevel → ℝ) (hF : ∀ k, Measurable (F k))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ k p, p ∈ s k → ‖F k p‖ ≤ C)
    (hmem : ∀ᵐ p ∂ν, ∀ᶠ k in l, round k p ∈ s k ↔ p ∈ S)
    (hlim : ∀ᵐ p ∂ν, p ∈ S → Tendsto (fun k => F k (round k p)) l (𝓝 (G p))) :
    Tendsto (fun k => ∫ p in s k, F k p ∂ν.map (round k)) l (𝓝 (∫ p in S, G p ∂ν)) := by
  let H (k : L) (p : ClockLevel) := (s k).indicator (F k) (round k p)
  have hH (k : L) : (∫ p in s k, F k p ∂ν.map (round k)) = ∫ p, H k p ∂ν := by
    rw [← integral_indicator (hs k),integral_map (hr k).aemeasurable ((hF k).indicator (hs k)).aestronglyMeasurable]
  have henv (k : L) (p : ClockLevel) : ‖H k p‖ ≤ C := by
    by_cases hp : round k p ∈ s k
    · simpa only [H,indicator_of_mem hp] using hbound k (round k p) hp
    · simp [H,indicator_of_notMem hp,hC]
  simp_rw [hH,← integral_indicator hS]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun k => (((hF k).indicator (hs k)).comp (hr k)).aestronglyMeasurable)
    (.of_forall fun k => .of_forall (henv k)) (integrable_const C)
  filter_upwards [hmem,hlim] with p hp hp'
  by_cases h : p ∈ S
  · rw [indicator_of_mem h]
    exact (hp' h).congr' (hp.mono (fun _ hk => (indicator_of_mem (hk.mpr h) _).symm))
  · rw [indicator_of_notMem h]
    exact tendsto_const_nhds.congr' (hp.mono (fun _ hk => (indicator_of_notMem (fun he => h (hk.mp he)) _).symm))

def birthWindow (terminal : Bool) (a b : ClockLevel) : Set ClockLevel :=
  if terminal then Ioc a b else Ioo a b

theorem birthWindow_measurable (terminal : Bool) (a b : ClockLevel) : MeasurableSet (birthWindow terminal a b) := by
  cases terminal <;> simp [birthWindow,measurableSet_Ioc,measurableSet_Ioo]

omit [l.IsCountablyGenerated] in
theorem eventually_mem_birthWindow (terminal : Bool)
    {A B z : L → ClockLevel} {a b p : ClockLevel} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hz : Tendsto z l (𝓝 p)) (ha : p ≠ a) (hb : p ≠ b) :
    ∀ᶠ k in l, z k ∈ birthWindow terminal (A k) (B k) ↔ p ∈ birthWindow terminal a b := by
  by_cases h₁ : a < p
  · by_cases h₂ : p < b
    · filter_upwards [hA.eventually_lt hz h₁,hz.eventually_lt hB h₂] with k hk₁ hk₂
      cases terminal <;> simp [birthWindow,hk₁,hk₂,hk₂.le,h₁,h₂,h₂.le]
    · have h₂' : b < p := lt_of_le_of_ne (le_of_not_gt h₂) hb.symm
      filter_upwards [hB.eventually_lt hz h₂'] with k hk
      cases terminal <;> simp [birthWindow,not_le_of_gt hk,not_lt_of_ge hk.le,h₂,not_le_of_gt h₂']
  · have h₁' : p < a := lt_of_le_of_ne (le_of_not_gt h₁) ha
    filter_upwards [hz.eventually_lt hA h₁'] with k hk
    cases terminal <;> simp [birthWindow,not_lt_of_ge hk.le,h₁]

theorem tendsto_birthWindow {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hν : ∀ p, ν {p} = 0) (round : L → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (terminal : Bool) {A B : L → ClockLevel} {a b : ClockLevel} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (F : L → ClockLevel → ℝ) (G : ClockLevel → ℝ) (hF : ∀ k, Measurable (F k))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ k p, p ∈ birthWindow terminal (A k) (B k) → ‖F k p‖ ≤ C)
    (hlim : ∀ᵐ p ∂ν, p ∈ birthWindow terminal a b → Tendsto (fun k => F k (round k p)) l (𝓝 (G p))) :
    Tendsto (fun k => ∫ p in birthWindow terminal (A k) (B k), F k p ∂ν.map (round k)) l
      (𝓝 (∫ p in birthWindow terminal a b, G p ∂ν)) := by
  apply tendsto_birth_restrict round hr _ _ (fun _ => birthWindow_measurable _ _ _) (birthWindow_measurable _ _ _)
    F G hF C hC hbound _ hlim
  have ha : ∀ᵐ p ∂ν, p ≠ a := by
    rw [ae_iff]
    simpa using hν a
  have hb : ∀ᵐ p ∂ν, p ≠ b := by
    rw [ae_iff]
    simpa using hν b
  filter_upwards [ha,hb] with p hap hbp
  exact eventually_mem_birthWindow terminal hA hB (hrlim p) hap hbp

def CompactWeights.ofFree (s : ℝ) (ν : Measure ClockLevel) : CompactWeights :=
  ⟨ν,(fun q => s+ν.real (Iio q)),(fun q => s+ν.real (Iic q))⟩

theorem tendsto_freeMass_cdf {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ∀ p, ν {p} = 0)
    (round : L → ClockLevel → ClockLevel) (hr : ∀ k, Measurable (round k))
    (hrlim : ∀ p, Tendsto (fun k => round k p) l (𝓝 p))
    (terminal : Bool) {q : L → ClockLevel} {Q : ClockLevel} (hq : Tendsto q l (𝓝 Q)) :
    Tendsto (fun k => (ν.map (round k)).real (if terminal then Iic (q k) else Iio (q k))) l
      (𝓝 (ν.real (if terminal then Iic Q else Iio Q))) := by
  let S (b : ClockLevel) := if terminal then Iic b else Iio b
  have hm (b : ClockLevel) : MeasurableSet (S b) := by cases terminal <;> simp [S,measurableSet_Iic,measurableSet_Iio]
  have he (μ : Measure ClockLevel) (b : ClockLevel) : (∫ _ in S b, (1:ℝ) ∂μ) = μ.real (S b) := by
    rw [← integral_indicator (hm b)]
    exact integral_indicator_one (hm b)
  change Tendsto (fun k => (ν.map (round k)).real (S (q k))) l (𝓝 (ν.real (S Q)))
  simp_rw [← he]
  apply tendsto_birth_restrict round hr (fun k => S (q k)) (S Q) (fun k => hm (q k)) (hm Q)
    (fun _ _ => 1) (fun _ => 1) (fun _ => measurable_const) 1 zero_le_one (fun _ _ _ => by simp) _
    (.of_forall fun _ _ => tendsto_const_nhds)
  have hn : ∀ᵐ p ∂ν, p ≠ Q := by rw [ae_iff]; simpa using hν Q
  filter_upwards [hn] with p hp
  rcases lt_or_gt_of_ne hp with hl | ht
  · filter_upwards [(hrlim p).eventually_lt hq hl] with k hk
    cases terminal <;> simp [S,hk,hk.le,hl,hl.le]
  · filter_upwards [hq.eventually_lt (hrlim p) ht] with k hk
    cases terminal <;> simp [S,not_le_of_gt hk,not_lt_of_ge hk.le,not_le_of_gt ht,not_lt_of_ge ht.le]

end
end SKSharp.Heat
