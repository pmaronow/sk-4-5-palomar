module
public import HeatCompactLimit
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper QuantitativeFollowup SpinGlass.AT

variable {E F G : Type} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]

def atomMass (K : Kernel E F) (y : F) (z : E) : ℝ := (K z).real {y}

theorem atomMass_measurable [MeasurableSingletonClass F] (K : Kernel E F) (y : F) : Measurable (atomMass K y) :=
  ENNReal.measurable_toReal.comp (K.measurable_coe (measurableSet_singleton y))

theorem atomMass_norm (K : Kernel E F) [IsMarkovKernel K] (y : F) (z : E) : ‖atomMass K y z‖ ≤ 1 := by
  unfold atomMass
  rw [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg (μ := K z))]
  exact measureReal_le_one

theorem atomMass_comp [Fintype G] [MeasurableSingletonClass G]
    (K : Kernel E F) [IsMarkovKernel K] (J : Kernel F G) [IsMarkovKernel J] (y : G) (z : E) :
    atomMass (J ∘ₖ K) y z = ∫ v, atomMass J y v ∂K z := by
  unfold atomMass
  rw [← integral_indicator_one (measurableSet_singleton y),Kernel.integral_comp Integrable.of_finite]
  simp_rw [integral_indicator_one (measurableSet_singleton y)]

theorem atomMass_prod (K : Kernel E F) [IsMarkovKernel K] (J : Kernel E G) [IsMarkovKernel J] (z : E)
    (y : F × G) : atomMass (K ×ₖ J) y z = atomMass K y.1 z * atomMass J y.2 z := by
  rcases y with ⟨a,b⟩
  unfold atomMass
  rw [Kernel.prod_apply,← singleton_prod_singleton,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

namespace CompactShape

variable {n : ℕ} {X : Type}

theorem terminal_mass (D : AnisotropicSpinModel n) (σ : Configuration n) (z : AnisotropicObservationState n) :
    atomMass (terminal D) σ z = gtStateGibbs (fun _ => 0) (anisotropicEnergyMap D (anisotropicObservationParameter D z)) σ := by
  simp only [atomMass,terminal,anisotropicTerminalSpinKernel,Kernel.comap_apply,
    measureReal_def,finiteStateGibbsKernel_singleton,ENNReal.toReal_ofReal (gtStateGibbs_nonneg _ _ _)]

theorem terminal_mass_tendsto {L : Type*} {l : Filter L} (D : AnisotropicSpinModel n)
    (g : AnisotropicDisorder n) {u : L → Field n} {v : Field n} (hu : Tendsto u l (𝓝 v))
    (σ : Configuration n) :
    Tendsto (fun k => atomMass (terminal D) σ (g,u k)) l (𝓝 (atomMass (terminal D) σ (g,v))) := by
  simp only [terminal_mass]
  have hc : Continuous (fun x : Field n => anisotropicEnergyMap D (anisotropicObservationParameter D (g,x))) := by
    change Continuous (fun x : Field n => anisotropicEnergyMap D
      (anisotropicDisorderInjection n g + anisotropicUnitInput D x))
    have hp : Continuous (fun x : Field n => anisotropicDisorderInjection n g+anisotropicUnitInput D x) :=
      continuous_const.add (anisotropicUnitInput D).continuous
    exact (anisotropicEnergyMap D).continuous.comp hp
  exact ((contDiff_gtStateGibbs (fun _ : Configuration n => 0) σ).continuous.comp hc).continuousAt.tendsto.comp hu

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
mutual
  theorem kernel_mass_tendsto {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
      (D : AnisotropicSpinModel n) {μ : L → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}
      (hμ : Tendsto μ l (𝓝 ν)) (g : AnisotropicDisorder n)
      {q : L → ClockLevel} {Q : ClockLevel} (hq : Tendsto q l (𝓝 Q))
      (t : CompactShape X) {r : L → clocks t} {R : clocks t} (hr : clockTendsto l t r R)
      (hord : ∀ k, clockOrdered (q k) t (r k)) (hOrd : clockOrdered Q t R)
      {x : L → Field n} {y : Field n} (hx : Tendsto x l (𝓝 y)) (σ : Outcome (Configuration n) t) :
      Tendsto (fun k => atomMass (kernel D (μ k) (q k) t (r k)) σ (g,x k)) l
        (𝓝 (atomMass (kernel D ν Q t R) σ (g,y))) := by
    cases t with
    | leaf A =>
      simp only [kernel,atomMass_comp]
      apply tendsto_transition_integral D hμ g hq tendsto_const_nhds
        (fun k => (q k).property.2) Q.property.2 hx
        (fun _ => atomMass (terminal D) σ) (atomMass (terminal D) σ)
        (fun _ => atomMass_measurable _ _) (atomMass_measurable _ _) 1
        (fun _ z => atomMass_norm _ _ z)
      exact fun h => terminal_mass_tendsto D g h σ
    | fork cs =>
      let _ : MeasurableSingletonClass (ForestOutcome (Configuration n) cs) := forestOutcomeSingleton cs
      have hm (k : L) := forestKernel_markov D (μ k) (r k).1 cs (r k).2
      have hM := forestKernel_markov D ν R.1 cs R.2
      have hs : (fun k => atomMass (kernel D (μ k) (q k) (.fork cs) (r k)) σ (g,x k)) =
          (fun k => ∫ z, atomMass (forestKernel D (μ k) (r k).1 cs (r k).2) σ z
            ∂anisotropicObservationTransition D (μ k) (q k) (r k).1 (g,x k)) := by
        funext k
        let _ := hm k
        exact atomMass_comp _ _ _ _
      rw [hs]
      rw [show atomMass (kernel D ν Q (.fork cs) R) σ (g,y) = _ from atomMass_comp _ _ _ _]
      have hr' : Tendsto (fun k => (r k).1) l (𝓝 R.1) ∧ forestClockTendsto l cs (fun k => (r k).2) R.2 := hr
      have hOrd' : Q ≤ R.1 ∧ forestClockOrdered R.1 cs R.2 := hOrd
      have horda (k : L) : q k ≤ (r k).1 ∧ forestClockOrdered (r k).1 cs (r k).2 := hord k
      apply tendsto_transition_integral D hμ g hq hr'.1 (fun k => (horda k).1) hOrd'.1 hx
        (fun k => atomMass (forestKernel D (μ k) (r k).1 cs (r k).2) σ)
        (atomMass (forestKernel D ν R.1 cs R.2) σ) (fun _ => atomMass_measurable _ _) (atomMass_measurable _ _) 1
      · intro k z
        let _ := hm k
        exact atomMass_norm _ _ z
      · intro u v huv
        exact forestKernel_mass_tendsto D hμ g hr'.1 cs hr'.2 (fun k => (horda k).2) hOrd'.2 huv σ
  termination_by structural t

  theorem forestKernel_mass_tendsto {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
      (D : AnisotropicSpinModel n) {μ : L → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}
      (hμ : Tendsto μ l (𝓝 ν)) (g : AnisotropicDisorder n)
      {q : L → ClockLevel} {Q : ClockLevel} (hq : Tendsto q l (𝓝 Q))
      (ts : CompactForestShape X) {r : L → forestClocks ts} {R : forestClocks ts} (hr : forestClockTendsto l ts r R)
      (hord : ∀ k, forestClockOrdered (q k) ts (r k)) (hOrd : forestClockOrdered Q ts R)
      {x : L → Field n} {y : Field n} (hx : Tendsto x l (𝓝 y)) (σ : ForestOutcome (Configuration n) ts) :
      Tendsto (fun k => atomMass (forestKernel D (μ k) (q k) ts (r k)) σ (g,x k)) l
        (𝓝 (atomMass (forestKernel D ν Q ts R) σ (g,y))) := by
    cases ts with
    | nil => exact tendsto_const_nhds
    | cons t ts =>
      have ht (k : L) := kernel_markov D (μ k) (q k) t (r k).1
      have hu (k : L) := forestKernel_markov D (μ k) (q k) ts (r k).2
      have hT := kernel_markov D ν Q t R.1
      have hU := forestKernel_markov D ν Q ts R.2
      have h (k : L) : atomMass (forestKernel D (μ k) (q k) (.cons t ts) (r k)) σ (g,x k) =
          atomMass (kernel D (μ k) (q k) t (r k).1) σ.1 (g,x k) *
          atomMass (forestKernel D (μ k) (q k) ts (r k).2) σ.2 (g,x k) := by
        let _ := ht k
        let _ := hu k
        exact atomMass_prod _ _ _ _
      simp_rw [h]
      rw [show atomMass (forestKernel D ν Q (.cons t ts) R) σ (g,y) = _ from atomMass_prod _ _ _ _]
      have hr' : clockTendsto l t (fun k => (r k).1) R.1 ∧ forestClockTendsto l ts (fun k => (r k).2) R.2 := hr
      have hOrd' : clockOrdered Q t R.1 ∧ forestClockOrdered Q ts R.2 := hOrd
      have horda (k : L) : clockOrdered (q k) t (r k).1 ∧ forestClockOrdered (q k) ts (r k).2 := hord k
      exact (kernel_mass_tendsto D hμ g hq t hr'.1 (fun k => (horda k).1) hOrd'.1 hx σ.1).mul
        (forestKernel_mass_tendsto D hμ g hq ts hr'.2 (fun k => (horda k).2) hOrd'.2 hx σ.2)
  termination_by structural ts
end

theorem spinLaw_mass_integral (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (t : CompactShape X) (q : clocks t) (σ : Outcome (Configuration n) t) :
    (spinLaw D μ a t q).real {σ} =
      ∫ g, anisotropicMeasureOuterWeight D μ a g * atomMass (kernel D μ 0 t q) σ (g,0)
        ∂anisotropicDisorderLaw n := by
  let K := kernel D μ 0 t q
  let P := anisotropicObservationInitialLaw D μ a
  let _ : IsMarkovKernel K := kernel_markov D μ 0 t q
  let _ : MeasurableSingletonClass (Outcome (Configuration n) t) := outcomeSingleton t
  have hκ : (K ∘ₘ P).real {σ} = ∫ z, atomMass K σ z ∂P := by
    rw [Measure.comp_eq_comp_const_apply]
    exact atomMass_comp _ _ _ _
  change (K ∘ₘ P).real {σ} = _
  rw [hκ]
  have hM : Measurable (fun g : AnisotropicDisorder n => (g,(0:Field n))) := measurable_id.prodMk measurable_const
  change (∫ z, atomMass K σ z ∂(anisotropicObservationInitialLaw D μ a)) = _
  rw [anisotropicObservationInitialLaw,integral_map hM.aemeasurable (atomMass_measurable K σ).aestronglyMeasurable]
  exact integral_anisotropicMeasureOuterLaw_weighted D μ a _

set_option maxHeartbeats 1000000 in
theorem spinLaw_mass_tendsto {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
    (D : AnisotropicSpinModel n) {μ : L → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}
    (hμ : Tendsto μ l (𝓝 ν)) (a : ℝ) (t : CompactShape X)
    {q : L → clocks t} {Q : clocks t} (hq : clockTendsto l t q Q)
    (hord : ∀ k, clockOrdered 0 t (q k)) (hOrd : clockOrdered 0 t Q) (σ : Outcome (Configuration n) t) :
    Tendsto (fun k => (spinLaw D (μ k) a t (q k)).real {σ}) l (𝓝 ((spinLaw D ν a t Q).real {σ})) := by
  let _ : MeasurableSingletonClass (Outcome (Configuration n) t) := outcomeSingleton t
  let H (k : L) (g : AnisotropicDisorder n) := atomMass (kernel D (μ k) 0 t (q k)) σ (g,0)
  let J (g : AnisotropicDisorder n) := atomMass (kernel D ν 0 t Q) σ (g,0)
  let F (k : L) (g : AnisotropicDisorder n) := anisotropicMeasureOuterWeight D (μ k) a g * H k g
  let G (g : AnisotropicDisorder n) := anisotropicMeasureOuterWeight D ν a g * J g
  let B (g : AnisotropicDisorder n) := 2*anisotropicOuterExponentialEnvelope D ν a g / anisotropicMeasureOuterPartition D ν a
  have hm (k : L) : AEStronglyMeasurable (F k) (anisotropicDisorderLaw n) :=
    ((measurable_anisotropicMeasureOuterWeight D (μ k) a).mul
      ((atomMass_measurable (kernel D (μ k) 0 t (q k)) σ).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hb : ∀ᶠ k in l, ∀ᵐ g ∂anisotropicDisorderLaw n, ‖F k g‖ ≤ B g := by
    filter_upwards [anisotropicMeasureOuterWeight_profile_eventual_bound D hμ a] with k hk
    refine .of_forall fun g => ?_
    let _ : IsMarkovKernel (kernel D (μ k) 0 t (q k)) := kernel_markov D (μ k) 0 t (q k)
    have hH : ‖H k g‖ ≤ 1 := atomMass_norm (kernel D (μ k) 0 t (q k)) σ (g,0)
    exact (norm_mul _ _).trans_le ((mul_le_mul (hk g) hH (norm_nonneg _)
      (by unfold anisotropicOuterExponentialEnvelope; positivity [anisotropicMeasureOuterPartition_pos D ν a])).trans_eq (mul_one _))
  have hB : Integrable B (anisotropicDisorderLaw n) :=
    ((integrable_anisotropicOuterExponentialEnvelope D ν a).const_mul 2).div_const _
  have hpt (g : AnisotropicDisorder n) : Tendsto (fun k => F k g) l (𝓝 (G g)) :=
    (tendsto_anisotropicMeasureOuterWeight_profile D hμ a g).mul
      (kernel_mass_tendsto D hμ g tendsto_const_nhds t hq hord hOrd tendsto_const_nhds σ)
  have hh := tendsto_integral_filter_of_dominated_convergence B (.of_forall hm) hb hB (.of_forall hpt)
  simp_rw [spinLaw_mass_integral]
  exact hh

theorem spinLaw_moment_tendsto {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
    (D : AnisotropicSpinModel n) {μ : L → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}
    (hμ : Tendsto μ l (𝓝 ν)) (a : ℝ) (t : CompactShape X)
    {q : L → clocks t} {Q : clocks t} (hq : clockTendsto l t q Q)
    (hord : ∀ k, clockOrdered 0 t (q k)) (hOrd : clockOrdered 0 t Q)
    (F : L → Outcome (Configuration n) t → ℝ) (G : Outcome (Configuration n) t → ℝ)
    (hF : ∀ σ, Tendsto (fun k => F k σ) l (𝓝 (G σ))) :
    Tendsto (fun k => ∫ σ, F k σ ∂spinLaw D (μ k) a t (q k)) l (𝓝 (∫ σ, G σ ∂spinLaw D ν a t Q)) := by
  let _ : MeasurableSingletonClass (Outcome (Configuration n) t) := outcomeSingleton t
  have hi (k : L) : (∫ σ, F k σ ∂spinLaw D (μ k) a t (q k)) =
      ∑ σ, (spinLaw D (μ k) a t (q k)).real {σ} * F k σ := by
    let _ := spinLaw_probability D (μ k) a t (q k)
    exact integral_fintype Integrable.of_finite
  have hj : (∫ σ, G σ ∂spinLaw D ν a t Q) = ∑ σ, (spinLaw D ν a t Q).real {σ} * G σ := by
    let _ := spinLaw_probability D ν a t Q
    exact integral_fintype Integrable.of_finite
  simp_rw [hi,hj]
  exact tendsto_finsetSum _ (fun σ _ => (spinLaw_mass_tendsto D hμ a t hq hord hOrd σ).mul (hF σ))

end CompactShape
end
end SKSharp.Heat
