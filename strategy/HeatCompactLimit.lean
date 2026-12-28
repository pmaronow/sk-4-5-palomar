module
public import HeatCompactLaw
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import QuantitativeFollowup.AnisotropicOuterProfileConvergence

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup FourPapersCommon

variable {n : ℕ}

theorem tendsto_transition_integral {L : Type*} {l : Filter L} [l.IsCountablyGenerated]
    (D : AnisotropicSpinModel n) {μ : L → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure}
    (hμ : Tendsto μ l (𝓝 ν)) (g : AnisotropicDisorder n)
    {q r : L → ClockLevel} {Q R : ClockLevel} (hq : Tendsto q l (𝓝 Q)) (hr : Tendsto r l (𝓝 R))
    (hord : ∀ k, q k ≤ r k) (hOrd : Q ≤ R) {x : L → Field n} {y : Field n} (hx : Tendsto x l (𝓝 y))
    (F : L → AnisotropicObservationState n → ℝ) (G : AnisotropicObservationState n → ℝ)
    (hF : ∀ k, Measurable (F k)) (hG : Measurable G) (C : ℝ) (hC : ∀ k z, ‖F k z‖ ≤ C)
    (hlim : ∀ {u : L → Field n} {v : Field n}, Tendsto u l (𝓝 v) →
      Tendsto (fun k => F k (g,u k)) l (𝓝 (G (g,v)))) :
    Tendsto (fun k => ∫ z, F k z ∂anisotropicObservationTransition D (μ k) (q k) (r k) (g,x k)) l
      (𝓝 (∫ z, G z ∂anisotropicObservationTransition D ν Q R (g,y))) := by
  let A (k : L) (W : VectorWienerPath n) := anisotropicObservationNoiseAdvance D (μ k) (q k) (r k) ((g,x k),W)
  let B (W : VectorWienerPath n) := anisotropicObservationNoiseAdvance D ν Q R ((g,y),W)
  have ha (k) : Measurable (A k) :=
    (measurable_anisotropicObservationNoiseAdvance D (μ k) (q k) (r k)).comp (measurable_const.prodMk measurable_id)
  have hb : Measurable B :=
    (measurable_anisotropicObservationNoiseAdvance D ν Q R).comp (measurable_const.prodMk measurable_id)
  have hi (k : L) : (∫ z, F k z ∂anisotropicObservationTransition D (μ k) (q k) (r k) (g,x k)) =
      ∫ W, F k (A k W) ∂vectorWienerMeasure n := by
    rw [anisotropicObservationTransition_apply]
    change (∫ z, F k z ∂(vectorWienerMeasure n).map (A k)) = _
    exact integral_map (ha k).aemeasurable (hF k).aestronglyMeasurable
  have hj : (∫ z, G z ∂anisotropicObservationTransition D ν Q R (g,y)) =
      ∫ W, G (B W) ∂vectorWienerMeasure n := by
    rw [anisotropicObservationTransition_apply]
    change (∫ z, G z ∂(vectorWienerMeasure n).map B) = _
    exact integral_map hb.aemeasurable hG.aestronglyMeasurable
  simp_rw [hi,hj]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun k => ((hF k).comp (ha k)).aestronglyMeasurable)
    (.of_forall fun k => .of_forall fun W => hC k (A k W)) (integrable_const C)
  refine .of_forall fun W => ?_
  have hh (k : L) : ((r k : ClockLevel):ℝ)-((q k : ClockLevel):ℝ) ∈ Icc (0:ℝ) (1-(q k:ℝ)) :=
    ⟨sub_nonneg.mpr (hord k),sub_le_sub_right (r k).property.2 _⟩
  have hH : (R:ℝ)-(Q:ℝ) ∈ Icc (0:ℝ) (1-(Q:ℝ)) :=
    ⟨sub_nonneg.mpr hOrd,sub_le_sub_right R.property.2 _⟩
  have ht : Tendsto (fun k => (r k:ℝ)-(q k:ℝ)) l (𝓝 ((R:ℝ)-(Q:ℝ))) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hr).sub (continuous_subtype_val.continuousAt.tendsto.comp hq)
  exact hlim (tendsto_anisotropicRestartNoiseStatePath_profile_level D hμ g hq hx W ht hh hH)

namespace CompactShape

variable {X : Type}

mutual
  def clockTendsto {L : Type*} (l : Filter L) : (t : CompactShape X) → (L → clocks t) → clocks t → Prop
    | .leaf _, _, _ => True
    | .fork ts, q, Q => Tendsto (fun k => (q k).1) l (𝓝 Q.1) ∧ forestClockTendsto l ts (fun k => (q k).2) Q.2

  def forestClockTendsto {L : Type*} (l : Filter L) : (ts : CompactForestShape X) → (L → forestClocks ts) → forestClocks ts → Prop
    | .nil, _, _ => True
    | .cons t ts, q, Q => clockTendsto l t (fun k => (q k).1) Q.1 ∧ forestClockTendsto l ts (fun k => (q k).2) Q.2
end

mutual
  def clockOrdered (q : ClockLevel) : (t : CompactShape X) → clocks t → Prop
    | .leaf _, _ => True
    | .fork ts, r => q ≤ r.1 ∧ forestClockOrdered r.1 ts r.2

  def forestClockOrdered (q : ClockLevel) : (ts : CompactForestShape X) → forestClocks ts → Prop
    | .nil, _ => True
    | .cons t ts, r => clockOrdered q t r.1 ∧ forestClockOrdered q ts r.2
end

end CompactShape
end
end SKSharp.Heat
