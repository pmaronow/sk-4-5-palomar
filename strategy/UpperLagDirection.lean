module
public import UpperLagRank
public import UpperLagAverage
public import UpperLagPair

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

def meshDirectionBudget (T u : ℝ) (k : ℕ) : ℝ :=
  2^(k+1)*(3^(k+2)*(10*(k+2).factorial*(432/T)^(k+2)) +
    12^(k+2)*(u*(16*((k:ℝ)+2)))^(k+2))

theorem mesh_direction {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {π : ProbabilityMeasure Level} {K T u : ℝ}
    (hK : 0 ≤ K) (hπ : (π : Measure Level) ≤ ENNReal.ofReal K • levelLength)
    (hu : 0 < u) (hT : 0 < T)
    (hgap : ∀ᵐ q ∂(π : Measure Level), ∃ p : Level, p < q ∧
      (π : Measure Level).real (Ioc p q) ≤ u ∧ T ≤ elapsedClock D p q) (k : ℕ) (b : Bool) :
    (∫ ω, (∫ q, meshDirection b D q (x D q ω) ω ∂(π : Measure Level))^(k+2) ∂law D) ≤
      meshDirectionBudget T u k := by
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let V (q : Level) := x D (meshPast π u q)
  let Ω := Level × Point D
  have hv : Measurable (fun z : Ω => (meshPast π u z.1,z.2)) :=
    ((meshPast_measurable hK hπ u).comp measurable_fst).prodMk measurable_snd
  have hV : Measurable (fun z : Ω => V z.1 z.2) := by
    simpa only [Function.comp_def,V] using (x_joint D).comp hv
  let A (q : Level) (ω : Point D) := meshProjection b D q (V q ω) ω
  let B (q : Level) (ω : Point D) := ‖x D q ω - V q ω‖^2
  have hAm : Measurable (Function.uncurry A) := by
    cases b
    · exact (((hV.inner (𝕜 := ℝ) (residual_uncurry D)).abs.div hV.norm).pow_const 2)
    · have hv' : Measurable (fun z : Ω => (z.1,(V z.1 z.2,z.2))) :=
        measurable_fst.prodMk (hV.prodMk measurable_snd)
      simpa only [Function.comp_def] using! (normalizedCovariance_uncurry D hρ).comp hv'
  have hTm : Measurable (Function.uncurry (fun q ω => meshDirection b D q (x D q ω) ω)) := by
    have hx : Measurable (fun z : Ω => (z.1,(x D z.1 z.2,z.2))) :=
      measurable_fst.prodMk ((x_joint D).prodMk measurable_snd)
    cases b
    · simpa only [Function.comp_def] using! (directionalSquare_joint D).comp hx
    · simpa only [Function.comp_def] using! (conditionalDirectionalSquare_joint D hρ).comp hx
  have hB (q : Level) (ω : Point D) : B q ω ∈ Icc 0 4 :=
    ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (meanNorm D _ _) (meanNorm D _ _))) 2).trans_eq (by norm_num)⟩
  have hX : ∀ᵐ q ∂(π : Measure Level),
      (∫ ω, A q ω^(k+2) ∂law D) ≤ 10*(k+2).factorial*(432/T)^(k+2) := by
    filter_upwards [hgap] with q hq
    obtain ⟨p,hpq,hpu,hpT⟩ := hq
    exact meshProjection_moment hN hρ (meshPast_le hpq.le hpu) hpq hT hpT (k+2) (by omega) b
  have hY := meshPast_increment hN hρ hK hπ hu k
  refine mesh_average (π : Measure Level) (law D) _ A B (k+1) hTm
    (fun q ω => (meshDirection_bound b D q (x D q ω) ω).1) hAm
    (fun q ω => meshProjection_bound b D q (V q ω) ω)
    (((x_joint D).sub hV).norm.pow_const 2) hB ?_ hX hY
  filter_upwards [hgap] with q hq
  obtain ⟨p,hpq,hpu,_⟩ := hq
  exact meshDirection_dom hN hρ ((meshPast_le hpq.le hpu).trans_lt hpq) b

end
end SKSharp.Path
