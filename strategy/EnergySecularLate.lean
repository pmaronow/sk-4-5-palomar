module
public import EnergyWeightedVariance
public import ShortThermalPath
public import EnergyReplacementPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem weighted_projection_mul_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F G H : Ω → ℝ} (hF : MemLp F ⊤ P) (hG : MemLp G ⊤ P)
    (hH : MemLp H ⊤ P) (hHm : StronglyMeasurable[m] H) :
    (∫ ω, H ω*F ω*G ω ∂P) - (∫ ω, H ω*F ω*P[G|m] ω ∂P) =
      ∫ ω, H ω*(F ω-P[F|m] ω)*(G ω-P[G|m] ω) ∂P := by
  let Fm := P[F|m]
  let Gm := P[G|m]
  let Q := fun ω => G ω-Gm ω
  let A := H*Fm
  have hA : MemLp A ⊤ P := hH.fun_mul (hF.condExp le_top)
  have hAm : StronglyMeasurable[m] A := hHm.mul stronglyMeasurable_condExp
  have hQ : MemLp Q ⊤ P := hG.sub (hG.condExp le_top)
  have hHF : MemLp (H*F) ⊤ P := hH.fun_mul hF
  have hGm : MemLp Gm ⊤ P := hG.condExp le_top
  have hQi := hQ.integrable le_top
  have hGmi := (hG.condExp le_top (m:=m)).integrable le_top
  have hQm : P[Q|m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hG.integrable le_top) hGmi m] with ω hw
    change P[G-Gm|m] ω = P[G|m] ω-P[Gm|m] ω at hw
    change P[G-Gm|m] ω = 0
    rw [hw,condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hGmi]
    exact sub_self _
  have hAQ : (∫ ω, A ω*Q ω ∂P) = 0 := calc
    _ = ∫ ω, A ω*P[Q|m] ω ∂P :=
      (integrated_weighted_condExp hm hQi hAm ((hA.fun_mul hQ).integrable le_top)).symm
    _ = ∫ _ : Ω, (0:ℝ) ∂P := integral_congr_ae (hQm.mono fun ω hω => by
      change A ω*P[Q|m] ω = 0
      rw [hω,Pi.zero_apply,mul_zero])
    _ = 0 := integral_zero _ _
  change (∫ ω, H ω*F ω*G ω ∂P) - (∫ ω, H ω*F ω*Gm ω ∂P) =
    ∫ ω, H ω*(F ω-Fm ω)*Q ω ∂P
  have hIG : Integrable (fun ω => H ω*F ω*G ω) P := (hHF.fun_mul hG).integrable le_top
  have hIGm : Integrable (fun ω => H ω*F ω*Gm ω) P := (hHF.fun_mul hGm).integrable le_top
  have hIQ : Integrable (fun ω => H ω*F ω*Q ω) P := (hHF.fun_mul hQ).integrable le_top
  have hIAQ : Integrable (fun ω => A ω*Q ω) P := (hA.fun_mul hQ).integrable le_top
  rw [← integral_sub hIG hIGm]
  have he : (∫ ω, H ω*(F ω-Fm ω)*Q ω ∂P) =
      (∫ ω, H ω*F ω*Q ω ∂P) - (∫ ω, A ω*Q ω ∂P) := by
    rw [← integral_sub hIQ hIAQ]
    apply integral_congr_ae
    exact .of_forall fun ω => by change _ = _ - H ω*Fm ω*Q ω; ring
  rw [he,hAQ,sub_zero]
  exact integral_congr_ae (.of_forall fun ω => by change _ = H ω*F ω*(G ω-Gm ω); ring)

theorem weighted_longitudinal_projection (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p q u : Level} (hpu : p ≤ u) (hqu : q ≤ u)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D u] H) :
    (∫ ω, H ω*Thermal.longitudinalResidual D p ω*Thermal.longitudinalResidual D q ω ∂Path.law D) -
      (∫ ω, H ω*Thermal.longitudinalResidual D p ω*
        (Path.law D)[Thermal.longitudinalResidual D q|Path.past D u] ω ∂Path.law D) =
      ∫ ω, H ω*Thermal.direction D p u ω*Thermal.direction D q u ω ∂Path.law D := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  rw [weighted_projection_mul_eq (Path.pastLe hN hρ u) (Thermal.directionMemLp hN hρ p p ⊤)
    (Thermal.directionMemLp hN hρ q q ⊤) hH hHm]
  apply integral_congr_ae
  filter_upwards [Thermal.directionProjection hN hρ hpu,Thermal.directionProjection hN hρ hqu]
    with ω hp hq
  change Thermal.longitudinalResidual D p ω -
    (Path.law D)[Thermal.longitudinalResidual D p|Path.past D u] ω = _ at hp
  change Thermal.longitudinalResidual D q ω -
    (Path.law D)[Thermal.longitudinalResidual D q|Path.past D u] ω = _ at hq
  rw [hp,hq]

theorem weighted_longitudinal_resolve (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D q] H) :
    (∫ ω, H ω*Thermal.longitudinalResidual D p ω*Thermal.longitudinalResidual D q ω ∂Path.law D) =
      ∫ ω, H ω*Thermal.direction D p q ω*Thermal.longitudinalResidual D q ω ∂Path.law D := by
  have hZ : (Path.law D)[Thermal.longitudinalResidual D q|Path.past D q] =ᵐ[Path.law D] 0 := by
    filter_upwards [Thermal.directionProjection hN hρ (le_rfl (a:=q))] with ω hω
    change Thermal.longitudinalResidual D q ω -
      (Path.law D)[Thermal.longitudinalResidual D q|Path.past D q] ω =
      Thermal.longitudinalResidual D q ω at hω
    change _ = (0:ℝ)
    linarith only [hω]
  have hI : (∫ ω, H ω*Thermal.longitudinalResidual D p ω*
    (Path.law D)[Thermal.longitudinalResidual D q|Path.past D q] ω ∂Path.law D) = 0 := calc
    _ = ∫ _ : Path.Point D, (0:ℝ) ∂Path.law D := integral_congr_ae (hZ.mono fun ω hω => by rw [hω,Pi.zero_apply,mul_zero])
    _ = 0 := integral_zero _ _
  have h := weighted_longitudinal_projection D hN hρ hpq le_rfl hH hHm
  rwa [hI,sub_zero] at h

end
end SKSharp.Energy
