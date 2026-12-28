module
public import EnergyThermalWeightedFieldReadout
public import EnergyThermalFixedEnvelopes
public import HeatFarFubini

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 890000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

theorem weightedLaterPlant_majorant (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : X → Level)
    (H : X → Sample D → ℝ) {v C E J B R ε : ℝ} {L : StieltjesFunction Level}
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hR : 1 ≤ R) (hε : 0 < ε)
    (hEnd : Moving.Endpoint χ p R)
    (hH : Moving.Weight (Path.law D) χ (fun z (ω : Path.Point D) => H z ω) C E)
    (hJ : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) J)
    (hp : ∀ᵐ z ∂χ, p z ∈ cutoffBand v)
    (ha : ∀ᵐ z ∂χ, Moving.Change L B (fun q => laterScalarWeight D (thermalBeta D) (p z) (max (p z) q))) :
    let ν := (freeMeasure D).restrict (cutoffBand v)
    Moving.Majorant χ (fun z => |weightedLaterPlant D (p z) (H z)|)
      (√J*√(B^2*(24*Moving.payment C E R (∫ q, Moving.scoreRate D q ∂ν) ε))) := by
  intro ν
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have d := Moving.score_control hN ht (show ν ≤ freeMeasure D from Measure.restrict_le_self)
  let a := fun z q => laterScalarWeight D (thermalBeta D) (p z) (max (p z) q)
  have h1 : Moving.Endpoint χ (fun _ : X => (1:Level)) R := Or.inl ⟨1,rfl⟩
  have hOrder : p ≤ᵐ[χ] (fun _ => (1:Level)) := .of_forall fun z => (p z).property.2
  have hY := d.later_cost hH hχ hL hR hε hEnd h1 hOrder (a:=a) ha
  refine (weightedLongitudinal_later_majorant D hN ht p hH hJ hY).mono ?_
  filter_upwards [hH.bounded,hp,ha] with z hh hz haz
  exact le_of_eq (congrArg abs (weightedLaterPlant_read D hN ht (p z) hh.1 hz haz))

theorem weightedLaterTwig_majorant (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : X → Level)
    (H : X → Sample D → ℝ) {v C E J B : ℝ} {L : StieltjesFunction Level}
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hB : 0 ≤ B)
    (hH : Moving.Weight (Path.law D) χ (fun z (ω : Path.Point D) => H z ω) C E)
    (hRaw : ∀ᵐ z ∂χ, Measurable[brownianPast D (p z)] (H z) ∧
      ∃ K : ℝ, ∀ᵐ ω ∂physicalLaw D, ‖H z ω‖ ≤ K)
    (hJ : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) J)
    (hp : ∀ᵐ z ∂χ, p z ∈ cutoffBand v)
    (ha : ∀ᵐ z ∂χ, ∀ t, p z ≤ t →
      Moving.Change L B (fun q => twigScalarWeight D (thermalBeta D) (p z) t (max t q))) :
    let ν := (freeMeasure D).restrict (cutoffBand v)
    Moving.Majorant χ (fun z => |weightedLaterTwig D (p z) (H z)|)
      ((B/2)*(√J*√((C+1)*(24*(∫ q, Moving.scoreRate D q ∂ν))+16^2*E))) := by
  intro ν
  let η := freeMeasure D
  let _ : IsFiniteMeasure η := parisiFreeMeasure_finite D.profile.val D.s
  let d := Moving.score_control hN ht (show ν ≤ freeMeasure D from Measure.restrict_le_self)
  let F := fun t : Level => Moving.total ν L (Path.Y D) t 1
  let f := fun z t =>
    (Ioi (p z)).indicator (fun t => ∫ q in Ioi t,
      twigScalarWeight D (thermalBeta D) (p z) t q*prefixTwig D (p z) t q (H z) ∂η) t
  have hη : η.real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass D le_rfl
  have hF : Measurable (Function.uncurry F) := d.total_fixedRight_measurable L 1
  have hF₀ := d.total_mean_average_le hL 1 η hη
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hPt : ∀ᵐ z ∂χ, ∀ᵐ t ∂η,
      |f z t| ≤ B*√(weightedLongitudinal D (p z) (H z))*√(∫ ω, H z ω*(F t ω)^2 ∂Path.law D) := by
    filter_upwards [hH.bounded,hRaw,hp,ha] with z hz hR hpz hcz
    obtain ⟨hHm,K,hHb⟩ := hR
    refine .of_forall fun t => ?_
    by_cases hpt : t ∈ Ioi (p z)
    · have htV : t ∈ cutoffBand v := (show v ≤ ((p z):ℝ) from hpz).trans hpt.le
      have ht1 : t ≤ (1:Level) := t.property.2
      let a := fun q => twigScalarWeight D (thermalBeta D) (p z) t (max t q)
      let Z := Moving.later ν (Path.Y D) a t 1
      let U := (Path.law D)[longitudinalResidual D (p z)|Path.past D t]
      have ha' : Moving.Change L B a := hcz t hpt.le
      have hZ : MemLp Z ⊤ (Path.law D) := by
        refine MemLp.of_bound (Moving.later_meas d ha' t 1).aestronglyMeasurable (B*16) ?_
        exact .of_forall fun ω => (Real.norm_eq_abs (Z ω)).trans_le
          ((ha'.interval_bound ht1 (d.path_int ω)).trans
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (d.total_abs_le hL t 1 ω)) hB))
      have hU : MemLp U ⊤ (Path.law D) := (directionMemLp hN ht (p z) (p z) ⊤).condExp le_top
      unfold f
      rw [indicator_of_mem hpt,weightedLaterTwig_inner_read D hN ht hpt.le hHm hHb htV ha']
      have hCS := weighted_real_mul_abs_le hz.1 hz.2 hU hZ
      have hHm' : StronglyMeasurable[Path.past D t] (fun ω : Path.Point D => H z ω) :=
        ((hHm.mono (rawPast_le D hN ht (p z)) le_rfl).stronglyMeasurable).mono (Path.pastMono D hpt.le)
      have hC := Moving.cond_square (Path.pastLe hN ht t) hz.1 hz.2 hHm' (directionMemLp hN ht (p z) (p z) ⊤)
      have hV : MemLp (F t) ⊤ (Path.law D) := d.total_mem hL t 1
      have hV' : (∫ ω, H z ω*(Z ω)^2 ∂Path.law D) ≤ B^2*(∫ ω, H z ω*(F t ω)^2 ∂Path.law D) := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hz.1.fun_mul (Power.boundedPow hZ 2)).integrable le_top)
          (((hz.1.fun_mul (Power.boundedPow hV 2)).integrable le_top).const_mul _) ?_
        filter_upwards [hz.2] with ω hω
        have hc := pow_le_pow_left₀ (abs_nonneg (Z ω)) (ha'.interval_bound ht1 (d.path_int ω)) 2
        rw [sq_abs,mul_pow] at hc
        exact (mul_le_mul_of_nonneg_left hc hω).trans_eq (by unfold F Moving.total; ring)
      refine (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt hV')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB]
      unfold weightedLongitudinal longitudinalResidual
      ring
    · unfold f
      rw [indicator_of_notMem hpt,abs_zero]
      positivity
  have h := weightedCutObservable_row_majorant D η hη
    (fun z => weightedLongitudinal D (p z) (H z)) (fun z (ω : Path.Point D) => H z ω)
    hχ hH hB hF (by norm_num : (0:ℝ) < 16) (fun t => d.total_abs_le hL t 1) hF₀ hJ f hPt
  refine ((h.scale (by norm_num : (0:ℝ) ≤ 1/2)).mono (.of_forall fun z => ?_)).enlarge (le_of_eq (by ring))
  change |weightedLaterTwig D (p z) (H z)| ≤ (1/2:ℝ)*|∫ q, f z q ∂η|
  unfold weightedLaterTwig f
  rw [integral_indicator measurableSet_Ioi,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]

end
end SKSharp.Energy
