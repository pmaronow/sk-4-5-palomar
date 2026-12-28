module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
public import SKUpper.Assemblies.III.TaylorFourthNativeCellsV2
public import SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
public import SKUpper.Marked.RankedSchedule
import all SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
import SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.Clocks
import SKUpper.Marked.GenealogyAttach
import SKUpper.Marked.ClusterExitGeometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import QuantitativeFollowup.FollowupVariationalSourceFacts
import all SKUpper.Assemblies.III.TaylorOverlapTransport
import Batteries.Tactic.OpenPrivate

noncomputable section

open FourPapersCommon MeasureTheory Set Filter QuantitativePaper
open scoped BigOperators ENNReal Topology Classical
namespace SKUpper

open private source_axis_jet_derivative eqOn_iteratedDerivWithin_of_derivatives
  source_face_left source_face_right from SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates
open private physical_replica_pair_law from SKUpper.Assemblies.III.TaylorOverlapTransport

open QuantitativeFollowup

private def fourthCharge (D : Trial) (q : Level) : ℝ :=
  momentPower D q .overlap 4 + (D.N : ℝ)⁻¹ ^ 4

private theorem fourthCharge_pos (D : Trial) (q : Level) : 0 < fourthCharge D q :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
    (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr D.positiveSize)) _)

private theorem fourthCharge_continuous (D : Trial) (ht : 0 < D.ρ) :
    Continuous (fourthCharge D) := by
  have htime : oldTime D < 1 := sub_lt_self _ ht
  let S := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' htime
  let f : Level × (Configuration D.N × Configuration D.N) → ℝ := fun z =>
    |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D z.1| ^ 4
  have hf : Continuous f :=
    (((continuous_of_discreteTopology (f := Function.uncurry (overlap D.N))).comp continuous_snd).sub
      ((continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp
        continuous_fst)).abs.pow _
  have heq (q : Level) : momentPower D q .overlap 4 =
      ∫ u, f (q, u) ∂(anisotropicBinarySpinProbability S D.profile.val D.s q : Measure _) := by
    rw [← physical_replica_pair_law D htime]
    exact (integral_map (μ := replicaLaw D q) measurable_snd.aemeasurable
      (measurable_of_finite (fun u => f (q, u))).aestronglyMeasurable).symm
  unfold fourthCharge
  simp only [heq]
  exact (continuous_integral_probability_family f hf _
    (continuous_anisotropicBinarySpinProbability_split S D.profile.val D.s)).add continuous_const

private theorem fourthCharge_rankIntegral (D : Trial) (ht : 0 < D.ρ) :
    (∫ r : Fin 1 → ℝ, fourthCharge D (freeQuantile D (r 0)) ∂taylorCreationRankLawV2 D 1) =
      ∫ q, fourthCharge D q ∂freeMeasure D := by
  have hm : Measurable (fun r : Fin 1 → ℝ => freeQuantile D (r 0)) :=
    (parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply 0)
  have hm' : (taylorCreationRankLawV2 D 1).map (fun r => freeQuantile D (r 0)) =
      freeMeasure D := by
    rw [taylorCreationRankLaw_mapV2]
    simp
  rw [← integral_map hm.aemeasurable (fourthCharge_continuous D ht).measurable.aestronglyMeasurable,
    hm']

private theorem fourthCharge_cell {D : Trial} {p q : Level} (ht : 0 < D.ρ)
    {C v : ℝ} (hC : 0 ≤ C)
    (hv : |v| ≤ C * (fourthCharge D p + fourthCharge D q +
      ∫ r, fourthCharge D r ∂freeMeasure D)) :
    ∃ cell : TaylorFourthNativeCellV2 D p q (2 * C),
      v = ∫ r, cell.payoff r ∂taylorCreationRankLawV2 D cell.rankCount := by
  let μ := taylorCreationRankLawV2 D 1
  let occ : Fin 4 → Fin 2 ⊕ Fin 1 := ![.inl 0, .inl 1, .inr 0, .inr 0]
  let meet : (Fin 1 → ℝ) → Fin 4 → Level :=
    fun r i => Sum.elim (![p,q] : Fin 2 → Level) (fun a => freeQuantile D (r a)) (occ i)
  let a := fourthCharge D p + fourthCharge D q
  let g (r : Fin 1 → ℝ) := fourthCharge D (freeQuantile D (r 0))
  let pay := fun r => a + g r + g r
  let m := ∫ r, pay r ∂μ
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hi : Integrable (fourthCharge D) (freeMeasure D) :=
    (integrable_overlapMoment D ht 4).add (integrable_const _)
  have hgi : Integrable g μ := taylorCreationRank_integrableV2 0 hi
  have heq (r : Fin 1 → ℝ) : (∑ i : Fin 4, fourthCharge D (meet r i)) = pay r := by
    rw [Fin.sum_univ_four]
    rfl
  have hmass : μ.real univ = 1 - D.s := by
    change (Measure.pi (fun _ : Fin 1 => freeRanks D.s)).real univ = _
    let _ := Marked.freeRanks_finite D
    rw [Measure.real, Measure.pi_univ, Fin.prod_univ_one,
      freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  have hm : m = (1 - D.s) * a + (∫ r, fourthCharge D r ∂freeMeasure D) +
      (∫ r, fourthCharge D r ∂freeMeasure D) := by
    have hsum : Integrable (fun r => a + g r) μ := (integrable_const a).add hgi
    change (∫ r, (fun r => a + g r) r + g r ∂μ) = _
    rw [integral_add hsum hgi, integral_add (f := fun _ => a) (integrable_const a) hgi,
      integral_const, smul_eq_mul, hmass]
    change (1 - D.s) * a + (∫ r, fourthCharge D (freeQuantile D (r 0)) ∂μ) +
      (∫ r, fourthCharge D (freeQuantile D (r 0)) ∂μ) = _
    rw [fourthCharge_rankIntegral D ht]
  have ha : 0 < a := add_pos (fourthCharge_pos _ _) (fourthCharge_pos _ _)
  have hb : 0 ≤ ∫ r, fourthCharge D r ∂freeMeasure D :=
    integral_nonneg fun r => (fourthCharge_pos D r).le
  have hmpos : 0 < m := by
    rw [hm]
    have h : 0 < 1 - D.s := by linarith [D.floorRange.2]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h ha) hb) hb
  have hdom : a + ∫ r, fourthCharge D r ∂freeMeasure D ≤ 2 * m := by
    rw [hm]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr D.floorRange.2)]
  have hratio : |v / m| ≤ 2 * C := by
    rw [abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
    exact hv.trans ((mul_le_mul_of_nonneg_left hdom hC).trans_eq (by ring))
  let cell : TaylorFourthNativeCellV2 D p q (2 * C) := {
    rankCount := 1
    occurrence := occ
    meet := meet
    provenance := Eventually.of_forall fun _ _ => rfl
    payoff := fun r => v / m * pay r
    measurablePayoff := by
      have hg : Measurable g := (fourthCharge_continuous D ht).measurable.comp
        ((parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply 0))
      exact ((measurable_const.add hg).add hg).const_mul _
    fixedHistoryBound := Eventually.of_forall fun r => by
      change |v / m * pay r| ≤ 2 * C * ∑ i : Fin 4, fourthCharge D (meet r i)
      have hp : 0 ≤ pay r := by
        rw [← heq]
        exact Finset.sum_nonneg fun i _ => (fourthCharge_pos D (meet r i)).le
      rw [heq, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right hratio hp }
  refine ⟨cell, ?_⟩
  change v = ∫ r, (v / m) * pay r ∂μ
  rw [integral_const_mul, show (∫ r, pay r ∂μ) = m from rfl, div_mul_cancel₀ _ hmpos.ne']

private theorem cdf_order_quantile {μ ν : Paper.ParisiMeasure}
    (h : ∀ x, Paper.parisiCDF μ x ≤ Paper.parisiCDF ν x) (s w : ℝ) :
    parisiFreeQuantile ν s w ≤ parisiFreeQuantile μ s w := by
  change parisiQuantile ν (s+w) ≤ parisiQuantile μ (s+w)
  exact (parisiQuantile_le_iff _ _ _ (parisiQuantile_mem _ _)).2
    ((quantileLevel_le_parisiCDF_quantile _ _).trans (h _))

private theorem continuous_integral_free_eq (D : Trial) {μ : Paper.ParisiMeasure}
    (hμ : μ ∈ scalarFloor D.s) {F : Level → ℝ} (hF : Continuous F) :
    (∫ w, F (parisiFreeQuantile μ D.s w) ∂freeRanks D.s) =
      (∫ q, F q ∂(μ : Measure Level)) - D.s * F zeroOverlap := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  rw [← integral_map (parisiFreeQuantile_measurable μ D.s).aemeasurable
    hF.measurable.aestronglyMeasurable,
    show (freeRanks D.s).map (parisiFreeQuantile μ D.s) = _ from
      parisiFreeQuantile_printed_open_map μ D.s,
    integral_root_add_free μ D.s hs hμ F hF]
  ring

private theorem no_terminal_atom_of_minimality (D : Trial) (hρ : 0 < D.ρ)
    (C : ℝ → ℝ) (hC : Measurable C) (hCr : ∀ w ∈ Ioo 0 (1-D.s), C w ∈ Icc 0 1)
    (hmin : ∀ ν : Profile D.s, centerObjective D C D.profile ≤ centerObjective D C ν) :
    freeMeasure D {1} = 0 := by
  let μ := D.profile.val
  have ht : oldTime D < 1 := sub_lt_self _ hρ
  let G := vectorOverlapDeficit (n := D.N) μ D.β (oldTime D) D.s (oldTimeBound D)
  let F (x : ℝ) := 2 * G x + (1 - x)^2
  let M := vectorMeanOverlapReal (n := D.N) μ D.β (oldTime D) D.s (oldTimeBound D)
  have hG := (localization_deficit_source (n := D.N) μ D.β (oldTime D) D.s
    D.positiveBeta.ne' ht).2.1
  have hF (x : ℝ) : HasDerivAt F (4*x - 2*M x - 2) x := by
    convert ((hG x).const_mul 2).add (((hasDerivAt_const x (1 : ℝ)).sub
      (hasDerivAt_id x)).pow 2) using 1
    · funext y
      rfl
    · change 4*x - 2*M x - 2 = 2*(x-M x) + (2:ℝ)*(1-x)^1*(0-1)
      ring
  have hM : Continuous M := continuous_vectorMeanOverlapReal μ D.β (oldTime D) D.s (oldTimeBound D)
  have hM1 : M 1 < 1 := by
    unfold M vectorMeanOverlapReal
    rw [projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    exact vectorMeanOverlap_one_lt_one D.positiveSize _ _ _ _ _
  have hf' : Continuous (fun x : ℝ => 4*x - 2*M x - 2) := by fun_prop
  have hn : {x : ℝ | 0 < 4*x - 2*M x - 2} ∈ 𝓝 (1 : ℝ) :=
    (isOpen_lt continuous_const hf').mem_nhds (by dsimp; linarith)
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp hn
  let r : Level := ⟨1 - min (ε/2) (1/2), by
    have hp : 0 < min (ε/2) (1/2) := lt_min (by positivity) (by norm_num)
    have hu := min_le_right (ε/2) (1/2)
    constructor <;> linarith⟩
  have hr : (r : ℝ) < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have hm : StrictMonoOn F (Icc (r : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hF x).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hF x).deriv]
    apply hsmall
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx'.2)]
    have hlow : (r : ℝ) ≤ x := hx'.1
    change 1 - min (ε/2) (1/2) ≤ x at hlow
    linarith [min_le_left (ε/2) (1/2)]
  let cap : Level → Level := fun x => min r x
  have hcap : Continuous cap := continuous_const.min continuous_id
  have hcap0 : cap zeroOverlap = zeroOverlap := min_eq_right bot_le
  let ν : Paper.ParisiMeasure := ⟨(μ : Measure Level).map cap, (Measure.isProbabilityMeasure_map_iff hcap.measurable.aemeasurable).2 inferInstance⟩
  have hν : ν ∈ scalarFloor D.s := by
    rw [mem_scalarFloor_iff] at ⊢
    change D.s ≤ ((μ : Measure Level).map cap).real {zeroOverlap}
    rw [Measure.real, Measure.map_apply hcap.measurable (measurableSet_singleton _)]
    have hle := ((mem_scalarFloor_iff _ _).mp D.profile.property)
    exact hle.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (by intro x hx; simpa [mem_singleton_iff.mp hx] using hcap0)))
  have hνcdf (x : ℝ) : Paper.parisiCDF μ x ≤ Paper.parisiCDF ν x := by
    unfold Paper.parisiCDF
    change ENNReal.toReal ((μ : Measure Level) _) ≤ ENNReal.toReal (((μ : Measure Level).map cap) _)
    have hset : MeasurableSet {z : Level | (z : ℝ) ≤ x} := measurable_subtype_coe measurableSet_Iic
    rw [Measure.map_apply hcap.measurable hset]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz =>
      (show (cap z : ℝ) ≤ (z : ℝ) from min_le_right _ _).trans hz)
  let mix := Paper.parisiMix μ ν
  have hmixed (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : mix a ∈ scalarFloor D.s := by
    have h0 := scalarFloor_cdf_lower D.profile.property (show (0 : ℝ) ≤ 0 from le_rfl)
    have h1 := scalarFloor_cdf_lower hν (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [mem_scalarFloor_iff, zeroMass_eq_parisiCDF_zero, Paper.parisiCDF_mix _ _ _ _ ha]
    nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr h0)]
  let B (x : Level) : ℝ := (1 - (x : ℝ))^2
  have hB : Continuous B := (continuous_const.sub continuous_subtype_val).pow _
  let L := fieldSpeed D.β D.ρ / 4
  have hL : 0 < L := div_pos (mul_pos (pow_pos D.positiveBeta 2) hρ) (by norm_num)
  let J (a : ℝ) := vectorMeasureFunctional D.N (mix a) D.β (oldTime D) D.s +
      L * ∫ x, B x ∂(mix a : Measure Level)
  have hJ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : J 0 ≤ J a := by
    have he := hmin ⟨mix a, hmixed a ha⟩
    let Q (ν : Paper.ParisiMeasure) := parisiFreeQuantile ν D.s
    let T (ν : Paper.ParisiMeasure) (w : ℝ) := ((Q ν w : ℝ) - C w)^2
    let U (ν : Paper.ParisiMeasure) (w : ℝ) := B (Q ν w)
    have hp (w : ℝ) : Q (mix a) w ≤ Q μ w := by
      apply cdf_order_quantile
      intro x
      rw [Paper.parisiCDF_mix _ _ _ _ ha]
      nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr (hνcdf x))]
    let _ := Marked.freeRanks_finite D
    have hi (ν : Paper.ParisiMeasure) : Integrable (T ν) (freeRanks D.s) := by
      apply Integrable.of_bound ((measurable_subtype_coe.comp
        (parisiFreeQuantile_measurable ν D.s)).sub hC |>.pow_const (2 : ℕ) |>.aestronglyMeasurable) 1
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with w hw
      have hc := hCr w hw
      have hq := (Q ν w).property
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp [T]
      nlinarith [mul_nonneg (show 0 ≤ (Q ν w : ℝ) - C w + 1 by linarith [hq.1, hc.2])
        (show 0 ≤ 1 - ((Q ν w : ℝ) - C w) by linarith [hq.2, hc.1])]
    have hj (ν : Paper.ParisiMeasure) : Integrable (U ν) (freeRanks D.s) := by
      apply Integrable.of_bound (hB.measurable.comp (parisiFreeQuantile_measurable ν D.s)
        |>.aestronglyMeasurable) 1
      exact Eventually.of_forall fun w => by
        have hq := (Q ν w).property
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp [U, B]
        nlinarith only [hq.1, hq.2, mul_nonneg hq.1 (show 0 ≤ 2 - (Q ν w : ℝ) by linarith [hq.2])]
    have hb : (∫ w, T (mix a) w ∂freeRanks D.s) - (∫ w, T μ w ∂freeRanks D.s) ≤
        (∫ w, U (mix a) w ∂freeRanks D.s) - ∫ w, U μ w ∂freeRanks D.s := by
      rw [← integral_sub (hi (mix a)) (hi μ), ← integral_sub (hj (mix a)) (hj μ)]
      apply integral_mono_ae ((hi (mix a)).sub (hi μ)) ((hj (mix a)).sub (hj μ))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with w hw
      have h₁ := (hCr w hw).2
      have h₂ : (Q (mix a) w : ℝ) ≤ Q μ w := hp w
      change ((Q (mix a) w : ℝ) - C w)^2 - ((Q μ w : ℝ) - C w)^2 ≤
        (1 - (Q (mix a) w : ℝ))^2 - (1 - (Q μ w : ℝ))^2
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    rw [continuous_integral_free_eq D (hmixed a ha) hB,
      continuous_integral_free_eq D D.profile.property hB] at hb
    change vectorMeasureFunctional D.N μ D.β (oldTime D) D.s + L * (∫ w, T μ w ∂freeRanks D.s) ≤
      vectorMeasureFunctional D.N (mix a) D.β (oldTime D) D.s +
        L * (∫ w, T (mix a) w ∂freeRanks D.s) at he
    dsimp only [J, mix]
    rw [Paper.parisiMix_zero]
    linarith only [he, mul_le_mul_of_nonneg_left hb hL.le]
  have hGa : Continuous (fun x : Level => G x) :=
    (continuous_vectorOverlapDeficit _ _ _ _ _).comp continuous_subtype_val
  have hFa : Continuous (fun x : Level => F x) :=
    ((continuous_const.mul hGa).add hB)
  have hder := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit D.positiveSize μ ν D.β
    (oldTime D) D.s D.positiveBeta.ne' ht
  have hderB : HasDerivWithinAt (fun a => ∫ x, B x ∂(mix a : Measure Level))
      ((∫ x, B x ∂(ν : Measure Level)) - ∫ x, B x ∂(μ : Measure Level)) (Icc 0 1) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const
      (∫ x, B x ∂(μ : Measure Level))
    have h' := (hasDerivAt_id (0 : ℝ)).mul_const (∫ x, B x ∂(ν : Measure Level))
    have hd : HasDerivAt (fun a : ℝ => (1 - a) * (∫ x, B x ∂(μ : Measure Level)) +
        a * ∫ x, B x ∂(ν : Measure Level))
        ((∫ x, B x ∂(ν : Measure Level)) - ∫ x, B x ∂(μ : Measure Level)) 0 := by
      convert h.add h' using 1 <;> first | rfl | ring
    apply hd.hasDerivWithinAt.congr
    · intro a ha
      exact Paper.integral_parisiMix hB μ ν a ha
    · simp [mix]
  have hFI (η : Paper.ParisiMeasure) : (∫ x : Level, F x ∂(η : Measure Level)) =
      2 * (∫ x : Level, G x ∂(η : Measure Level)) + ∫ x, B x ∂(η : Measure Level) := by
    change (∫ x, (fun z : Level => 2 * G z) x + B x ∂(η : Measure Level)) = _
    rw [integral_add ((Paper.integrable_overlap_continuous hGa η).const_mul 2)
      (Paper.integrable_overlap_continuous hB η), integral_const_mul]
  have hderJ : HasDerivWithinAt J
      (L * ((∫ x : Level, F x ∂(ν : Measure Level)) - ∫ x : Level, F x ∂(μ : Measure Level)))
        (Icc 0 1) 0 := by
    convert hder.add (hderB.const_mul L) using 1
    rw [hFI, hFI]
    change _ = (1 - oldTime D) * D.β ^ 2 / 2 *
      ((∫ q : Level, G q ∂(ν : Measure Level)) - ∫ q : Level, G q ∂(μ : Measure Level)) + _
    have ht' : 1 - oldTime D = D.ρ := by unfold oldTime; ring
    rw [ht']
    dsimp only [L, fieldSpeed]
    ring
  have hjmin : IsMinOn J (Icc 0 1) 0 := hJ
  have hnonneg : 0 ≤ L * ((∫ x : Level, F x ∂(ν : Measure Level)) -
      ∫ x : Level, F x ∂(μ : Measure Level)) := by
    have hcone : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
      mem_posTangentConeAt_of_segment_subset (by simp)
    simpa using hjmin.isLocalMinOn.hasFDerivWithinAt_nonneg hderJ.hasFDerivWithinAt hcone
  by_contra hAtom
  rw [show (∫ x : Level, F x ∂(ν : Measure Level)) = ∫ x : Level, F (cap x) ∂(μ : Measure Level)
    from integral_map hcap.measurable.aemeasurable hFa.measurable.aestronglyMeasurable] at hnonneg
  have hlt : 0 < ∫ x : Level, (F x - F (cap x)) ∂(μ : Measure Level) := by
    apply (integral_pos_iff_support_of_nonneg
      (fun x => sub_nonneg.mpr (by
        change F (cap x) ≤ F x
        rcases le_total x r with h | h
        · rw [show cap x = x from min_eq_right h]
        · rw [show cap x = r from min_eq_left h]
          exact hm.monotoneOn ⟨le_rfl, r.property.2⟩ ⟨h, x.property.2⟩ h))
      ((Paper.integrable_overlap_continuous hFa μ).sub
        (Paper.integrable_overlap_continuous (hFa.comp hcap) μ))).2
    have hmass : 0 < (μ : Measure Level) {1} := by
      have hh := root_add_parisiFreeMeasure μ D.s
        ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩ D.profile.property
      rw [← hh, Measure.add_apply]
      exact (pos_iff_ne_zero.mpr hAtom).trans_le le_add_self
    refine hmass.trans_le (measure_mono (singleton_subset_iff.mpr ?_))
    have hc : cap 1 = r := min_eq_left le_top
    change F (1 : Level) - F (cap 1) ≠ 0
    rw [hc]
    exact sub_ne_zero.mpr (ne_of_gt (hm ⟨le_rfl, r.property.2⟩
      ⟨r.property.2, le_rfl⟩ hr))
  have hI := Paper.integrable_overlap_continuous (hFa.comp hcap) μ
  change Integrable (fun x : Level => F (cap x)) (μ : Measure Level) at hI
  rw [integral_sub (Paper.integrable_overlap_continuous hFa μ) hI] at hlt
  linarith [nonneg_of_mul_nonneg_right hnonneg hL]

section Skeleton

variable {v k : ℕ} (T : MarkedSkeleton v k)

private theorem ancestry_iff (a i : Fin (v + 1)) :
    onAncestry T a i ↔ ∃ n, ascend T i n = a := by
  refine ⟨fun ⟨n, _, h⟩ => ⟨n,h⟩, ?_⟩
  rintro ⟨n, hn⟩
  by_cases h : n ≤ v
  · exact ⟨n, h, hn⟩
  · have hi := i.isLt
    exact ⟨v, le_rfl, (T.ascend_eq_root i v (by omega)).trans
      ((T.ascend_eq_root i n (by omega)).symm.trans hn)⟩

private theorem asc_add (i : Fin (v + 1)) (m n : ℕ) :
    ascend T i (m + n) = ascend T (ascend T i m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.parent (ascend T i (m + n)) = T.parent (ascend T (ascend T i m) n)
    exact congrArg T.parent ih

private theorem anc_refl (i : Fin (v + 1)) : onAncestry T i i :=
  ⟨0, Nat.zero_le _, rfl⟩

private theorem anc_root (i : Fin (v + 1)) : onAncestry T 0 i :=
  ⟨v, le_rfl, T.ascend_eq_root i v (by have := i.isLt; omega)⟩

private theorem anc_parent (i : Fin (v + 1)) : onAncestry T (T.parent i) i :=
  (ancestry_iff T _ _).2 ⟨1, rfl⟩

private theorem anc_trans {a b c : Fin (v + 1)} (hab : onAncestry T a b)
    (hbc : onAncestry T b c) : onAncestry T a c := by
  obtain ⟨m, hm⟩ := (ancestry_iff T _ _).1 hbc
  obtain ⟨n, hn⟩ := (ancestry_iff T _ _).1 hab
  exact (ancestry_iff T _ _).2 ⟨m + n, by rw [asc_add, hm, hn]⟩

private theorem anc_step {a b : Fin (v + 1)} (hab : onAncestry T a b) :
    a = b ∨ onAncestry T a (T.parent b) := by
  obtain ⟨n, hn⟩ := (ancestry_iff T _ _).1 hab
  cases n with
  | zero => exact Or.inl hn.symm
  | succ n =>
    right
    apply (ancestry_iff T _ _).2
    exact ⟨n, (asc_add T b 1 n).symm.trans
      ((congrArg (ascend T b) (Nat.add_comm 1 n)).trans hn)⟩

private theorem anc_levels {a b : Fin (v + 1)} (hab : onAncestry T a b) :
    T.level a ≤ T.level b := by
  obtain ⟨n, he⟩ := (ancestry_iff T _ _).1 hab
  subst a
  clear hab
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ascend]
    by_cases h : ascend T b n = 0
    · simpa only [h, T.rootParent] using ih
    · exact (T.parentEarlier _ h).2.le.trans ih

private theorem anc_lt {a b : Fin (v + 1)} (hab : onAncestry T a b) (hne : a ≠ b) :
    T.level a < T.level b := by
  have hbp : b ≠ 0 := by
    intro hb
    subst b
    obtain ⟨n, hn⟩ := (ancestry_iff T _ _).1 hab
    exact hne (hn.symm.trans (T.ascend_eq_root 0 n (Nat.zero_le n)))
  exact (anc_levels T ((anc_step T hab).resolve_left hne)).trans_lt
    (T.parentEarlier _ hbp).2

private theorem anc_linear {a b t : Fin (v + 1)} (ha : onAncestry T a t)
    (hb : onAncestry T b t) : onAncestry T a b ∨ onAncestry T b a := by
  obtain ⟨m, rfl⟩ := (ancestry_iff T _ _).1 ha
  obtain ⟨n, rfl⟩ := (ancestry_iff T _ _).1 hb
  rcases le_total m n with h | h
  · right
    exact (ancestry_iff T _ _).2 ⟨n - m, by rw [← asc_add, Nat.add_sub_of_le h]⟩
  · left
    exact (ancestry_iff T _ _).2 ⟨m - n, by rw [← asc_add, Nat.add_sub_of_le h]⟩

private def children (q : Fin (v + 1)) : Finset (Fin (v + 1)) :=
  Finset.univ.filter fun j => j ≠ 0 ∧ T.parent j = q

private theorem child_spec {q j : Fin (v + 1)} :
    j ∈ children T q ↔ j ≠ 0 ∧ T.parent j = q := by
  simp [children]

private theorem child_anc {q j : Fin (v + 1)} (hj : j ∈ children T q) :
    onAncestry T q j := by
  rw [← ((child_spec T).1 hj).2]
  exact anc_parent T j

private theorem child_lt {q j : Fin (v + 1)} (hj : j ∈ children T q) :
    T.level q < T.level j := by
  obtain ⟨hj0,hp⟩ := (child_spec T).1 hj
  simpa only [hp] using (T.parentEarlier j hj0).2

private theorem child_unique {q i j a : Fin (v + 1)} (hi : i ∈ children T q)
    (hj : j ∈ children T q) (hia : onAncestry T i a) (hja : onAncestry T j a) :
    i = j := by
  by_contra h
  rcases anc_linear T hia hja with h₁ | h₂
  · have hle := anc_levels T ((anc_step T h₁).resolve_left h)
    rw [((child_spec T).1 hj).2] at hle
    exact (child_lt T hi).not_ge hle
  · have hle := anc_levels T ((anc_step T h₂).resolve_left (Ne.symm h))
    rw [((child_spec T).1 hi).2] at hle
    exact (child_lt T hj).not_ge hle

private theorem anc_child {q a : Fin (v + 1)} (hqa : onAncestry T q a) (hne : q ≠ a) :
    ∃ j ∈ children T q, onAncestry T j a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have ha0 : a ≠ 0 := by
      rintro rfl
      have h := anc_lt T hqa hne
      rw [T.rootLevel] at h
      exact (not_lt_of_ge (T.level q).property.1) h
    by_cases hpa : T.parent a = q
    · exact ⟨a, (child_spec T).2 ⟨ha0, hpa⟩, anc_refl T a⟩
    · obtain ⟨j, hj, hja⟩ := ih _ (T.parentEarlier a ha0).1
        ((anc_step T hqa).resolve_left hne) (Ne.symm hpa)
      exact ⟨j, hj, anc_trans T hja (anc_parent T a)⟩

private def atVertex (q : Fin (v + 1)) : TreeAddress v := (q, T.level q)

private def through (q : Fin (v + 1)) (a : TreeAddress v) : Prop :=
  onAncestry T q a.1 ∧ T.level q ≤ a.2

private theorem vertex_legal (q : Fin (v + 1)) : legalAddress T (atVertex T q) :=
  Or.inl rfl

private theorem addr_le {a : TreeAddress v} (ha : legalAddress T a) : a.2 ≤ T.level a.1 :=
  ha.elim le_of_eq (fun h => h.2.le)

private theorem proper_ancestor_lt_addr {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hq : onAncestry T q a.1) (hne : q ≠ a.1) :
    T.level q < a.2 := by
  rcases ha with h | h
  · rw [h]
    exact anc_lt T hq hne
  · exact (anc_levels T ((anc_step T hq).resolve_left hne)).trans_lt h.1

private theorem through_eq {q : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hq : through T q a) (he : a.2 = T.level q) :
    a = atVertex T q := by
  have h : q = a.1 := by
    by_contra h
    exact (proper_ancestor_lt_addr T ha hq.1 h).ne he.symm
  exact Prod.ext h.symm he

private theorem through_child {q j : Fin (v + 1)} {a : TreeAddress v}
    (ha : legalAddress T a) (hj : j ∈ children T q) (hja : onAncestry T j a.1) :
    through T q a ∧ T.level q < a.2 := by
  have h := anc_trans T (child_anc T hj) hja
  have hn : q ≠ a.1 := ((child_lt T hj).trans_le (anc_levels T hja)).ne ∘ congrArg T.level
  have hlt := proper_ancestor_lt_addr T ha h hn
  exact ⟨⟨h, hlt.le⟩, hlt⟩

private theorem through_step {q : Fin (v + 1)} {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b)
    (h : samePositiveSegment T a b) :
    (through T q a → through T q b) ∧
      (through T q b → through T q a ∨ b = atVertex T q) := by
  obtain ⟨hab, he | ⟨hat, hb0, hp⟩⟩ := h
  · constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨he ▸ h₁, h₂.trans hab.le⟩
    · intro hq
      by_cases h : q = b.1
      · exact Or.inr (through_eq T hb hq (le_antisymm (h ▸ addr_le T hb) hq.2))
      · have hh := he.symm ▸ hq.1
        exact Or.inl ⟨hh, (proper_ancestor_lt_addr T ha hh (he.symm ▸ h)).le⟩
  · constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨anc_trans T (hp.symm ▸ h₁) (anc_parent T _), h₂.trans hab.le⟩
    · intro hq
      rcases anc_step T hq.1 with h | h
      · exact Or.inr (through_eq T hb hq (le_antisymm (h ▸ addr_le T hb) hq.2))
      · have hh := hp ▸ h
        exact Or.inl ⟨hh, hat ▸ anc_levels T hh⟩

private def commonLevels (i j : Fin (v + 1)) : Set ℝ :=
  {r | ∃ q, onAncestry T q i ∧ onAncestry T q j ∧ r = (T.level q : ℝ)}

private theorem common_nonempty (i j : Fin (v + 1)) : (commonLevels T i j).Nonempty :=
  ⟨0, 0, anc_root T i, anc_root T j, by simp [T.rootLevel]⟩

private theorem common_bdd (i j : Fin (v + 1)) : BddAbove (commonLevels T i j) := by
  refine ⟨1, ?_⟩
  rintro r ⟨q, _, _, rfl⟩
  exact (T.level q).property.2

private theorem meet_incomparable (a b : TreeAddress v)
    (hab : ¬onAncestry T a.1 b.1) (hba : ¬onAncestry T b.1 a.1) :
    (addressMeet T a b : ℝ) = sSup (commonLevels T a.1 b.1) := by
  have he : a.1 ≠ b.1 := fun e => hab (e ▸ anc_refl T a.1)
  simp only [addressMeet, he, hab, hba, ite_false]
  change (projIcc (0 : ℝ) 1 (by norm_num) (sSup (commonLevels T a.1 b.1)) : ℝ) = _
  have h0 : (0 : ℝ) ∈ commonLevels T a.1 b.1 :=
    ⟨0, anc_root T _, anc_root T _, by simp [T.rootLevel]⟩
  exact congrArg Subtype.val (projIcc_of_mem (h := by norm_num)
    ⟨le_csSup (common_bdd T _ _) h0, csSup_le (common_nonempty T _ _)
      (by rintro r ⟨i, _, _, rfl⟩; exact (T.level i).property.2)⟩)

private theorem meet_gt (q : Fin (v + 1)) {a b : TreeAddress v}
    (ha : legalAddress T a) (hb : legalAddress T b)
    (hqa : through T q a) (hqb : through T q b) :
    T.level q < addressMeet T a b ↔
      ∃ j ∈ children T q, onAncestry T j a.1 ∧ onAncestry T j b.1 := by
  constructor
  · intro hm
    by_cases he : a.1 = b.1
    · have hh : T.level q < a.2 := by
        simp [addressMeet, he, lt_min_iff] at hm
        exact hm.1
      obtain ⟨j, hj, hja⟩ := anc_child T hqa.1
        (fun e => hh.not_ge (e ▸ addr_le T ha))
      exact ⟨j, hj, hja, he ▸ hja⟩
    by_cases hab : onAncestry T a.1 b.1
    · have hh : T.level q < a.2 := by simpa [addressMeet, he, hab] using hm
      obtain ⟨j, hj, hja⟩ := anc_child T hqa.1
        (fun e => hh.not_ge (e ▸ addr_le T ha))
      exact ⟨j, hj, hja, anc_trans T hja hab⟩
    by_cases hba : onAncestry T b.1 a.1
    · have hh : T.level q < b.2 := by simpa [addressMeet, he, hab, hba] using hm
      obtain ⟨j, hj, hjb⟩ := anc_child T hqb.1
        (fun e => hh.not_ge (e ▸ addr_le T hb))
      exact ⟨j, hj, anc_trans T hjb hba, hjb⟩
    by_contra hn
    change (T.level q : ℝ) < (addressMeet T a b : ℝ) at hm
    rw [meet_incomparable T _ _ hab hba] at hm
    apply hm.not_ge
    apply csSup_le (common_nonempty T _ _)
    rintro r ⟨u, hua, hub, rfl⟩
    rcases anc_linear T hqa.1 hua with hqu | huq
    · by_cases h : q = u
      · exact le_of_eq (congrArg (fun i => (T.level i : ℝ)) h.symm)
      · obtain ⟨j, hj, hju⟩ := anc_child T hqu h
        exact (hn ⟨j, hj, anc_trans T hju hua, anc_trans T hju hub⟩).elim
    · exact anc_levels T huq
  · rintro ⟨j, hj, hja, hjb⟩
    by_cases he : a.1 = b.1
    · simp [addressMeet, he, (through_child T ha hj hja).2, (through_child T hb hj hjb).2]
    by_cases hab : onAncestry T a.1 b.1
    · simpa [addressMeet, he, hab] using (through_child T ha hj hja).2
    by_cases hba : onAncestry T b.1 a.1
    · simpa [addressMeet, he, hab, hba] using (through_child T hb hj hjb).2
    change (T.level q : ℝ) < (addressMeet T a b : ℝ)
    rw [meet_incomparable T _ _ hab hba]
    have hmem : (T.level j : ℝ) ∈ commonLevels T a.1 b.1 := ⟨j, hja, hjb, rfl⟩
    exact lt_of_lt_of_le (child_lt T hj) (le_csSup (common_bdd T _ _) hmem)

end Skeleton

section Native

private theorem native_common {n : ℕ} (U : FiniteTerminalGenealogy n) (a b : SpinAddress U) :
    fieldNodeDepth U (commonFieldPath U a b) = some (observationCommonLevel U a b) ∧
      ∀ p : List FieldStep, p <+: commonFieldPath U a b ↔
        p <+: terminalNode U a ∧ p <+: terminalNode U b := by
  induction U with
  | leaf => simp [commonFieldPath, terminalNode, fieldNodeDepth, observationCommonLevel]
  | advance U ih =>
    obtain ⟨hd, hp⟩ := ih a b
    refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
    rintro (_ | ⟨x, p⟩)
    · simp
    · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]
  | fork U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨hd, hp⟩ := ihU a b
      refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]
    · refine ⟨rfl, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · cases x <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons]
    · refine ⟨rfl, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · cases x <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons]
    · obtain ⟨hd, hp⟩ := ihV a b
      refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]

variable {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k} (C : FieldContraction T G)

private theorem contraction_edge {p : List FieldStep} {x : FieldStep} {d e : ℕ}
    (hd : fieldNodeDepth G.tree p = some d)
    (he : fieldNodeDepth G.tree (p ++ [x]) = some e) :
    C.point (p ++ [x]) = C.point p ∨ samePositiveSegment T (C.point p) (C.point (p ++ [x])) := by
  have h := C.edge p x d e hd he
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem prefix_walk {p p' : List FieldStep} {e : ℕ} (hp : p <+: p')
    (he : fieldNodeDepth G.tree p' = some e) :
    onAncestry T (C.point p).1 (C.point p').1 ∧ (C.point p).2 ≤ (C.point p').2 := by
  obtain ⟨s,rfl⟩ := hp
  induction s using List.reverseRecOn generalizing e with
  | nil =>
    simp only [List.append_nil]
    exact ⟨anc_refl T _, le_rfl⟩
  | append_singleton s x ih =>
    rw [← List.append_assoc] at he ⊢
    obtain ⟨d, hd, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ s) [x] he
    obtain ⟨ha, ht⟩ := ih hd
    rcases contraction_edge C hd he with h | ⟨h, heq | ⟨_, _, hpar⟩⟩
    · simpa only [h] using And.intro ha ht
    · exact ⟨by rwa [← heq], ht.trans h.le⟩
    · exact ⟨anc_trans T ha (by rw [← hpar]; exact anc_parent T _), ht.trans h.le⟩

private theorem prefix_visits {p : List FieldStep} {d : ℕ} {q : Fin (v + 1)}
    (hd : fieldNodeDepth G.tree p = some d) (hq : through T q (C.point p)) :
    ∃ s : List FieldStep, s <+: p ∧ C.point s = atVertex T q := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    refine ⟨[], List.prefix_rfl, through_eq T (C.location _ _ hd).1 hq ?_⟩
    exact le_antisymm (by rw [C.root]; exact (T.level q).property.1) hq.2
  | append_singleton p x ih =>
    obtain ⟨e, he, _⟩ := Marked.fieldNodeDepth_prefix G.tree p [x] hd
    have hpre : p <+: p ++ [x] := List.prefix_append _ _
    rcases contraction_edge C he hd with h | h
    · rw [h] at hq
      obtain ⟨s, hs, hs'⟩ := ih he hq
      exact ⟨s, hs.trans hpre, hs'⟩
    · rcases (through_step T (C.location _ _ he).1 (C.location _ _ hd).1 h).2 hq with h | h
      · obtain ⟨s, hs, hs'⟩ := ih he h
        exact ⟨s, hs.trans hpre, hs'⟩
      · exact ⟨_, List.prefix_rfl, h⟩

variable (H : HistoryTree k)

private def commonPoint (a b : Fin k) : TreeAddress H.vertices :=
  H.contraction.point (commonFieldPath H.original.tree (H.original.labels a) (H.original.labels b))

private theorem commonPoint_time (a b : Fin k) : (commonPoint H a b).2 = pairMeet H.original (a,b) :=
  (H.contraction.location _ _ (native_common _ _ _).1).2

private theorem commonPoint_ancestry (a b : Fin k) :
    onAncestry H.skeleton (commonPoint H a b).1 (H.skeleton.terminal a) ∧
      onAncestry H.skeleton (commonPoint H a b).1 (H.skeleton.terminal b) := by
  obtain ⟨ha, hb⟩ :=
    ((native_common H.original.tree (H.original.labels a) (H.original.labels b)).2 _).1 List.prefix_rfl
  refine ⟨?_, ?_⟩
  · have h := (prefix_walk H.contraction ha (Marked.fieldNodeDepth_terminalNode _ (H.original.labels a))).1
    rwa [H.contraction.terminals a] at h
  · have h := (prefix_walk H.contraction hb (Marked.fieldNodeDepth_terminalNode _ (H.original.labels b))).1
    rwa [H.contraction.terminals b] at h

private theorem commonPoint_max {a b : Fin k} {q : Fin (H.vertices + 1)}
    (ha : onAncestry H.skeleton q (H.skeleton.terminal a))
    (hb : onAncestry H.skeleton q (H.skeleton.terminal b)) :
    H.skeleton.level q ≤ (commonPoint H a b).2 := by
  let C := H.contraction
  let pa := terminalNode H.original.tree (H.original.labels a)
  let pb := terminalNode H.original.tree (H.original.labels b)
  have ta : fieldNodeDepth H.original.tree pa = some 0 := Marked.fieldNodeDepth_terminalNode _ _
  have tb : fieldNodeDepth H.original.tree pb = some 0 := Marked.fieldNodeDepth_terminalNode _ _
  have wa : through H.skeleton q (C.point pa) := by
    rw [H.contraction.terminals a]
    exact ⟨ha, (H.skeleton.level q).property.2⟩
  have wb : through H.skeleton q (C.point pb) := by
    rw [H.contraction.terminals b]
    exact ⟨hb, (H.skeleton.level q).property.2⟩
  obtain ⟨u, ⟨s, hsa⟩, hu⟩ := prefix_visits C ta wa
  obtain ⟨w, ⟨t, htb⟩, hw⟩ := prefix_visits C tb wb
  obtain ⟨du, hdu, _⟩ := Marked.fieldNodeDepth_prefix H.original.tree u s (hsa ▸ ta)
  obtain ⟨dw, hdw, _⟩ := Marked.fieldNodeDepth_prefix H.original.tree w t (htb ▸ tb)
  obtain ⟨p, pu, pw, d, hpu, hpw, hd, hdu', _⟩ :=
    C.zeroOnly u w du dw hdu hdw (hu.trans hw.symm)
  have hp : p <+: commonFieldPath H.original.tree (H.original.labels a) (H.original.labels b) :=
    ((native_common _ _ _).2 _).2
      ⟨(show p <+: u from ⟨pu, hpu.symm⟩).trans ⟨s, hsa⟩,
        (show p <+: w from ⟨pw, hpw.symm⟩).trans ⟨t, htb⟩⟩
  have htime := (prefix_walk C hp (native_common _ _ _).1).2
  have he := (C.location _ _ hdu).2
  rw [hu] at he
  rw [(C.location _ _ hd).2, hdu', ← he] at htime
  exact htime

private theorem commonPoint_endpoint (a b : Fin k) :
    commonPoint H a b = atVertex H.skeleton (commonPoint H a b).1 := by
  refine Prod.ext rfl ?_
  exact le_antisymm (addr_le _ (H.contraction.location _ _ (native_common _ _ _).1).1)
    (commonPoint_max H (commonPoint_ancestry H a b).1 (commonPoint_ancestry H a b).2)

end Native

private theorem sameOriginalTerminal_of_contraction : SameOriginalTerminalStatement := by
  intro v k T G h i j
  obtain ⟨C⟩ := h
  let H : HistoryTree k := ⟨G, v, T, C, Fin.val, Fin.val_injective, 0, [], by simp,
    by simp, by simp⟩
  have hi := (commonPoint_ancestry H i j).1
  have hj := (commonPoint_ancestry H i j).2
  have hpoint := commonPoint_time H i j
  have hit : T.level (T.terminal i) = 1 := T.ends i
  have hjt : T.level (T.terminal j) = 1 := T.ends j
  change (pairMeet G (i,j)) = addressMeet T (T.terminal i, 1) (T.terminal j, 1)
  by_cases he : T.terminal i = T.terminal j
  · simp only [addressMeet, he, ite_true, min_self]
    exact hpoint ▸ le_antisymm (show (commonPoint H i j).2 ≤ 1 from (commonPoint H i j).2.property.2)
      (hit ▸ commonPoint_max H (anc_refl T (T.terminal i)) (he ▸ anc_refl T (T.terminal i)))
  have hn₁ : ¬ onAncestry T (T.terminal i) (T.terminal j) := fun h => by
    have := anc_lt T h he
    simp only [hit, hjt, lt_self_iff_false] at this
  have hn₂ : ¬ onAncestry T (T.terminal j) (T.terminal i) := fun h => by
    have := anc_lt T h (Ne.symm he)
    simp only [hit, hjt, lt_self_iff_false] at this
  apply Subtype.ext
  rw [← hpoint, meet_incomparable T _ _ hn₁ hn₂]
  have hl := congrArg Prod.snd (commonPoint_endpoint H i j)
  change (commonPoint H i j).2 = T.level (commonPoint H i j).1 at hl
  exact le_antisymm
    (le_csSup (common_bdd T _ _) ⟨(commonPoint H i j).1, hi, hj, congrArg Subtype.val hl⟩)
    (csSup_le (common_nonempty T _ _) (by rintro _ ⟨m, hm₁, hm₂, rfl⟩; exact commonPoint_max H hm₁ hm₂))

private theorem pairMeet_keep {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (a b : Fin k) :
    pairMeet B.after.original (B.keep.spin a, B.keep.spin b) = pairMeet H.original (a,b) := by
  have hkeep (i : Fin k) : B.keep.point (H.skeleton.terminal i, 1) =
      (B.after.skeleton.terminal (B.keep.spin i), 1) := by
    calc
      _ = B.keep.point (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) := by
        rw [H.skeleton.ends]
      _ = _ := by rw [B.keep.keep_vertex, B.keep.terminals, B.after.skeleton.ends]
  rw [show pairMeet B.after.original (B.keep.spin a, B.keep.spin b) = _ from
      sameOriginalTerminal_of_contraction _ _ _ _ ⟨B.after.contraction⟩ _ _,
    show pairMeet H.original (a,b) = _ from sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ _ _,
    ← hkeep a, ← hkeep b]
  exact B.keep.ancestry _ _ (Or.inl (H.skeleton.ends a).symm) (Or.inl (H.skeleton.ends b).symm)

section Append

variable {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)

private theorem keep_vertex_inj : Function.Injective B.keep.vertex := by
  intro u v h
  apply H.vertexKeyInjective
  rw [← B.keep.vertex_key u, ← B.keep.vertex_key v, h]

private theorem keep_level (q : Fin (H.vertices + 1)) :
    B.after.skeleton.level (B.keep.vertex q) = H.skeleton.level q := by
  have h := B.keep.same_time _ (vertex_legal H.skeleton q)
  change (B.keep.point (q, H.skeleton.level q)).2 = H.skeleton.level q at h
  rwa [B.keep.keep_vertex q] at h

private def ExitAt (u : Fin (B.after.vertices + 1)) (a : Fin B.arity) : Prop :=
  let t := B.after.skeleton.terminal a
  t = u ∨ t ≠ 0 ∧ B.after.skeleton.parent t = u ∧ OutsideOld B t

private theorem fresh_exit_at {u : Fin (B.after.vertices + 1)} {a : Fin B.arity}
    (h : FreshExit B u a) : ExitAt B u a := by
  change _ ∧ (if _ then _ else _) at h
  rcases h with ⟨_, h⟩
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem old_located (a : Fin k) :
    Located B (atVertex H.skeleton (H.skeleton.terminal a))
      (B.after.skeleton.terminal (B.keep.spin a)) := by
  rw [← B.keep.terminals]
  exact B.keep.keep_vertex _

private theorem exit_parent_ancestry {a : Fin B.arity} {u j : Fin (B.after.vertices + 1)}
    (h : ExitAt B u a) (hj : onAncestry B.after.skeleton j u) :
    onAncestry B.after.skeleton j (B.after.skeleton.terminal a) := by
  rcases h with h | ⟨_, hp, _⟩
  · simpa only [h] using hj
  · exact anc_trans _ (hp.symm ▸ hj) (anc_parent _ _)

end Append

private def rankPay {v : ℕ} (g : ℝ → ℝ) : AddressChoice v → ℝ
  | .inl _ => 0
  | .inr (_,w) => g w

private theorem measurable_rankPay {v : ℕ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (rankPay (v := v) g) :=
  measurable_fun_sum measurable_const (hg.comp measurable_snd)

private theorem terminalAbove {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    ∃ a, onAncestry T i (T.terminal a) := by
  refine (measure (fun j : Fin (v+1) => v-j.val)).wf.induction
    (C := fun j => ∃ a, onAncestry T j (T.terminal a)) i ?_
  intro j ih
  by_cases h : T.level j = 1
  · obtain ⟨a, rfl⟩ := T.occupied j h
    exact ⟨a, anc_refl T _⟩
  · obtain ⟨b, hb, hp⟩ := T.continues j (lt_of_le_of_ne
      (show T.level j ≤ (1 : Level) from (T.level j).2.2) h)
    have hh := (T.parentEarlier b hb).1
    rw [hp] at hh
    have hmeasure : v-b.val < v-j.val := by omega
    obtain ⟨a, ha⟩ := ih b hmeasure
    exact ⟨a, anc_trans T (hp ▸ anc_parent T b) ha⟩

private theorem legalAddress_card {v k : ℕ} (T : MarkedSkeleton v k) (r : Level) :
    (Finset.univ.filter (fun i : Fin (v+1) => legalAddress T (i,r))).card ≤ k := by
  classical
  let S := Finset.univ.filter (fun i : Fin (v+1) => legalAddress T (i,r))
  let a := fun i : S => (terminalAbove T i).choose
  rw [← Fintype.card_coe S]
  suffices Function.Injective a by simpa using Fintype.card_le_of_injective a this
  intro i j h
  apply Subtype.ext
  by_contra hn
  have hlegal (m : S) : legalAddress T ((m : Fin (v+1)),r) :=
    (Finset.mem_filter.mp m.property).2
  have hi := (terminalAbove T i).choose_spec
  have hj := (terminalAbove T j).choose_spec
  change onAncestry T i (T.terminal (a i)) at hi
  change onAncestry T j (T.terminal (a j)) at hj
  rw [h] at hi
  rcases anc_linear T hi hj with hij | hji
  · exact (not_lt_of_ge (addr_le T (hlegal i)))
      (proper_ancestor_lt_addr T (q := i.val) (a := (j.val,r)) (hlegal j) hij hn)
  · exact (not_lt_of_ge (addr_le T (hlegal j)))
      (proper_ancestor_lt_addr T (q := j.val) (a := (i.val,r)) (hlegal i) hji (Ne.symm hn))

set_option maxHeartbeats 1000000 in

private theorem integral_rankPay_le (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    {g : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g (freeRanks D.s)) (hgn : ∀ r, 0 ≤ g r) :
    Integrable (rankPay g) (addressRankMeasure D T) ∧
      (∫ b, rankPay g b ∂addressRankMeasure D T) ≤ (k : ℝ) * ∫ r, g r ∂freeRanks D.s := by
  classical
  let ν := freeRanks D.s
  let fiber := fun i : Fin (v+1) => {w | legalAddress T (i, freeQuantile D w)}
  let c := fun i : Fin (v+1) => ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i))
  let insert := fun (i : Fin (v+1)) (w : ℝ) => (Sum.inr (i,w) : AddressChoice v)
  let h := rankPay (v := v) g
  have hh : Measurable h := measurable_rankPay hg
  have hfiber (i : Fin (v+1)) : MeasurableSet (fiber i) := by
    change MeasurableSet (freeQuantile D ⁻¹' ({T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i)))
    exact (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
      ((measurableSet_singleton (T.level i)).union measurableSet_Ioo)
  have hinsert (i : Fin (v+1)) : Measurable (insert i) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hai (i : Fin (v+1)) : Integrable h (c i • Measure.dirac (.inl i)) :=
    (integrable_dirac' (a := Sum.inl i) hh.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hbi (i : Fin (v+1)) : Integrable h ((ν.restrict (fiber i)).map (insert i)) :=
    (integrable_map_measure hh.aestronglyMeasurable (hinsert i).aemeasurable).2 hgi.restrict
  have hf : ∀ i : Fin (v+1), Integrable h
      (c i • Measure.dirac (.inl i) + (ν.restrict (fiber i)).map (insert i)) :=
    fun i => (hai i).add_measure (hbi i)
  have hpart (i : Fin (v+1)) :
      (∫ b, h b ∂(c i • Measure.dirac (.inl i) + (ν.restrict (fiber i)).map (insert i))) =
        ∫ r, (fiber i).indicator g r ∂ν := by
    rw [integral_add_measure (hai i) (hbi i), integral_smul_measure, integral_dirac' _ _ hh.stronglyMeasurable,
      integral_map (hinsert i).aemeasurable hh.aestronglyMeasurable, integral_indicator (hfiber i)]
    simp [h, rankPay, insert]
  have haddr : addressRankMeasure D T =
      ∑ i : Fin (v+1), (c i • Measure.dirac (.inl i) + (ν.restrict (fiber i)).map (insert i)) := rfl
  rw [haddr]
  change Integrable h _ ∧ _
  constructor
  · exact integrable_finsetSum_measure.mpr fun i _ => hf i
  rw [integral_finsetSum_measure (fun i _ => hf i)]
  simp_rw [hpart]
  rw [← integral_finsetSum _ (fun i _ => hgi.indicator (hfiber i)), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hgi.indicator (hfiber i)))
    (hgi.const_mul _) (fun r => ?_)
  have hc : (Finset.univ.filter (fun i : Fin (v+1) => r ∈ fiber i)).card ≤ k :=
    legalAddress_card T (freeQuantile D r)
  calc
    _ = (↑(Finset.univ.filter (fun i : Fin (v+1) => r ∈ fiber i)).card : ℝ) * g r := by
      simp only [indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hgn r)

private theorem no_terminal_atom {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) : freeMeasure D {1} = 0 := by
  have hρ := sourceTestDomain_time_pos dom
  rcases dom.2.2 with ⟨_, _, htrial⟩
  cases trial with
  | ordinary =>
    apply no_terminal_atom_of_minimality D hρ (fun w => (freeQuantile D w : ℝ))
      (measurable_subtype_coe.comp (parisiFreeQuantile_measurable D.profile.val D.s))
      (fun w _ => (freeQuantile D w).property)
    intro ν
    unfold centerObjective
    rw [show (fun w : ℝ => ((parisiFreeQuantile D.profile.val D.s w : ℝ) -
        (freeQuantile D w : ℝ)) ^ 2) = fun _ => 0 by
          funext w
          change ((freeQuantile D w : ℝ) - (freeQuantile D w : ℝ)) ^ 2 = 0
          simp, integral_zero, mul_zero, add_zero]
    exact (htrial.1 ν).trans (le_add_of_nonneg_right (mul_nonneg
      (by unfold fieldSpeed; positivity) (integral_nonneg fun _ => sq_nonneg _)))
  | hard =>
    obtain ⟨μ, _, _, hmin⟩ := htrial.2.2
    exact no_terminal_atom_of_minimality D hρ _ hmin.2.1.1 hmin.2.1.2.2 hmin.2.2
  | middle =>
    obtain ⟨_, μ, _, hmin⟩ := htrial.2.2
    exact no_terminal_atom_of_minimality D hρ _ hmin.2.1.1 hmin.2.1.2.2 hmin.2.2

private def AllowedLevel (D : Trial) (W : ℝ) (z : Level) : Prop :=
  z ∈ freeSupport D ∧ z ≠ 1 ∧ fourthCharge D z ≤ W

private theorem AllowedLevel.mono {D : Trial} {W W' : ℝ} {z : Level}
    (h : AllowedLevel D W z) (hW : W ≤ W') : AllowedLevel D W' z :=
  ⟨h.1, h.2.1, h.2.2.trans hW⟩

private def PositiveMeets {v k : ℕ} (T : MarkedSkeleton v k) : Prop :=
  ∀ i j, 0 < addressMeet T (T.terminal i, 1) (T.terminal j, 1)

private structure ChargedHistory (D : Trial) (W : ℝ) {k : ℕ} (H : HistoryTree k) : Prop where
  distinctFields : Function.Injective H.skeleton.terminal
  interior : ∀ i, H.skeleton.level i ≠ 0 → H.skeleton.level i ≠ 1 →
    AllowedLevel D W (H.skeleton.level i)
  root : ¬ AllowedLevel D W 0 → PositiveMeets H.skeleton

private theorem ChargedHistory.mono {D : Trial} {W W' : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (hW : W ≤ W') : ChargedHistory D W' H :=
  ⟨h.distinctFields, fun i hi h1 => (h.interior i hi h1).mono hW,
    fun hn => h.root (fun h0 => hn (h0.mono hW))⟩

private theorem pair_meet_address {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    pairMeet H.original (i,j) = addressMeet H.skeleton (H.skeleton.terminal i, 1)
      (H.skeleton.terminal j, 1) :=
  sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j

private theorem ChargedHistory.pair {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) {i j : Fin k} (hij : i ≠ j) :
    AllowedLevel D W (pairMeet H.original (i,j)) := by
  let T := H.skeleton
  have he := commonPoint_time H i j
  have hv := congrArg Prod.snd (commonPoint_endpoint H i j)
  have hl : pairMeet H.original (i,j) = T.level (commonPoint H i j).1 := he.symm.trans hv
  have h₁ : pairMeet H.original (i,j) ≠ 1 := by
    intro hn
    have ht : T.level (commonPoint H i j).1 = 1 := hl.symm.trans hn
    obtain ⟨ha,hb⟩ := commonPoint_ancestry H i j
    have hh (a : Fin k) (ha : onAncestry T (commonPoint H i j).1 (T.terminal a)) :
        (commonPoint H i j).1 = T.terminal a := by
      by_contra nh
      have hlt := anc_lt T ha nh
      exact (lt_irrefl (1 : Level)) (by simpa only [ht, T.ends] using hlt)
    exact hij (h.distinctFields ((hh i ha).symm.trans (hh j hb)))
  by_cases h₀ : pairMeet H.original (i,j) = 0
  · rw [h₀]
    by_contra hn
    exact (h.root hn i j).ne' ((pair_meet_address H i j).symm.trans h₀)
  · rw [hl]
    exact h.interior _ (hl.symm.trans_ne h₀) (hl.symm.trans_ne h₁)

private theorem root_meet_pos_iff {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b) :
    0 < addressMeet T a b ↔ ∃ j ∈ children T 0, onAncestry T j a.1 ∧ onAncestry T j b.1 := by
  rw [← T.rootLevel]
  exact meet_gt T _ ha hb ⟨anc_root T _, T.rootLevel.symm ▸ bot_le⟩
    ⟨anc_root T _, T.rootLevel.symm ▸ bot_le⟩

private theorem unique_root_child {v k : ℕ} (T : MarkedSkeleton v k) (h : PositiveMeets T)
    {a b : Fin (v+1)} (ha : a ∈ children T 0) (hb : b ∈ children T 0) : a = b := by
  obtain ⟨i, hi⟩ := terminalAbove T a
  obtain ⟨j, hj⟩ := terminalAbove T b
  obtain ⟨c, hc, hci, hcj⟩ := (root_meet_pos_iff T (Or.inl (T.ends i).symm)
    (Or.inl (T.ends j).symm)).1 (h i j)
  exact (child_unique T ha hc hi hci).trans (child_unique T hc hb hcj hj)

private theorem root_meet_pos {v k : ℕ} (T : MarkedSkeleton v k) (h : PositiveMeets T)
    {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b)
    (ha₀ : a.2 ≠ 0) (hb₀ : b.2 ≠ 0) : 0 < addressMeet T a b := by
  have hne (z : TreeAddress v) (hz : legalAddress T z) (h0 : z.2 ≠ 0) : (0 : Fin (v+1)) ≠ z.1 := by
    intro he
    apply h0
    exact le_antisymm ((addr_le T hz).trans_eq (he ▸ T.rootLevel)) bot_le
  obtain ⟨i, hi, hia⟩ := anc_child T (anc_root T a.1) (hne a ha ha₀)
  obtain ⟨j, hj, hjb⟩ := anc_child T (anc_root T b.1) (hne b hb hb₀)
  exact (root_meet_pos_iff T ha hb).2 ⟨i, hi, hia, (unique_root_child T h hi hj).symm ▸ hjb⟩

private theorem root_degree_one {v k : ℕ} (T : MarkedSkeleton v k) (h : PositiveMeets T) :
    outgoingCount T 0 = 1 := by
  obtain ⟨j, hj, hp⟩ := T.continues 0 (by simpa only [T.rootLevel] using (zero_lt_one : (0 : Level) < 1))
  have hc := (child_spec T).2 ⟨hj,hp⟩
  have he : children T 0 = {j} := by
    ext i
    simp only [Finset.mem_singleton]
    exact ⟨fun hi => unique_root_child T h hi hc, fun hi => hi.symm ▸ hc⟩
  have ht : ∀ a, T.terminal a ≠ 0 := fun a h =>
    (zero_ne_one : (0 : Level) ≠ 1) (T.rootLevel.symm.trans (h ▸ T.ends a))
  have hz : (Finset.univ.filter fun a => T.terminal a = 0) = ∅ :=
    Finset.filter_false_of_mem fun a _ => ht a
  change (children T 0).card + _ = _
  rw [he, hz]
  simp

private theorem terminal_degree_one {v k : ℕ} (T : MarkedSkeleton v k)
    (hinj : Function.Injective T.terminal) {i : Fin (v+1)} (hi : T.level i = 1) :
    outgoingCount T i = 1 := by
  obtain ⟨a, ha⟩ := T.occupied i hi
  have hempty : children T i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact (not_lt_of_ge le_top) (hi ▸ child_lt T hj)
  have hone : Finset.univ.filter (fun b => T.terminal b = i) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← ha, hinj.eq_iff]
  change (children T i).card + _ = _
  rw [hempty, hone]
  simp

private theorem level_zero_vertex {v k : ℕ} (T : MarkedSkeleton v k) {i : Fin (v+1)}
    (h : T.level i = 0) : i = 0 := by
  by_contra hn
  exact (not_lt_of_ge bot_le) (h ▸ (T.parentEarlier i hn).2)

private def rankCharge (D : Trial) (w : ℝ) : ℝ := fourthCharge D (freeQuantile D w)

private theorem rankCharge_nonneg (D : Trial) (w : ℝ) : 0 ≤ rankCharge D w :=
  (fourthCharge_pos D _).le

private theorem rankPay_nonneg {D : Trial} {v : ℕ} (b : AddressChoice v) :
    0 ≤ rankPay (rankCharge D) b := by
  cases b with
  | inl _ => exact le_rfl
  | inr z => exact rankCharge_nonneg D z.2

private theorem rankCharge_measurable (D : Trial) (hρ : 0 < D.ρ) : Measurable (rankCharge D) :=
  (fourthCharge_continuous D hρ).measurable.comp (parisiFreeQuantile_measurable D.profile.val D.s)

private theorem rankCharge_ae (D : Trial) (h₁ : freeMeasure D {1} = 0) :
    ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) ∧
      freeQuantile D w ∈ freeSupport D ∧ freeQuantile D w ≠ 1 := by
  have hz : ∀ᵐ z ∂freeMeasure D, z ≠ (1 : Level) := ae_iff.mpr (by simpa using h₁)
  have h : ∀ᵐ z ∂(freeRanks D.s).map (freeQuantile D), z ∈ freeSupport D ∧ z ≠ 1 := by
    rw [show (freeRanks D.s).map (freeQuantile D) = _ from
      parisiFreeQuantile_printed_open_map D.profile.val D.s]
    have hs : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D := Measure.support_mem_ae
    exact hs.and hz
  exact (ae_restrict_mem measurableSet_Ioo).and
    (ae_of_ae_map (parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable h)

private theorem structural_allowed {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (i : Fin (H.vertices+1)) :
    AllowedLevel D W (H.skeleton.level i) ∨ outgoingCount H.skeleton i = 1 := by
  by_cases h₁ : H.skeleton.level i = 1
  · exact Or.inr (terminal_degree_one _ h.distinctFields h₁)
  by_cases h₀ : H.skeleton.level i = 0
  · by_cases hp : AllowedLevel D W 0
    · exact Or.inl (h₀ ▸ hp)
    · exact Or.inr ((level_zero_vertex _ h₀).symm ▸ root_degree_one _ (h.root hp))
  exact Or.inl (h.interior i h₀ h₁)

private theorem ae_charged_address {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (h₁ : freeMeasure D {1} = 0) (hW : 0 ≤ W) (h : ChargedHistory D W H) :
    ∀ᵐ b ∂addressRankMeasure D H.skeleton, legalChoice D H.skeleton b ∧
      AllowedLevel D (W + rankPay (rankCharge D) b) (choiceAddress D H.skeleton b).2 := by
  let T := H.skeleton
  let legal := legalChoice D T
  let good (b : AddressChoice H.vertices) :=
    AllowedLevel D (W + rankPay (rankCharge D) b) (choiceAddress D T b).2
  change ∀ᵐ b ∂addressRankMeasure D T, legal b ∧ good b
  refine (addressRankMeasure_ae_legal D T).and ?_
  have hgood : MeasurableSet {b | good b} := by
    have hq : Measurable (fun b : AddressChoice H.vertices => (choiceAddress D T b).2) :=
      measurable_snd.comp (measurable_choiceAddress D T)
    have hm := (hq ((freeMeasure D).isClosed_support.measurableSet.inter
      (measurableSet_singleton (1 : Level)).compl)).inter
      (measurableSet_le ((fourthCharge_continuous D hρ).measurable.comp hq)
        (measurable_const (a := W) |>.add (measurable_rankPay (rankCharge_measurable D hρ))))
    convert hm using 1
    ext b
    unfold good AllowedLevel freeSupport
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff,
      Function.comp_apply, Pi.add_apply, and_assoc]
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · rcases structural_allowed h i with hs | hd
    · exact Measure.ae_smul_measure ((ae_dirac_iff hgood).2 (by simpa [good, rankPay, choiceAddress] using hs)) _
    · simp [T, hd]
  · have hei : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice H.vertices)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hei.aemeasurable hgood]
    filter_upwards [ae_restrict_of_ae (rankCharge_ae D h₁)] with w hw
    exact ⟨hw.2.1, hw.2.2, le_add_of_nonneg_left hW⟩

private theorem choice_legal {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (h : legalChoice D T b) : legalAddress T (choiceAddress D T b) := by
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact h.2

private theorem located_level {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {a : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (h : Located B a v) :
    B.after.skeleton.level v = a.2 := by
  have ht := B.keep.same_time a ha
  rwa [h] at ht

private theorem fresh_outside {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {i : Fin (B.after.vertices+1)} {j : Fin B.arity}
    (h : FreshExit B i j) (h₁ : B.after.skeleton.level i ≠ 1) :
    OutsideOld B (B.after.skeleton.terminal j) := by
  have ha := h.2
  dsimp only at ha
  rw [ite_eq_right h₁] at ha
  exact ha.2.2

private theorem kept_terminals_distinct {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hi : Function.Injective H.skeleton.terminal) :
    Function.Injective (B.after.skeleton.terminal ∘ B.keep.spin) := by
  intro a b h
  apply hi
  change B.after.skeleton.terminal (B.keep.spin a) = B.after.skeleton.terminal (B.keep.spin b) at h
  rw [← B.keep.terminals, ← B.keep.terminals] at h
  exact keep_vertex_inj B h

private theorem append_distinctFields {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hi : Function.Injective H.skeleton.terminal)
    (ha : (∃ i, B.keep.spin i = B.first) ∨ OutsideOld B (B.after.skeleton.terminal B.first))
    (hb : (∃ i, B.keep.spin i = B.second) ∨ OutsideOld B (B.after.skeleton.terminal B.second))
    (hne : B.after.skeleton.terminal B.first ≠ B.after.skeleton.terminal B.second) :
    Function.Injective B.after.skeleton.terminal := by
  have hn (i : Fin k) {j : Fin B.arity} (h : OutsideOld B (B.after.skeleton.terminal j)) :
      B.after.skeleton.terminal (B.keep.spin i) ≠ B.after.skeleton.terminal j := by
    intro he
    exact h _ (vertex_legal _ _) (he ▸ old_located B i)
  have decomp (i : Fin B.arity) :
      (∃ a, B.keep.spin a = i) ∨
        (i = B.first ∨ i = B.second) ∧ OutsideOld B (B.after.skeleton.terminal i) := by
    rcases B.exhaustive i with h | rfl | rfl
    · exact Or.inl h
    · exact ha.imp_right fun h => ⟨Or.inl rfl, h⟩
    · exact hb.imp_right fun h => ⟨Or.inr rfl, h⟩
  intro a b he
  rcases decomp a with ⟨i,rfl⟩ | ⟨ha,hoa⟩ <;> rcases decomp b with ⟨j,rfl⟩ | ⟨hb,hob⟩
  · exact congrArg B.keep.spin (kept_terminals_distinct B hi he)
  · exact (hn i hob he).elim
  · exact (hn j hoa he.symm).elim
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl

private def Anchored {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (W : ℝ) (i : Fin B.arity) : Prop :=
  ∃ a v, legalAddress H.skeleton a ∧ (a.2 = 1 ∨ AllowedLevel D W a.2) ∧
    Located B a v ∧ onAncestry B.after.skeleton v (B.after.skeleton.terminal i)

private theorem append_charged {D : Trial} {W W' : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (hW : W ≤ W') (B : AddressedAppend H)
    (xs : List (TreeAddress H.vertices)) (ys : List (Fin (B.after.vertices+1)))
    (ho : OnlyAppendVertices B xs ys)
    (hx : ∀ a ∈ xs, legalAddress H.skeleton a ∧ AllowedLevel D W' a.2)
    (hy : ∀ v ∈ ys, B.after.skeleton.level v = 1 ∨ AllowedLevel D W' (B.after.skeleton.level v))
    (h₀ : Anchored (D := D) B W' B.first) (h₁ : Anchored (D := D) B W' B.second)
    (hi : Function.Injective B.after.skeleton.terminal) : ChargedHistory D W' B.after := by
  refine ⟨hi, ?_, ?_⟩
  · intro v hz ht
    rcases ho v with ⟨i,rfl⟩ | ⟨a,ha,hl⟩ | hv
    · rw [keep_level]
      exact (h.interior i ((keep_level B i).symm.trans_ne hz)
        ((keep_level B i).symm.trans_ne ht)).mono hW
    · exact (located_level (hx a ha).1 hl).symm ▸ (hx a ha).2
    · exact (hy v hv).resolve_left ht
  · intro hn i j
    have hold := h.root (fun h0 => hn (h0.mono hW))
    have anchor (a : Fin B.arity) : Anchored (D := D) B W' a := by
      rcases B.exhaustive a with ⟨t,rfl⟩ | rfl | rfl
      · exact ⟨atVertex H.skeleton (H.skeleton.terminal t), _, vertex_legal _ _,
          Or.inl (H.skeleton.ends t), old_located B t, anc_refl _ _⟩
      · exact h₀
      · exact h₁
    obtain ⟨a,v,ha,hpa,hva,hvi⟩ := anchor i
    obtain ⟨b,w,hb,hpb,hwb,hwj⟩ := anchor j
    have nn (r : Level) (h : r = 1 ∨ AllowedLevel D W' r) : r ≠ 0 := by
      rintro rfl
      exact h.elim zero_ne_one hn
    have hm := root_meet_pos _ hold ha hb (nn _ hpa) (nn _ hpb)
    rw [← B.keep.ancestry _ _ ha hb, hva, hwb] at hm
    obtain ⟨z,hz,hzv,hzw⟩ := (root_meet_pos_iff B.after.skeleton
      (vertex_legal _ _) (vertex_legal _ _)).1 hm
    exact (root_meet_pos_iff B.after.skeleton (Or.inl (B.after.skeleton.ends i).symm)
      (Or.inl (B.after.skeleton.ends j).symm)).2
        ⟨z,hz,anc_trans _ hzv hvi,anc_trans _ hzw hwj⟩

private theorem old_anchored {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (i : Fin k) : Anchored (D := D) B W (B.keep.spin i) :=
  ⟨atVertex H.skeleton (H.skeleton.terminal i), _, vertex_legal _ _,
    Or.inl (H.skeleton.ends i), old_located B i, anc_refl _ _⟩

private theorem fresh_anchored {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {u : Fin (B.after.vertices+1)} {i : Fin B.arity}
    {a : TreeAddress H.vertices} (ha : legalAddress H.skeleton a) (hW : AllowedLevel D W a.2)
    (hu : Located B a u) (hi : FreshExit B u i) :
    Anchored (D := D) B W i :=
  ⟨a,u,ha,Or.inr hW,hu,exit_parent_ancestry B (fresh_exit_at B hi) (anc_refl _ _)⟩

private theorem oldPair_charged {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (i j : Fin k) (hij : i ≠ j) : ChargedHistory D W (A.oldPair i j hij).after := by
  let B := A.oldPair i j hij
  obtain ⟨hi,hj,ho,_⟩ := hA.1 i j hij
  apply append_charged h le_rfl B [] [] ho (by simp) (by simp)
  · rw [hi]
    exact old_anchored B i
  · rw [hj]
    exact old_anchored B j
  · apply append_distinctFields B h.distinctFields (Or.inl ⟨i,hi.symm⟩) (Or.inl ⟨j,hj.symm⟩)
    rw [hi,hj]
    exact fun he => hij (kept_terminals_distinct B h.distinctFields he)

private theorem oldFresh_charged {D : Trial} {W W' : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (hW : W ≤ W') {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (i : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hcharge : AllowedLevel D W' (choiceAddress D H.skeleton b).2) :
    ChargedHistory D W' (A.oldFresh i b).after := by
  let B := A.oldFresh i b
  obtain ⟨v,hv,hi,hfresh,ho,_⟩ := hA.2.1 i b hb
  have hleg := choice_legal hb
  have htop := (located_level hleg hv).trans_ne hcharge.2.1
  have hout := fresh_outside hfresh htop
  apply append_charged h hW B [choiceAddress D H.skeleton b] [_] ho
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨hleg,hcharge⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact Or.inl (B.after.skeleton.ends _)
  · rw [hi]
    exact old_anchored B i
  · exact fresh_anchored hleg hcharge hv hfresh
  · apply append_distinctFields B h.distinctFields (Or.inl ⟨i,hi.symm⟩) (Or.inr hout)
    intro he
    apply hout _ (vertex_legal H.skeleton (H.skeleton.terminal i))
    rw [hi] at he
    exact he ▸ old_located B i

private theorem separate_charged {D : Trial} {W W' : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (hW : W ≤ W') {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (hqb : AllowedLevel D W' (choiceAddress D H.skeleton b).2)
    (hqc : AllowedLevel D W' (choiceAddress D H.skeleton c).2) :
    ChargedHistory D W' (A.separate b c).after := by
  let B := A.separate b c
  obtain ⟨v,w,hv,hw,hfirst,hsecond,hd,ho,_⟩ := hA.2.2.1 b c hb hc
  have hlegb := choice_legal hb
  have hlegc := choice_legal hc
  have hV := (located_level hlegb hv).trans_ne hqb.2.1
  have hW₁ := (located_level hlegc hw).trans_ne hqc.2.1
  apply append_charged h hW B [_,_] [_,_] ho
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hlegb,hqb⟩
    · exact ⟨hlegc,hqc⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact Or.inl (B.after.skeleton.ends _)
  · exact fresh_anchored hlegb hqb hv hfirst
  · exact fresh_anchored hlegc hqc hw hsecond
  · exact append_distinctFields B h.distinctFields (Or.inr (fresh_outside hfirst hV))
      (Or.inr (fresh_outside hsecond hW₁)) (fun he => hV (hd he).2)

private theorem same_charged {D : Trial} {W W' : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (hW : W ≤ W') {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hqb : AllowedLevel D W' (choiceAddress D H.skeleton b).2) :
    ChargedHistory D W' (A.same b).after := by
  let B := A.same b
  obtain ⟨v,hv,hfirst,hsecond,hd,ho,_⟩ := hA.2.2.2.1 b hb
  have hleg := choice_legal hb
  have htop := (located_level hleg hv).trans_ne hqb.2.1
  apply append_charged h hW B [_] [_,_] ho
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨hleg,hqb⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact Or.inl (B.after.skeleton.ends _)
  · exact fresh_anchored hleg hqb hv hfirst
  · exact fresh_anchored hleg hqb hv hsecond
  · exact append_distinctFields B h.distinctFields (Or.inr (fresh_outside hfirst htop))
      (Or.inr (fresh_outside hsecond htop)) (fun he => htop (hd he).2)

private theorem branch_charged {D : Trial} {W W' : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : ChargedHistory D W H) (hW : W ≤ W') {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (b : AddressChoice H.vertices) (w : ℝ) (hb : legalChoice D H.skeleton b)
    (hw : w ∈ Ioo 0 (1-D.s)) (hgt : (choiceAddress D H.skeleton b).2 < freeQuantile D w)
    (hqb : AllowedLevel D W' (choiceAddress D H.skeleton b).2)
    (hqw : AllowedLevel D W' (freeQuantile D w)) :
    ChargedHistory D W' (A.branch b w).after := by
  let B := A.branch b w
  obtain ⟨v,z,hv,_,hz,_,hp,hfirst,hsecond,hd,ho,_⟩ := hA.2.2.2.2.1 b w hb hw hgt
  have hleg := choice_legal hb
  have htop := hz.trans_ne hqw.2.1
  have hanc : onAncestry B.after.skeleton v z := hp ▸ anc_parent B.after.skeleton z
  have hs {i : Fin B.arity} (hf : FreshExit B z i) : Anchored (D := D) B W' i :=
    ⟨_,v,hleg,Or.inr hqb,hv,exit_parent_ancestry B (fresh_exit_at B hf) hanc⟩
  apply append_charged h hW B [_] [z,_,_] ho
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨hleg,hqb⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (hz ▸ hqw)
    · exact Or.inl (B.after.skeleton.ends _)
    · exact Or.inl (B.after.skeleton.ends _)
  · exact hs hfirst
  · exact hs hsecond
  · exact append_distinctFields B h.distinctFields (Or.inr (fresh_outside hfirst htop))
      (Or.inr (fresh_outside hsecond htop)) (fun he => htop (hd he).2)

private theorem independent_charged {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) (hc : AllowedLevel D W (freeQuantile D w)) :
    ChargedHistory D W (A.independent w) := by
  let J := A.independent w
  let T := J.skeleton
  obtain ⟨z,hz,hm,hvertices,_,_⟩ := hA.2.2.2.2.2 w hw
  have hne : T.terminal (0 : Fin 2) ≠ T.terminal (1 : Fin 2) := by
    intro h
    change addressMeet T (T.terminal 0, 1) (T.terminal 1, 1) = _ at hm
    have he : addressMeet T (T.terminal 0, 1) (T.terminal 1, 1) = 1 := by simp [addressMeet,h]
    exact hc.2.1 (hm.symm.trans he)
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  · intro i h0 h1
    rcases hvertices i with rfl | rfl | rfl | rfl
    · exact (h0 T.rootLevel).elim
    · exact hz ▸ hc
    · exact (h1 (T.ends _)).elim
    · exact (h1 (T.ends _)).elim
  · intro hn i j
    have hq : 0 < freeQuantile D w :=
      lt_of_le_of_ne bot_le (fun he => hn (he.symm ▸ hc))
    have hpos : 0 < addressMeet T (T.terminal (0 : Fin 2), 1) (T.terminal (1 : Fin 2), 1) :=
      hm.symm ▸ hq
    have hqba : 0 < addressMeet T (T.terminal (1 : Fin 2), 1) (T.terminal (0 : Fin 2), 1) := by
      have h₀ : legalAddress T (T.terminal 0, 1) := Or.inl (T.ends 0).symm
      have h₁ : legalAddress T (T.terminal 1, 1) := Or.inl (T.ends 1).symm
      obtain ⟨a,ha,h1,h2⟩ := (root_meet_pos_iff T h₀ h₁).1 hpos
      exact (root_meet_pos_iff T h₁ h₀).2 ⟨a,ha,h2,h1⟩
    fin_cases i <;> fin_cases j
    · simp [addressMeet]
    · exact hpos
    · exact hqba
    · simp [addressMeet]

private def pairDefect {D : Trial} (X : RawTreeTest D) (ab : Fin X.arity × Fin X.arity)
    (σ : Fin X.arity → SourceSpin D) : ℝ :=
  sourceDefect D (pairMeet X.history.original ab) (σ ab.1) (σ ab.2)

private structure DecoratedTest (D : Trial) where
  raw : RawTreeTest D
  arity_pos : 0 < raw.arity
  coefficient : ℝ
  coefficient_nonneg : 0 ≤ coefficient
  pairs : List (Fin raw.arity × Fin raw.arity)
  distinct : ∀ ab ∈ pairs, ab.1 ≠ ab.2
  bound : ∀ σ, |raw.test σ| ≤ coefficient * (pairs.map (fun ab => |pairDefect raw ab σ|)).prod

private theorem abs_sourceProbeFeature (D : Trial) (c : Fin 2) (σ : SourceSpin D) :
    |sourceProbeFeature D c σ| = 1 := by
  unfold sourceProbeFeature
  cases σ (probeSite D c) <;> norm_num [Paper.spinSign]

private theorem sourcePairTest_abs (D : Trial) (c : Fin 2) (z : Level) (σ τ : SourceSpin D) :
    |sourcePairTest D c (sourceDefect D) z σ τ| = |sourceDefect D z σ τ| := by
  simp only [sourcePairTest, abs_mul, abs_sourceProbeFeature, one_mul]

private def DecoratedTest.insert {D : Trial} (X : DecoratedTest D)
    (B : AddressedAppend X.raw.history) (c : Fin 2) : DecoratedTest D where
  raw := X.raw.insert B (sourcePairTest D c (sourceDefect D))
  arity_pos := Nat.zero_lt_of_lt B.first.isLt
  coefficient := X.coefficient
  coefficient_nonneg := X.coefficient_nonneg
  pairs := (B.first,B.second) :: X.pairs.map fun ab => (B.keep.spin ab.1, B.keep.spin ab.2)
  distinct := by
    intro ab h
    rcases List.mem_cons.mp h with rfl | h
    · exact B.distinct
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact fun he => X.distinct a ha (B.keep.spin_injective he)
  bound := by
    intro σ
    change (Fin B.arity → SourceSpin D) at σ
    let P (ab : Fin B.arity × Fin B.arity) :=
      |sourceDefect D (pairMeet B.after.original ab) (σ ab.1) (σ ab.2)|
    let z := pairMeet B.after.original (B.first,B.second)
    have he (ab : Fin X.raw.arity × Fin X.raw.arity) :
        P (B.keep.spin ab.1, B.keep.spin ab.2) =
          |pairDefect X.raw ab (σ ∘ B.keep.spin)| := by
      rcases ab with ⟨i,j⟩
      dsimp only [P]
      rw [pairMeet_keep B i j]
      rfl
    change |X.raw.test (σ ∘ B.keep.spin) *
        sourcePairTest D c (sourceDefect D) z (σ B.first) (σ B.second)| ≤
      X.coefficient * (((B.first,B.second) :: X.pairs.map (fun ab =>
        (B.keep.spin ab.1, B.keep.spin ab.2))).map P).prod
    simp only [abs_mul, sourcePairTest_abs, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, he]
    let r := |sourceDefect D z (σ B.first) (σ B.second)|
    change |X.raw.test (σ ∘ B.keep.spin)| * r ≤ X.coefficient *
      (r * (X.pairs.map fun ab => |pairDefect X.raw ab (σ ∘ B.keep.spin)|).prod)
    exact (mul_le_mul_of_nonneg_right (X.bound _) (abs_nonneg _)).trans_eq (by ring)

private def independentDecorated {D : Trial} (H : HistoryTree 2) (c : Fin 2) : DecoratedTest D where
  raw := rawIndependentTest D H (sourcePairTest D c (sourceDefect D))
  arity_pos := by change 0 < 2; decide
  coefficient := 1
  coefficient_nonneg := zero_le_one
  pairs := [((0 : Fin 2), (1 : Fin 2))]
  distinct := by
    simp only [List.mem_singleton]
    rintro _ rfl
    change (0 : Fin 2) ≠ 1
    decide
  bound := by
    intro σ
    simp only [rawIndependentTest, pairDefect, pairMeet, sourcePairTest_abs, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    exact le_rfl

private def baseDecorated {D : Trial} (X : RawTreeTest D) (hX : 0 < X.arity) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ σ, |X.test σ| ≤ B) : DecoratedTest D :=
  ⟨X, hX, B, hB, [], by simp, by simpa using h⟩

private def totalLabels {D : Trial} (xs : List (DecoratedTest D)) :=
  (xs.map fun X => X.raw.arity).sum

private def totalPairs {D : Trial} (xs : List (DecoratedTest D)) :=
  (xs.map fun X => X.pairs.length).sum

private def totalCoefficient {D : Trial} (xs : List (DecoratedTest D)) :=
  (xs.map fun X => X.coefficient).prod

private theorem totalCoefficient_nonneg {D : Trial} (xs : List (DecoratedTest D)) :
    0 ≤ totalCoefficient xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons X xs ih => exact mul_nonneg X.coefficient_nonneg ih

private theorem length_le_totalLabels {D : Trial} (xs : List (DecoratedTest D)) :
    xs.length ≤ totalLabels xs := by
  induction xs with
  | nil => exact le_rfl
  | cons X xs ih =>
    have := X.arity_pos
    change xs.length + 1 ≤ X.raw.arity + totalLabels xs
    omega

private def testSpinLaw {D : Trial} (X : RawTreeTest D) (ζ : SourceParameters) :
    Measure (Fin X.arity → SourceSpin D) :=
  let G := X.history.original
  (rawLaw (twoProbeRow D ζ) G.level G.tree).map (fun z i => spinAt (G.labels i) z.2)

private theorem measurable_testSpin {D : Trial} (X : RawTreeTest D) :
    Measurable (fun z : RowRecord ((D.N - 1)+2) X.arity X.history =>
      fun i => spinAt (X.history.original.labels i) z.2) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin X.history.original.tree
      (X.history.original.labels i)).comp measurable_snd

private theorem testSpinLaw_prob {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (dom : sourceTestDomain D K trial)
    (X : RawTreeTest D) (ζ : SourceParameters) : IsProbabilityMeasure (testSpinLaw X ζ) := by
  let G := X.history.original
  let _ : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) :=
    (normal D K trial dom.2.1 dom.2.2 ζ).2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold testSpinLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_testSpin X).aemeasurable).2 inferInstance

private theorem testSpinLaw_value {D : Trial} (X : RawTreeTest D) (ζ : SourceParameters)
    (P : SourceTest D X.arity) :
    (∫ s, P s ∂testSpinLaw X ζ) = originalTestValue D ζ X.history.original P :=
  integral_map (measurable_testSpin X).aemeasurable (measurable_of_finite P).aestronglyMeasurable

private theorem finite_prod_list_get {α M : Type*} [CommMonoid M] (xs : List α) (f : α → M) :
    (xs.map f).prod = ∏ i : Fin xs.length, f (xs.get i) := by
  rw [← List.prod_ofFn]
  simp

private theorem finite_sum_list_get {α M : Type*} [AddCommMonoid M] (xs : List α) (f : α → M) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [← List.sum_ofFn]
  simp

private theorem terminalJet_bound {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (ζ : SourceParameters) (xs : List (DecoratedTest D))
    {C W : ℝ} (hC : 0 ≤ C)
    (hcount : totalPairs xs = 4)
    (hI : ∀ X ∈ xs, ChargedHistory D W X.raw.history)
    (hM : ∀ X ∈ xs, ∀ ab ∈ X.pairs, originalTestValue D ζ X.raw.history.original
      (fun σ => |pairDefect X.raw ab σ| ^ 4) ≤ C * fourthCharge D (pairMeet X.raw.history.original ab)) :
    |sourceJet A ζ [] (xs.map DecoratedTest.raw)| ≤ C * totalCoefficient xs * W := by
  let I := Fin xs.length
  let X (i : I) := xs.get i
  let S (i : I) := Fin (X i).raw.arity → SourceSpin D
  let μ (i : I) : Measure (S i) := testSpinLaw (X i).raw ζ
  let _ (i : I) : IsProbabilityMeasure (μ i) := testSpinLaw_prob normal dom (X i).raw ζ
  have hc : (∑ i : I, (X i).pairs.length) = 4 :=
    (finite_sum_list_get xs (fun x => x.pairs.length)).symm.trans hcount
  let e : (Σ i : I, Fin (X i).pairs.length) ≃ Fin 4 := finSigmaFinEquiv.trans (finCongr hc)
  let δ (i : I) (j : Fin (X i).pairs.length) (σ : S i) :=
    |pairDefect (X i).raw ((X i).pairs.get j) σ|
  let f (j : Fin 4) := (e.symm j).1
  let Δ (j : Fin 4) : S (f j) → ℝ := δ _ (e.symm j).2
  let B := totalCoefficient xs
  have hB : 0 ≤ B := totalCoefficient_nonneg xs
  have hδ (j : Fin 4) : Integrable (fun s => |Δ j s| ^ 4) (μ (f j)) :=
    Integrable.of_finite
  have hw (j : Fin 4) : (∫ s, |Δ j s| ^ 4 ∂μ (f j)) ≤ C * W := by
    let i := f j
    let ab := (X i).pairs.get (e.symm j).2
    have hx : X i ∈ xs := List.get_mem ..
    have hab : ab ∈ (X i).pairs := List.get_mem ..
    change (∫ s, abs (abs (pairDefect (X i).raw ab s)) ^ 4 ∂μ i) ≤ _
    rw [show (fun s : S i => abs (abs (pairDefect (X i).raw ab s)) ^ 4) =
      (fun s : S i => |pairDefect (X i).raw ab s| ^ 4) by simp only [abs_abs]]
    rw [show μ i = testSpinLaw (X i).raw ζ from rfl, testSpinLaw_value]
    exact (hM _ hx _ hab).trans
      (mul_le_mul_of_nonneg_left ((hI _ hx).pair ((X i).distinct _ hab)).2.2 hC)
  let H (s : (i : I) → S i) := ∏ i, (X i).raw.test (s i)
  let Q (s : (i : I) → S i) := B * ∏ j, Δ j (s (f j))
  have hmajor (s : (i : I) → S i) : |H s| ≤ Q s := by
    have hp : ∏ i : I, ∏ j, δ i j (s i) = ∏ j : Fin 4, Δ j (s (f j)) := by
      let p (a : Σ i : I, Fin (X i).pairs.length) := δ a.1 a.2 (s a.1)
      calc
        _ = ∏ a, p a := (Fintype.prod_sigma p).symm
        _ = ∏ a, Δ (e a) (s (f (e a))) :=
          Finset.prod_congr rfl fun a _ => congrArg p (e.symm_apply_apply a).symm
        _ = _ := e.prod_comp (fun j => Δ j (s (f j)))
    have hb : (∏ i : I, (X i).coefficient) = B := (finite_prod_list_get _ _).symm
    change |∏ i : I, (X i).raw.test (s i)| ≤ _
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ i : I, (X i).coefficient * ∏ j, δ i j (s i) := by
        apply Finset.prod_le_prod₀
        · exact fun _ _ => abs_nonneg _
        · intro i _
          rw [← finite_prod_list_get ((X i).pairs) (fun ab => |pairDefect (X i).raw ab (s i)|)]
          exact (X i).bound (s i)
      _ = Q s := by rw [Finset.prod_mul_distrib, hb, hp]
  have hEq : sourceJet A ζ [] (xs.map DecoratedTest.raw) = ∫ s, H s ∂Measure.pi μ := by
    rw [show (∫ s, H s ∂Measure.pi μ) = ∏ i, ∫ s, (X i).raw.test s ∂μ i from
      integral_fintype_prod_eq_prod _]
    simp only [sourceJet, List.map_map]
    rw [finite_prod_list_get]
    exact Finset.prod_congr rfl fun i _ => (testSpinLaw_value _ _ _).symm
  have hI' : Integrable Q (Measure.pi μ) := Integrable.of_finite
  have hBound := taylorFourthIndependentOccurrenceIntegralV2 μ f Δ (fun _ => B) B hB
    (Eventually.of_forall fun _ => by simp only [abs_of_nonneg hB, le_refl]) hδ
  rw [hEq]
  calc
    _ ≤ ∫ s, Q s ∂Measure.pi μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := H) hI'
        (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hmajor s)
    _ ≤ (B / 4) * ∑ j, ∫ s, |Δ j s| ^ 4 ∂μ (f j) := le_abs_self _ |>.trans hBound
    _ ≤ C * B * W := by
      calc
        _ ≤ (B / 4) * ∑ _ : Fin 4, C * W :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hw j) (by positivity)
        _ = C * B * W := by simp only [Fin.sum_univ_four]; ring

private theorem abs_integral_budget {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} {B C mass extra : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hμ : μ.real univ ≤ mass)
    (hg : Integrable g μ) (hprice : (∫ x, g x ∂μ) ≤ mass * extra)
    (h : ∀ᵐ x ∂μ, |f x| ≤ C * (B + g x)) :
    |∫ x, f x ∂μ| ≤ C * mass * (B + extra) := by
  have hI : Integrable (fun x => C * (B + g x)) μ := ((integrable_const B).add hg).const_mul C
  calc
    _ ≤ ∫ x, C * (B + g x) ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := f) hI
        (by simpa only [Real.norm_eq_abs] using h)
    _ = C * (μ.real univ * B + ∫ x, g x ∂μ) := by
      rw [integral_const_mul, integral_add (f := fun _ => B) (integrable_const B) hg,
        integral_const, smul_eq_mul]
    _ ≤ C * (mass * B + mass * extra) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hμ hB) hprice) hC
    _ = _ := by ring

private theorem abs_rankedSource_budget {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    (hk : 0 < k) (hsize : k ≤ 16) (F : RankedSourceTests v k)
    (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g (freeRanks D.s)) (hg₀ : ∀ w, 0 ≤ g w)
    (W C : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hO : ∀ i j, |F.oldPair i j| ≤ C * (W + ∫ w, g w ∂freeRanks D.s))
    (hF : ∀ i, ∀ᵐ b ∂addressRankMeasure D T, |F.oldFresh i b| ≤
      C * (W + (∫ w, g w ∂freeRanks D.s) + rankPay g b))
    (hSep : ∀ᵐ b ∂addressRankMeasure D T, ∀ᵐ c ∂addressRankMeasure D T, |F.separate b c| ≤
      C * (W + (∫ w, g w ∂freeRanks D.s) + rankPay g b + rankPay g c))
    (hSame : ∀ᵐ b ∂addressRankMeasure D T, |F.same b| ≤
      C * (W + (∫ w, g w ∂freeRanks D.s) + rankPay g b))
    (hBranch : ∀ᵐ b ∂addressRankMeasure D T,
      ∀ᵐ w ∂(freeRanks D.s).restrict {w | (choiceAddress D T b).2 < freeQuantile D w},
        |F.branch b w| ≤ C * (W + (∫ w, g w ∂freeRanks D.s) + rankPay g b + g w))
    (hIndep : ∀ᵐ w ∂freeRanks D.s, |F.independent w| ≤
      C * (W + (∫ w, g w ∂freeRanks D.s) + g w)) :
    |rankedSourceEvaluation D T F| ≤ 10000 * C * (W + ∫ w, g w ∂freeRanks D.s) := by
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let U := ∫ w, g w ∂ν
  let B := W + U
  let a : AddressChoice v → ℝ := rankPay g
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hU : 0 ≤ U := integral_nonneg hg₀
  have hB : 0 ≤ B := add_nonneg hW hU
  have hUB : U ≤ B := le_add_of_nonneg_left hW
  have ha₀ (b : AddressChoice v) : 0 ≤ a b := by cases b <;> first | exact le_rfl | exact hg₀ _
  have hk' : (k : ℝ) ≤ 16 := by exact_mod_cast hsize
  have hω : ω.real univ ≤ 16 := (Marked.addressRankMeasure_real_univ_le D T hk).trans hk'
  have hν : ν.real univ ≤ 1 := Marked.freeRanks_real_univ_le D
  obtain ⟨hai, hap⟩ := integral_rankPay_le D T hg hgi hg₀
  have hap' : (∫ b, a b ∂ω) ≤ 16 * U :=
    hap.trans (mul_le_mul_of_nonneg_right hk' hU)
  have addressBound {f : AddressChoice v → ℝ} {C' B' : ℝ} (hC' : 0 ≤ C') (hB' : 0 ≤ B')
      (hf : ∀ᵐ b ∂ω, |f b| ≤ C' * (B' + a b)) :
      |∫ b, f b ∂ω| ≤ C' * 16 * (B' + U) :=
    abs_integral_budget hB' hC' hω hai hap' hf
  have freeBound {f : ℝ → ℝ} (s : Set ℝ) {B' : ℝ} (hB' : 0 ≤ B')
      (hf : ∀ᵐ w ∂ν.restrict s, |f w| ≤ C * (B' + g w)) :
      |∫ w in s, f w ∂ν| ≤ C * (B' + U) := by
    have hm : (ν.restrict s).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact (measureReal_mono (subset_univ s)).trans hν
    have hp : (∫ w in s, g w ∂ν) ≤ 1 * U := by
      rw [one_mul]
      exact integral_mono_measure (Measure.restrict_le_self (s := s))
        (Eventually.of_forall hg₀) hgi
    simpa only [mul_one] using abs_integral_budget hB' hC hm hgi.restrict hp hf
  have old : |∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j| ≤
      (16:ℝ)^2 * (C * B) := by
    have hi (i j : Fin k) : |if i = j then 0 else F.oldPair i j| ≤ C * B := by
      split_ifs
      · simpa only [abs_zero] using mul_nonneg hC hB
      · exact hO i j
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => hi i j)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ = (k : ℝ)^2 * (C * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' _) (mul_nonneg hC hB)
  have fresh : |∑ i : Fin k, ∫ b, F.oldFresh i b ∂ω| ≤ 16 * (C * 16 * (B + U)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ =>
      addressBound hC hB (hF i)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)
  have sep : |∫ b, (∫ c, F.separate b c ∂ω) ∂ω| ≤ C * 16 * 16 * (B + U + U) := by
    apply addressBound (C' := C*16) (B' := B + U) (by positivity) (add_nonneg hB hU)
    filter_upwards [hSep] with b hb
    exact (addressBound hC (add_nonneg hB (ha₀ b)) hb).trans_eq (by ring)
  have same : |∫ b, cdf D (choiceAddress D T b).2 * F.same b ∂ω| ≤ C * 16 * (B + U) := by
    apply addressBound hC hB
    filter_upwards [hSame] with b hb
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cdf D (choiceAddress D T b).2 from Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans hb
  have branch : |∫ b, (∫ w in {w | (choiceAddress D T b).2 < freeQuantile D w},
      F.branch b w ∂ν) ∂ω| ≤ C * 16 * (B + U + U) := by
    apply addressBound hC (add_nonneg hB hU)
    filter_upwards [hBranch] with b hb
    exact (freeBound _ (add_nonneg hB (ha₀ b)) hb).trans_eq (by ring)
  have ind : |∫ w, F.independent w ∂ν| ≤ C * (B + U) := by
    have h := abs_integral_budget hB hC hν hgi (le_of_eq (one_mul U).symm) hIndep
    simpa only [mul_one] using h
  have mul_ind : |D.s * (∫ w, F.independent w ∂ν)| ≤ C * (B + U) := by
    rw [abs_mul, abs_of_pos D.floorRange.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (D.floorRange.2.trans (by norm_num))).trans ind
  have htriangle (o a b c d e : ℝ) :
      |o - 2*a + b + c + d + e| ≤ |o| + 2*|a| + |b| + |c| + |d| + |e| := by
    have h₁ := abs_sub o (2*a)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
    linarith only [h₁, abs_add_le (o-2*a) b, abs_add_le (o-2*a+b) c,
      abs_add_le (o-2*a+b+c) d, abs_add_le (o-2*a+b+c+d) e]
  unfold rankedSourceEvaluation
  change |_| ≤ 10000 * C * B
  refine (htriangle ..).trans ?_
  nlinarith only [old, fresh, sep, same, branch, mul_ind,
    mul_nonneg hC (sub_nonneg.mpr hUB), mul_nonneg hC hB]

private theorem abs_sourceEvaluation_budget {D : Trial} (X : DecoratedTest D)
    {A : AddressedSource D X.raw.history} (hA : CanonicalAppendGeometry A)
    (hρ : 0 < D.ρ) (htop : freeMeasure D {1} = 0)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hH : ChargedHistory D W X.raw.history)
    (hk : X.raw.arity ≤ 16)
    (color : Fin 2) (receive : List (RawTreeTest D) → ℝ)
    (hins : ∀ (B : AddressedAppend X.raw.history) (V : ℝ), W ≤ V →
      ChargedHistory D V B.after →
      |receive [(X.insert B color).raw]| ≤ C * (V + ∫ w, rankCharge D w ∂freeRanks D.s))
    (hind : ∀ (J : HistoryTree 2) (V : ℝ), W ≤ V → ChargedHistory D V J →
      |receive [X.raw, (independentDecorated (D := D) J color).raw]| ≤
        C * (V + ∫ w, rankCharge D w ∂freeRanks D.s)) :
    |sourceEvaluationFor X.raw A (sourcePairTest D color (sourceDefect D)) receive| ≤
      10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  let T := X.raw.history.skeleton
  let g := rankCharge D
  let U := ∫ w, g w ∂freeRanks D.s
  let a := rankPay (v := X.raw.history.vertices) g
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hi : Integrable (fourthCharge D) (freeMeasure D) :=
    (integrable_overlapMoment D hρ 4).add (integrable_const _)
  have hgi : Integrable g (freeRanks D.s) := by
    have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
    have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
      parisiFreeQuantile_printed_open_map D.profile.val D.s
    have h := (integrable_map_measure (fourthCharge_continuous D hρ).measurable.aestronglyMeasurable
      hm.aemeasurable).mp (hmap.symm ▸ hi)
    exact h
  have ha₀ (b : AddressChoice X.raw.history.vertices) : 0 ≤ a b := rankPay_nonneg b
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have ha := ae_charged_address hρ htop hW hH
  have hf := rankCharge_ae D htop
  unfold sourceEvaluationFor
  apply abs_rankedSource_budget T X.arity_pos hk _ g (rankCharge_measurable D hρ) hgi
    (rankCharge_nonneg D) W C hW hC <;> dsimp only
  · intro i j
    split_ifs with he
    · exact hins _ W le_rfl (oldPair_charged hH hA i j he)
    · simpa only [abs_zero] using mul_nonneg hC (add_nonneg hW hU)
  · intro i
    filter_upwards [ha] with b hb
    have hV : W ≤ W + a b := le_add_of_nonneg_right (ha₀ b)
    exact (hins _ _ hV (oldFresh_charged hH hV hA i b hb.1 hb.2)).trans_eq (by ring)
  · filter_upwards [ha] with b hb
    filter_upwards [ha] with c hc
    have hV : W ≤ W + a b + a c :=
      (le_add_of_nonneg_right (ha₀ b)).trans (le_add_of_nonneg_right (ha₀ c))
    have hb' := hb.2.mono (le_add_of_nonneg_right (ha₀ c))
    have hc' := hc.2.mono (by linarith only [ha₀ b] : W + a c ≤ W + a b + a c)
    exact (hins _ _ hV (separate_charged hH hV hA b c hb.1 hc.1 hb' hc')).trans_eq (by ring)
  · filter_upwards [ha] with b hb
    have hV : W ≤ W + a b := le_add_of_nonneg_right (ha₀ b)
    exact (hins _ _ hV (same_charged hH hV hA b hb.1 hb.2)).trans_eq (by ring)
  · filter_upwards [ha] with b hb
    let s := {w : ℝ | (choiceAddress D T b).2 < freeQuantile D w}
    have hs : MeasurableSet s := measurableSet_lt measurable_const
      (parisiFreeQuantile_measurable D.profile.val D.s)
    filter_upwards [ae_restrict_of_ae (s := s) hf,
      ae_restrict_mem (μ := freeRanks D.s) hs] with w hw hws
    have hV : W ≤ W + a b + g w :=
      (le_add_of_nonneg_right (ha₀ b)).trans (le_add_of_nonneg_right (rankCharge_nonneg D w))
    have hb' := hb.2.mono (le_add_of_nonneg_right (rankCharge_nonneg D w))
    have hw' : AllowedLevel D (W + a b + g w) (freeQuantile D w) :=
      ⟨hw.2.1, hw.2.2, le_add_of_nonneg_left (add_nonneg hW (ha₀ b))⟩
    exact (hins _ _ hV (branch_charged hH hV hA b w hb.1 hw.1 hws hb' hw')).trans_eq (by ring)
  · filter_upwards [hf] with w hw
    have hV : W ≤ W + g w := le_add_of_nonneg_right (rankCharge_nonneg D w)
    have hw' : AllowedLevel D (W + g w) (freeQuantile D w) :=
      ⟨hw.2.1, hw.2.2, le_add_of_nonneg_left hW⟩
    exact (hind _ _ hV (independent_charged hA hw.1 hw')).trans_eq (by ring)

private theorem abs_differentiate_budget {D : Trial} (A : SourceChoices D)
    (hA : RealizedSourceChoices D A) (hρ : 0 < D.ρ) (htop : freeMeasure D {1} = 0)
    (color : Fin 2) (xs : List (DecoratedTest D)) (hsize : totalLabels xs ≤ 16)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hcharged : ∀ X ∈ xs, ChargedHistory D W X.raw.history)
    (receive : List (RawTreeTest D) → ℝ)
    (hrec : ∀ (ys : List (DecoratedTest D)) (V : ℝ), W ≤ V →
      (∀ Y ∈ ys, ChargedHistory D V Y.raw.history) →
      totalLabels ys ≤ totalLabels xs + 2 → totalPairs ys = totalPairs xs + 1 →
      totalCoefficient ys = totalCoefficient xs →
      |receive (ys.map DecoratedTest.raw)| ≤ C * (V + ∫ w, rankCharge D w ∂freeRanks D.s)) :
    |differentiateSourceProduct A color receive (xs.map DecoratedTest.raw)| ≤
      (xs.length : ℝ) * (10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s)) := by
  induction xs generalizing receive with
  | nil => simp [differentiateSourceProduct]
  | cons X xs ih =>
    have htail : ∀ Y ∈ xs, ChargedHistory D W Y.raw.history :=
      fun Y hy => hcharged Y (by simp [hy])
    have hx := hcharged X (by simp)
    have hk : X.raw.arity ≤ 16 := by
      change X.raw.arity + totalLabels xs ≤ 16 at hsize
      omega
    have hh : |sourceEvaluationFor X.raw (A _ X.raw.history)
        (sourcePairTest D color (sourceDefect D))
        (fun ys => receive (ys ++ xs.map DecoratedTest.raw))| ≤
        10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
      apply abs_sourceEvaluation_budget X (hA _ _ X.arity_pos).1 hρ htop hW hC hx hk color
      · intro B V hV hb
        have ha := (Marked.addressedAppend_arity_bounds B).2
        exact hrec (X.insert B color :: xs) V hV
          (by
            intro Z hZ
            rcases List.mem_cons.mp hZ with rfl | hZ
            · exact hb
            · exact (htail Z hZ).mono hV)
          (by change B.arity + totalLabels xs ≤ X.raw.arity + totalLabels xs + 2; omega)
          (by simp [totalPairs, DecoratedTest.insert]; omega)
          rfl
      · intro J V hV hj
        exact hrec (X :: independentDecorated J color :: xs) V hV
          (by
            intro Z hZ
            simp only [List.mem_cons] at hZ
            rcases hZ with rfl | rfl | hZ
            · exact hx.mono hV
            · exact hj
            · exact (htail Z hZ).mono hV)
          (by change X.raw.arity + (2 + totalLabels xs) ≤ X.raw.arity + totalLabels xs + 2; omega)
          (by change X.pairs.length + (1 + totalPairs xs) = X.pairs.length + totalPairs xs + 1; omega)
          (by change X.coefficient * (1 * totalCoefficient xs) =
            X.coefficient * totalCoefficient xs; rw [one_mul])
    have ht := ih (by change X.raw.arity + totalLabels xs ≤ 16 at hsize; omega)
      htail (fun ys => receive (X.raw :: ys)) (by
        intro ys V hV hc hL hp ha
        exact hrec (X :: ys) V hV
          (by
            intro Z hZ
            rcases List.mem_cons.mp hZ with rfl | hZ
            · exact hx.mono hV
            · exact hc Z hZ)
          (by change X.raw.arity + totalLabels ys ≤ X.raw.arity + totalLabels xs + 2; omega)
          (by change X.pairs.length + totalPairs ys = X.pairs.length + totalPairs xs + 1; omega)
          (by change X.coefficient * totalCoefficient ys = X.coefficient * totalCoefficient xs; rw [ha]))
    simp only [List.map_cons, differentiateSourceProduct]
    refine (abs_add_le _ _).trans ((add_le_add hh ht).trans_eq ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private theorem incidentHalf_bound (D : Trial) (β : ℝ) (heq : D.β = β) :
    |incidentVariance D / 2| ≤ β ^ 2 + 1 := by
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hθ : (D.N : ℝ) - 1 ≤ D.N := by linarith
  have ho : oldTime D ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr D.timeRange.2, oldTimeBound D⟩
  have hα := Marked.incidentVariance_nonneg D
  rw [abs_of_nonneg (div_nonneg hα (by norm_num))]
  have h : incidentVariance D ≤ β ^ 2 := by
    unfold incidentVariance
    rw [heq, mul_div_assoc]
    apply (mul_le_of_le_one_right (mul_nonneg (sq_nonneg β) ho.1) ((div_le_one hN).2 hθ)).trans
    exact mul_le_of_le_one_right (sq_nonneg β) ho.2
  linarith only [h, sq_nonneg β]

private def jetConstant (β : ℝ) : ℝ := 160000 * (β^2 + 1)

private theorem jetConstant_pos (β : ℝ) : 0 < jetConstant β := by
  unfold jetConstant
  positivity

set_option maxHeartbeats 1000000 in
private theorem sourceJet_fourth_bound {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (β : ℝ) (hβ : D.β = β) (ζ : SourceParameters) {C : ℝ} (hC : 0 ≤ C)
    (hMoment : ∀ (X : DecoratedTest D), X.raw.arity ≤ 16 → ∀ ab ∈ X.pairs,
      AllowedLevel D (fourthCharge D (pairMeet X.raw.history.original ab))
        (pairMeet X.raw.history.original ab) →
      originalTestValue D ζ X.raw.history.original (fun σ => |pairDefect X.raw ab σ| ^ 4) ≤
        C * fourthCharge D (pairMeet X.raw.history.original ab))
    (moves : List (Fin 2)) (xs : List (DecoratedTest D)) (W : ℝ) (hW : 0 ≤ W)
    (hI : ∀ X ∈ xs, ChargedHistory D W X.raw.history)
    (hsize : totalLabels xs + 2 * moves.length ≤ 16)
    (hcount : totalPairs xs + moves.length = 4) :
    |sourceJet A ζ moves (xs.map DecoratedTest.raw)| ≤
      jetConstant β ^ moves.length * C * totalCoefficient xs *
        (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  have hρ := sourceTestDomain_time_pos dom
  have hTop := no_terminal_atom dom
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hG := (jetConstant_pos β).le
  have member_size (ys : List (DecoratedTest D)) (Y : DecoratedTest D) (hY : Y ∈ ys) :
      Y.raw.arity ≤ totalLabels ys :=
    List.le_sum_of_mem (List.mem_map_of_mem hY)
  induction moves generalizing W xs with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, add_zero] at hsize hcount
    have h := terminalJet_bound normal dom A ζ xs hC hcount hI (by
      intro X hx ab hab
      have hp := (hI X hx).pair (X.distinct ab hab)
      exact hMoment X ((member_size xs X hx).trans hsize) ab hab ⟨hp.1,hp.2.1,le_rfl⟩)
    simp only [List.length_nil, pow_zero, one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU)
      (mul_nonneg hC (totalCoefficient_nonneg _)))
  | cons color moves ih =>
    have hk : totalLabels xs ≤ 16 := by omega
    let L := jetConstant β ^ moves.length * C * totalCoefficient xs
    have hL : 0 ≤ L := by dsimp [L]; positivity [totalCoefficient_nonneg xs]
    have hstep := abs_differentiate_budget A hA hρ hTop color xs hk hW hL hI
      (sourceJet A ζ moves) (by
        intro ys V hV hY hlabels hp ha
        have hs : totalLabels ys + 2 * moves.length ≤ 16 := by
          simp only [List.length_cons] at hsize
          omega
        have hc : totalPairs ys + moves.length = 4 := by
          simp only [List.length_cons] at hcount
          omega
        simpa only [L, ha] using ih ys V (hW.trans hV) hY hs hc)
    have hlen : (xs.length : ℝ) ≤ 16 := by exact_mod_cast (length_le_totalLabels xs).trans hk
    simp only [sourceJet, abs_mul, List.length_cons, pow_succ']
    calc
      _ ≤ (β^2+1) * ((xs.length : ℝ) * (10000 * L * (W + U))) :=
        mul_le_mul (incidentHalf_bound D β hβ) hstep (abs_nonneg _) (by positivity)
      _ ≤ (β^2+1) * (16 * (10000 * L * (W + U))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) (by positivity)
      _ = _ := by dsimp [jetConstant, L, U]; ring

open private single_fork_schedule_antitone from SKUpper.Assemblies.III.TaylorFourthOccurrenceV2

private theorem chargedHistory_original {D : Trial} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (hl : ∀ n, H.original.level n = 0 ∨ H.original.level n = 1 ∨
      AllowedLevel D W (H.original.level n))
    (hm : ∀ i j, i ≠ j → pairMeet H.original (i,j) ∈ Ioo (0 : Level) 1) :
    ChargedHistory D W H := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    by_contra hn
    have hlt := (hm i j hn).2
    rw [pair_meet_address, he] at hlt
    simp [addressMeet] at hlt
  · intro v h0 h1
    obtain ⟨a,n,hn,he⟩ := H.contraction.onto v
    have h := (H.contraction.location a n hn).2
    rw [he] at h
    change H.skeleton.level v = H.original.level n at h
    rw [h]
    exact ((hl n).resolve_left (h.symm.trans_ne h0)).resolve_left (h.symm.trans_ne h1)
  · intro _ i j
    by_cases hi : i = j
    · subst j
      simp [addressMeet]
    · rw [← pair_meet_address]
      exact (hm i j hi).1

private theorem taylorProtectedRate_nonneg_here (D : Trial) (tag : MarkedTest) :
    0 ≤ taylorProtectedRate D tag := by
  cases tag
  · exact zero_le_one
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem mixed_kernel_representation {D : Trial}
    (prescribed : PrescribedHistoryExistenceStatement) (A : SourceChoices D)
    (tag : MarkedTest) (p q : Level) (hpq : activeOriginalDomain D tag p q) :
    ∃ fs gs : List (DecoratedTest D),
      (∀ X ∈ fs, ChargedHistory D (fourthCharge D p + fourthCharge D q) X.raw.history) ∧
      (∀ X ∈ gs, ChargedHistory D (fourthCharge D p + fourthCharge D q) X.raw.history) ∧
      totalLabels fs ≤ 8 ∧ totalLabels gs ≤ 8 ∧ totalPairs fs = 0 ∧ totalPairs gs = 0 ∧
      totalCoefficient fs ≤ 2 * taylorProtectedRate D tag ∧
      totalCoefficient gs ≤ 2 * taylorProtectedRate D tag ∧
      ∀ a b, activeRowValue D tag p q a b =
        activeRowRawJet A a b (fs.map DecoratedTest.raw) (gs.map DecoratedTest.raw) [] := by
  let W := fourthCharge D p + fourthCharge D q
  have hp (h : prescribedOriginal D p) : AllowedLevel D W p :=
    ⟨h.2, (fun e => h.1.2.ne (congrArg Subtype.val e)), le_add_of_nonneg_right (fourthCharge_pos D q).le⟩
  have hq (h : prescribedOriginal D q) : AllowedLevel D W q :=
    ⟨h.2, (fun e => h.1.2.ne (congrArg Subtype.val e)), le_add_of_nonneg_left (fourthCharge_pos D p).le⟩
  cases tag with
  | oneOriginal =>
    let G : OriginalTree 2 := ⟨2, singleForkTree, singleForkSchedule p,
      ⟨single_fork_schedule_antitone p, rfl, rfl⟩, singleForkLabels⟩
    obtain ⟨H,hH,_⟩ := prescribed 2 0 G Fin.elim0 (by decide) (fun i => Fin.elim0 i)
    have hcharged : ChargedHistory D W H := by
      apply chargedHistory_original
      · intro n
        rw [hH]
        obtain _ | _ | n := n
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hp hpq))
        · exact Or.inl rfl
      · intro i j hij
        rw [hH]
        fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | exact hpq.1
    let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    let X := baseDecorated ⟨2,H,P⟩ (by change 0 < 2; decide) 1 zero_le_one (by
      intro σ
      simp only [P, abs_mul, abs_sourceProbeFeature, one_mul, le_refl])
    let Z := baseDecorated (D := D) ⟨2,H,fun _ => 0⟩ (by change 0 < 2; decide) 0 le_rfl (by simp)
    refine ⟨[X], [Z], ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · intro Y hY
      rcases List.mem_singleton.mp hY with rfl
      exact hcharged
    · intro Y hY
      rcases List.mem_singleton.mp hY with rfl
      exact hcharged
    · change 2 ≤ 8; decide
    · change 2 ≤ 8; decide
    · change (1 : ℝ) * 1 ≤ 2 * 1
      norm_num
    · change (0 : ℝ) * 1 ≤ 2 * 1
      norm_num
    · intro a b
      have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
          singleForkSchedule p := by
        funext j
        obtain rfl | rfl | j := j <;> rfl
      change activeRowValue D .oneOriginal p q a b =
        sourceJet A (sourceFace a b) [] [⟨2,H,P⟩] -
          sourceJet A (sourceFace a b) [] [⟨2,H,fun _ => 0⟩]
      simp only [activeRowValue, probeTest, hs, sourceJet, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, RawTreeTest.value, hH]
      simp only [originalTestValue, integral_zero, sub_zero]
      rfl
  | protectedPair =>
    let G : OriginalTree 4 := ⟨3, protectedTree, protectedSchedule p q,
      ⟨(Marked.protectedSchedule_antitone_iff _ _).2 hpq.2.2,rfl,rfl⟩, protectedLabels⟩
    obtain ⟨H,hH,_⟩ := prescribed 4 0 G Fin.elim0 (by decide) (fun i => Fin.elim0 i)
    have hcharged : ChargedHistory D W H := by
      apply chargedHistory_original
      · intro n
        rw [hH]
        obtain _ | _ | _ | n := n
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hp hpq.1))
        · exact Or.inr (Or.inr (hq hpq.2.1))
        · exact Or.inl rfl
      · intro i j hij
        rw [hH]
        fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | exact hpq.1.1 | exact hpq.2.1.1
    let P : SourceTest D 4 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
    let Q : SourceTest D 4 := fun σ => rawProtectedTest D q false (σ 2) (σ 3)
    have hP (σ) : |P σ| = 1 := by simp only [P, abs_mul, abs_sourceProbeFeature, mul_one]
    have hQ (σ) : |Q σ| ≤ 2 * endpointWidth D.N := rawProtectedTest_abs_le D q false _ _
    have he : 0 ≤ 2 * endpointWidth D.N := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let X := baseDecorated ⟨4,H,fun σ => P σ * Q σ⟩ (by change 0 < 4; decide) _ he (by
      intro σ
      simpa only [abs_mul, hP, one_mul] using hQ σ)
    let Y := baseDecorated ⟨4,H,P⟩ (by change 0 < 4; decide) 1 zero_le_one (fun σ => (hP σ).le)
    let Z := baseDecorated ⟨4,H,Q⟩ (by change 0 < 4; decide) _ he hQ
    refine ⟨[X], [Y,Z], ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · intro U hU
      rcases List.mem_singleton.mp hU with rfl
      exact hcharged
    · intro U hU
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl <;> exact hcharged
    · change 4 ≤ 8; decide
    · change 8 ≤ 8; decide
    · change (2 * endpointWidth D.N) * 1 ≤ 2 * endpointWidth D.N
      simp
    · change 1 * ((2 * endpointWidth D.N) * 1) ≤ 2 * endpointWidth D.N
      simp
    · intro a b
      change activeRowValue D .protectedPair p q a b =
        sourceJet A (sourceFace a b) [] [⟨4,H,fun σ => P σ * Q σ⟩] -
          sourceJet A (sourceFace a b) [] [⟨4,H,P⟩,⟨4,H,Q⟩]
      simp only [activeRowValue, sourceJet, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, RawTreeTest.value, hH]
      rfl

private theorem mixed_kernel_sourceJet (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (tag : MarkedTest) (p q : Level)
    (fs gs : List (RawTreeTest D)) (hf : ∀ X ∈ fs, 0 < X.arity) (hg : ∀ X ∈ gs, 0 < X.arity)
    (hrow : ∀ a b, activeRowValue D tag p q a b = activeRowRawJet A a b fs gs [])
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    taylorFourthKernelV2 D tag p q t 1 =
      activeRowRawJet A 0 t fs gs [0,1,1,1] := by
  let R (moves : List (Fin 2)) (a b : ℝ) := activeRowRawJet A a b fs gs moves
  have hd (moves : List (Fin 2)) (hc : moves.length < 4) (b : ℝ) (c : Fin 2) {u : ℝ}
      (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt
        (fun x => sourceJet A (sourceAxis (sourceFace b b) c x) moves fs -
          sourceJet A (sourceAxis (sourceFace b b) c x) moves gs)
        (sourceJet A (sourceAxis (sourceFace b b) c u) (moves ++ [c]) fs -
          sourceJet A (sourceAxis (sourceFace b b) c u) (moves ++ [c]) gs) (Icc 0 1) u :=
    (source_axis_jet_derivative jets dom hA fs hf moves hc (sourceFace b b) c hu).sub
      (source_axis_jet_derivative jets dom hA gs hg moves hc (sourceFace b b) c hu)
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmixed (b : ℝ) : activeMixedRow D tag p q b = R [0] 0 b := by
    have hd0 : HasDerivWithinAt (fun x => R [] x b) (R [0] 0 b) (Icc 0 1) 0 := by
      simpa only [R, activeRowRawJet, source_face_left, List.nil_append] using hd [] (by decide) b 0 hzero
    unfold activeMixedRow
    rw [show (fun x => activeRowValue D tag p q x b) = (fun x => R [] x b) from funext (fun x => hrow x b)]
    exact hd0.derivWithin (uniqueDiffOn_Icc_zero_one _ hzero)
  change iteratedDerivWithin 3 (activeMixedRow D tag p q) (Icc 0 1) t = R [0,1,1,1] 0 t
  apply eqOn_iteratedDerivWithin_of_derivatives
    (fun n b => R (0 :: List.replicate n 1) 0 b) 3 (fun b _ => hmixed b) _ ht
  intro n hn b hb
  rw [List.replicate_succ']
  simpa only [R, activeRowRawJet, source_face_right, List.cons_append] using
    hd (0 :: List.replicate n 1) (by simp only [List.length_cons, List.length_replicate]; omega) 0 1 hb

private theorem integrated_rankCharge (D : Trial) (hρ : 0 < D.ρ) :
    (∫ w, rankCharge D w ∂freeRanks D.s) = ∫ z, fourthCharge D z ∂freeMeasure D := by
  rw [show (∫ w, rankCharge D w ∂freeRanks D.s) =
      ∫ q, fourthCharge D q ∂(freeRanks D.s).map (freeQuantile D) from
    (integral_map (parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable
      (fourthCharge_continuous D hρ).measurable.aestronglyMeasurable).symm,
    show (freeRanks D.s).map (freeQuantile D) = _ from
      parisiFreeQuantile_printed_open_map D.profile.val D.s]
  rfl

private theorem mixed_cells (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (raw : RawPositiveComparisonV2Statement) (normal : RawNormalizationStatement) :
    TaylorFourthMixedNativeCellsV2Statement := by
  intro β hβ
  choose c hc transport using fun i : Fin 16 =>
    sourcePositive_restMoment 4 (by decide) raw β hβ (i.val + 1) (Nat.succ_pos _)
  let C := ∑ i, c i
  have hC : 0 < C := Finset.sum_pos (fun i _ => hc i) (Finset.univ_nonempty (α := Fin 16))
  let G := jetConstant β ^ 4 * C
  have hG : 0 < G := mul_pos (pow_pos (jetConstant_pos β) _) hC
  refine ⟨2 * (4 * G), by positivity, 1, ?_⟩
  intro D K trial hD dom tag p q hpq t ht
  let R := taylorProtectedRate D tag
  have hR : 0 ≤ R := taylorProtectedRate_nonneg_here D tag
  have hρ := sourceTestDomain_time_pos dom
  obtain ⟨A, hA⟩ := appends.2 D K trial dom
  obtain ⟨fs,gs,hf,hg,hsizef,hsizeg,hcountf,hcountg,hcf,hcg,hrow⟩ :=
    mixed_kernel_representation appends.1 A tag p q hpq
  let ζ := sourceFace 0 t
  let W := fourthCharge D p + fourthCharge D q
  have hW : 0 ≤ W := add_nonneg (fourthCharge_pos D p).le (fourthCharge_pos D q).le
  let B := W + ∫ z, fourthCharge D z ∂freeMeasure D
  have hB : 0 ≤ B := add_nonneg hW (integral_nonneg fun z => (fourthCharge_pos D z).le)
  have hm (l : ℕ) (hl : 0 < l) (hls : l ≤ 16) (H : HistoryTree l) (a b : Fin l) (hne : a ≠ b)
      (hp : (pairMeet H.original (a,b)) ∈ freeSupport D) (htop : pairMeet H.original (a,b) ≠ 1) :
      originalTestValue D ζ H.original
        (fun σ => |sourceDefect D (pairMeet H.original (a,b)) (σ a) (σ b)| ^ 4) ≤
      C * fourthCharge D (pairMeet H.original (a,b)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    let i : Fin 16 := ⟨m, by omega⟩
    refine (transport i D K trial hD dom H ζ 0 a b hne hp htop).trans ?_
    apply mul_le_mul_of_nonneg_right _ (fourthCharge_pos D _).le
    exact Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
  have hEstimate (xs : List (DecoratedTest D)) (hs : totalLabels xs ≤ 8)
      (hn : totalPairs xs = 0) (hcoef : totalCoefficient xs ≤ 2 * R)
      (hxs : ∀ X ∈ xs, ChargedHistory D W X.raw.history) :
      |sourceJet A ζ [0,1,1,1] (xs.map DecoratedTest.raw)| ≤ G * (2 * R) * B := by
    have he := sourceJet_fourth_bound normal dom A hA β hD ζ hC.le (by
      intro X hX ab hab ha
      exact hm _ X.arity_pos hX X.raw.history ab.1 ab.2 (X.distinct ab hab) ha.1 ha.2.1)
      [0,1,1,1] xs W hW hxs (by simpa using hs) (by simp [hn])
    rw [integrated_rankCharge D hρ] at he
    change _ ≤ G * totalCoefficient xs * B at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hG.le) hB)
  have hz (xs : List (DecoratedTest D)) (X : RawTreeTest D) (hX : X ∈ xs.map DecoratedTest.raw) :
      0 < X.arity := by
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hX
    exact Y.arity_pos
  let v := taylorFourthKernelV2 D tag p q t 1
  have hv : |v| ≤ (4 * G * R) * B := by
    dsimp only [v]
    rw [mixed_kernel_sourceJet jets dom hA tag p q _ _ (hz fs) (hz gs) hrow ht]
    change |sourceJet A ζ [0,1,1,1] (fs.map DecoratedTest.raw) -
      sourceJet A ζ [0,1,1,1] (gs.map DecoratedTest.raw)| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (hEstimate fs hsizef hcountf hcf hf)
      (hEstimate gs hsizeg hcountg hcg hg)).trans_eq (by ring))
  obtain ⟨cell, he⟩ := fourthCharge_cell hρ (by positivity : 0 ≤ 4 * G * R) hv
  let out : TaylorFourthNativeCellV2 D p q (2 * (4 * G) * R) := {
    rankCount := cell.rankCount
    occurrence := cell.occurrence
    meet := cell.meet
    provenance := cell.provenance
    payoff := cell.payoff
    measurablePayoff := cell.measurablePayoff
    fixedHistoryBound := by simpa only [mul_assoc] using cell.fixedHistoryBound }
  refine ⟨fun _ => out, ?_⟩
  rw [Fin.sum_univ_one]
  exact he

end SKUpper

public theorem SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.main :
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement →
    SKUpper.CompensatedSourceRepeatedSourceJetStatement →
    SKUpper.RawPositiveComparisonV2Statement →
    SKUpper.RawNormalizationStatement →
    SKUpper.TaylorFourthMixedNativeCellsV2Statement :=
  SKUpper.mixed_cells
