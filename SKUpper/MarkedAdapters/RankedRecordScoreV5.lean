module
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.IncidentSpatial
open private ranked_curvature_split from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

def rankedRecordSlotsV5 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (f : Fin k → ℝ)
    (M : TreeAddress v → ℝ) (J : TreeAddress v → Level → ℝ) : RankedSourceTests v k where
  oldPair i j := f i * f j
  oldFresh i b := f i * M (choiceAddress D T b)
  separate b c := M (choiceAddress D T b) * M (choiceAddress D T c)
  same b := M (choiceAddress D T b)^2
  branch b w := J (choiceAddress D T b) (freeQuantile D w)
  independent _ := 0

theorem rankedRecord_curvatureV5 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (hk : 0 < k)
    (f : Fin k → ℝ) (hf : ∀ l, f l^2 = 1) (M : TreeAddress v → ℝ)
    (J : TreeAddress v → Level → ℝ) (hm : Measurable M) (hM : ∀ a, ‖M a‖ ≤ 1)
    (hj : Measurable (Function.uncurry J)) (hJ : ∀ a r, a.2 < r → ‖J a r‖ ≤ 1) :
    let ν := addressMeasure D T
    ((∑ l, f l) - ∫ a, M a ∂ν)^2 -
        (∫ a, 1-cdf D a.2*(M a)^2 - ∫ r in Ioi a.2, J a r ∂freeMeasure D ∂ν) =
      D.s + rankedSourceEvaluation D T (rankedRecordSlotsV5 D T f M J) := by
  intro ν
  let A := choiceAddress D T
  let ω := addressRankMeasure D T
  let μ := freeMeasure D
  let τ := freeRanks D.s
  let Q := freeQuantile D
  let C := fun a : TreeAddress v => cdf D a.2*(M a)^2
  let B := fun a : TreeAddress v => ∫ r in Ioi a.2, J a r ∂μ
  let masked := fun z : TreeAddress v × Level => if z.1.2 < z.2 then J z.1 z.2 else 0
  have hA : Measurable A := measurable_choiceAddress D T
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  let : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let : IsFiniteMeasure μ := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let : IsFiniteMeasure τ := freeRanks_finite D
  have hC : Measurable C := (((Paper.parisiCDF_monotone D.profile.val).measurable.comp
      (measurable_subtype_coe.comp measurable_snd)).mul (hm.pow_const 2))
  have hmask : Measurable masked := Measurable.ite (measurableSet_lt measurable_fst.snd measurable_snd) hj measurable_const
  have hmass (a : TreeAddress v) : B a = ∫ r, masked (a,r) ∂μ := by
    change (∫ r in Ioi a.2, J a r ∂μ) = _
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  have hB : Measurable B := by
    simp_rw [show B = fun a => ∫ r, masked (a,r) ∂μ from funext hmass]
    exact (hmask.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have addrInt (F : TreeAddress v → ℝ) (hF : Measurable F) :
      (∫ a, F a ∂ν) = ∫ b, F (A b) ∂ω := by
    rw [show ν = ω.map A from (addressRankMeasure_map D T).symm]
    exact integral_map hA.aemeasurable hF.aestronglyMeasurable
  have hc (b) : ‖C (A b)‖ ≤ 1 := by
    have hu : 0 ≤ cdf D (A b).2 := Paper.parisiCDF_nonneg _ _
    have hle : cdf D (A b).2 ≤ 1 := Paper.parisiCDF_le_one _ _
    rw [show C (A b) = _ from rfl,norm_mul,Real.norm_eq_abs,abs_of_nonneg hu,norm_pow]
    exact (mul_le_mul hle (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2) (by positivity) zero_le_one).trans_eq (by norm_num)
  have hb (a : TreeAddress v) : ‖B a‖ ≤ μ.real univ := by
    rw [hmass]
    apply (norm_integral_le_of_norm_le_const (C := (1 : ℝ)) ?_).trans_eq (one_mul _)
    exact .of_forall fun r => by
      by_cases hr : a.2 < r
      · simpa only [masked,ite_eq_left hr] using hJ a r hr
      · simp [masked,hr]
  have hci : Integrable (fun b => C (A b)) ω := Integrable.of_bound
    (hC.comp hA).aestronglyMeasurable 1 (.of_forall hc)
  have hbi : Integrable (fun b => B (A b)) ω := Integrable.of_bound
    (hB.comp hA).aestronglyMeasurable _ (.of_forall fun b => hb (A b))
  have hBq (a : TreeAddress v) : B a = ∫ w in {w | a.2 < Q w}, J a (Q w) ∂τ := by
    have hma : Measurable (fun r => masked (a,r)) := hmask.comp (measurable_const.prodMk measurable_id)
    rw [hmass,show μ = τ.map Q from (QuantitativeFollowup.parisiFreeQuantile_printed_open_map _ _).symm,
      integral_map hQ.aemeasurable hma.aestronglyMeasurable,
      ← integral_indicator (measurableSet_lt measurable_const hQ)]
    rfl
  have hs := ranked_curvature_split D T hk f hf (fun b => M (A b)) (fun b => C (A b)) (fun b => B (A b)) hci hbi
  rw [addrInt M hm,addrInt (fun a => 1-C a-B a) ((measurable_const.sub hC).sub hB)]
  rw [hs]
  change _ = D.s + ((∑ i, ∑ j, if i=j then 0 else f i*f j) -
    2*(∑ i, ∫ b, f i*M (A b) ∂ω) + (∫ a, ∫ b, M (A a)*M (A b) ∂ω ∂ω) +
    (∫ b, C (A b) ∂ω) + (∫ b, ∫ w in {w | (A b).2 < Q w}, J (A b) (Q w) ∂τ ∂ω) +
    D.s*(∫ _ : ℝ, (0:ℝ) ∂τ))
  simp_rw [← hBq,integral_const_mul]
  rw [integral_mul_const,← Finset.sum_mul,integral_zero,mul_zero,add_zero]
  dsimp only [ω]
  ring

end SKUpper.Marked.IncidentSpatial
