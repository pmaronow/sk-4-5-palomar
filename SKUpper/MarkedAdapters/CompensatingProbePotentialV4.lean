module
public import SKUpper.MarkedAdapters.CompensatingProbeLikelihood
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set QuantitativePaper
open scoped Topology

namespace SKUpper.Marked

attribute [local irreducible] rowPotential gridPotential

open private mean_eq_entrance_of_edge_scores leftMass_eq_cdf_add_open
  integrated_terminal_score tail_integral_with_atom from SKUpper.MarkedAdapters.IncidentShiftAnalysis

private theorem rowFieldPerturbation_zero {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    rowFieldPerturbation x i 0 = x := by
  simp [rowFieldPerturbation]

private theorem rowFieldPerturbation_add {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (u v : ℝ) :
    rowFieldPerturbation (rowFieldPerturbation x i u) i v = rowFieldPerturbation x i (u + v) := by
  funext j
  by_cases hej : j = i
  · subst j
    simp [rowFieldPerturbation, add_assoc]
  · simp [rowFieldPerturbation, hej]

private theorem measurable_probePath_gradient {m : ℕ} (R : CascadeRow m)
    (hc : ∀ j, Monotone (R.clock j)) (g : Couplings m) (a : Level) (x : Fin m → ℝ) (i : Fin m) :
    Measurable (fun v : VectorBrownianSample m × Level => deriv
      (fun t => rowPotential R g v.2 (rowFieldPerturbation (edgeField R a x v.1 v.2) i t)) 0) := by
  have hY : Measurable (fun v : VectorBrownianSample m × Level => edgeField R a x v.1 v.2) :=
    (SKUpper.measurable_edgeField R (fun j => (hc j).measurable)).comp
      (f := fun v : VectorBrownianSample m × Level => (a,x,v.1,v.2))
      (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  exact (measurable_probeField_gradient R hc g i 0).comp (measurable_snd.prodMk hY)

set_option maxHeartbeats 350000 in
private theorem probeField_mean_zero (D : Trial) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ))
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) (i : Fin ((D.N-1)+2)) :
    let R := twoProbeRow D ζ
    HasDerivAt (fun t => rowPotential R g a (rowFieldPerturbation x i t))
      (sourceConditionalMean R g a x (fun σ => Paper.spinSign (σ i))) 0 := by
  intro R
  have hc (j) := (hr.2.2.2 j).2.1
  let U := fun q y t => rowPotential R g q (rowFieldPerturbation y i t)
  let d := fun q y => deriv (U q y) 0
  let f := fun σ : Configuration ((D.N-1)+2) => Paper.spinSign (σ i)
  have hj q y := probeField_line_bounds R hc g q y i 0
  have hd : HasDerivAt (U a x) (d a x) 0 := ((hj a x).1.differentiable (by norm_num) 0).hasDerivAt
  apply hd.congr_deriv
  rcases (show a ≤ 1 from a.property.2).lt_or_eq with ha | ha
  swap
  · subst a
    simpa only [rowFieldPerturbation_zero] using probeField_terminal_mean R g x i 0
  let K := fun b => freshEdge R g a b x
  let z := fun w q => d q (edgeField R a x w q)
  let ν := freeMeasure D
  let p := cdf D a
  have : IsFiniteMeasure ν :=
    inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
  have hp : 0 < p := D.floorRange.1.trans_le
    (parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property a)
  have hz : Measurable (Function.uncurry z) := measurable_probePath_gradient R hc g a x i
  have hb w q : |z w q| ≤ 1 := (hj q (edgeField R a x w q)).2.1
  have hnorm b (hab : a < b) : IsProbabilityMeasure (K b) := edgeProb R hr g a b x hab.le
  have hscore b (hab : a < b) : (∫ w, (p + ν.real (Ioo a b)) * z w b - p*d a x -
      ∫ q in Ioo a b, z w q ∂ν ∂K b) = 0 := by
    have h := probeField_edgeMass_score_zero R hr g a b hab.le x i 0
    rw [rowFieldPerturbation_zero] at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    simp only [probeFieldScore, ite_eq_right hab.ne, edgeField_self]
    change (p + ν.real (Ioo a b)) * z w b - p*d a x - ∫ q in Ioo a b, z w q ∂ν =
      (D.profile.val : Measure Level).real (Iio b) * z w b - p*d a x - ∫ q in Ioo a b, z w q ∂ν
    rw [leftMass_eq_cdf_add_open D hab]
  have hpre b q (haq : a < q) (hqb : q < b) : (∫ w, z w q ∂K b) = ∫ w, z w q ∂K q := by
    let Y := fun w => edgeField R a x w q
    have hY : Measurable Y := (measurable_edgeField_fixed R a q).comp (measurable_const.prodMk measurable_id)
    have hdq : Measurable (d q) := (measurable_probeField_gradient R hc g i 0).comp
      (f := fun y => (q,y)) (measurable_const.prodMk measurable_id)
    calc
      _ = (∫ y, d q y ∂(K b).map Y) := (integral_map_of_stronglyMeasurable hY hdq.stronglyMeasurable).symm
      _ = (∫ y, d q y ∂(K q).map Y) := congrArg (fun μ => ∫ y, d q y ∂μ)
        (nativeEdge_prefix R hr g a q b x haq.le hqb.le)
      _ = _ := integral_map_of_stronglyMeasurable hY hdq.stronglyMeasurable
  have h1 := mean_eq_entrance_of_edge_scores ν a p hp (d a x) K z hz hb hnorm hpre hscore 1 ha
  calc
    d a x = ∫ w, z w 1 ∂K 1 := h1.symm
    _ = ∫ w, sourceConditionalMean R g 1 (edgeField R a x w 1) f ∂K 1 :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => by
        simpa only [rowFieldPerturbation_zero] using probeField_terminal_mean R g (edgeField R a x w 1) i 0)
    _ = _ := (IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R hc g a x f).symm

theorem probeField_mean (D : Trial) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ))
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) (i : Fin ((D.N-1)+2)) (u : ℝ) :
    let R := twoProbeRow D ζ
    HasDerivAt (fun t => rowPotential R g a (rowFieldPerturbation x i t))
      (sourceConditionalMean R g a (rowFieldPerturbation x i u) (fun σ => Paper.spinSign (σ i))) u := by
  intro R
  have h := probeField_mean_zero D ζ hr g a (rowFieldPerturbation x i u) i
  have hs : HasDerivAt (fun t : ℝ => t - u) 1 u := (hasDerivAt_id u).sub_const u
  have he : (0 : ℝ) = (fun t : ℝ => t - u) u := (sub_self u).symm
  have harg (t : ℝ) : u + (t - u) = t := by ring
  simpa only [Function.comp_def, rowFieldPerturbation_add, harg, mul_one] using h.comp_of_eq u hs he

set_option maxHeartbeats 350000 in

theorem probeField_hessian_zero (D : Trial) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ))
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) (i : Fin ((D.N-1)+2)) :
    let R := twoProbeRow D ζ
    let f := fun σ : Configuration ((D.N-1)+2) => Paper.spinSign (σ i)
    HasDerivAt (deriv (fun t => rowPotential R g a (rowFieldPerturbation x i t)))
      (1 - cdf D a * (sourceConditionalMean R g a x f)^2 -
        ∫ r in Ioi a, sourceFutureSquare R g a r x f ∂freeMeasure D) 0 := by
  intro R f
  have hc (j) := (hr.2.2.2 j).2.1
  let U := fun q y t => rowPotential R g q (rowFieldPerturbation y i t)
  let d := fun q y => deriv (U q y) 0
  let M := fun q y => sourceConditionalMean R g q y f
  have hmean (t q y) : deriv (U q y) t = sourceConditionalMean R g q (rowFieldPerturbation y i t) f :=
    (probeField_mean D ζ hr g q y i t).deriv
  have hd (q y) : d q y = M q y := by simpa only [rowFieldPerturbation_zero] using hmean 0 q y
  have hj q y := probeField_line_bounds R hc g q y i 0
  have hlast (y) : deriv (deriv (U 1 y)) 0 = 1 - (d 1 y)^2 := by
    obtain ⟨_, _, hlo, hhi⟩ := hj 1 y
    have htop : Paper.parisiCDF R.μ ((1 : Level) : ℝ) = 1 :=
      Paper.parisiCDF_eq_one_of_one_le R.μ le_rfl
    rw [htop, one_mul] at hlo
    exact le_antisymm hhi hlo
  rcases (show a ≤ 1 from a.property.2).lt_or_eq with ha | ha
  swap
  · subst a
    have htop : cdf D ((1 : Level) : ℝ) = 1 := Paper.parisiCDF_eq_one_of_one_le D.profile.val le_rfl
    have hempty : Ioi (1 : Level) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq => (not_lt_of_ge q.property.2) hq
    simp only [htop, hempty, setIntegral_empty, one_mul, sub_zero]
    exact ((hj 1 x).1.differentiable_deriv_two 0).hasDerivAt.congr_deriv ((hlast x).trans (by rw [hd]))
  let K := fun q => freshEdge R g a q x
  let Y := fun w q => edgeField R a x w q
  let z := fun w q => d q (Y w q)
  let ν := freeMeasure D
  let τ := ν.restrict (Ioo a 1)
  let F := fun q => sourceFutureSquare R g a q x f
  let p := cdf D a
  let l := (D.profile.val : Measure Level).real (Iio 1)
  have : IsProbabilityMeasure (K 1) := edgeProb R hr g a 1 x ha.le
  have : IsFiniteMeasure ν :=
    inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
  have hz : Measurable (Function.uncurry z) := measurable_probePath_gradient R hc g a x i
  have hb (w q) : |z w q| ≤ 1 := (hj q (Y w q)).2.1
  have hm : Measurable (fun v : Level × (Fin ((D.N-1)+2) → ℝ) => d v.1 v.2) :=
    measurable_probeField_gradient R hc g i 0
  have hF q : F q = ∫ w, (z w q)^2 ∂K q := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => congrArg (· ^ 2) (hd q (Y w q)).symm
  have ht q (hq : q ∈ Ioo a 1) : (∫ w, z w q * z w 1 ∂K 1) = F q := by
    have hmeas (r : Level) : Measurable (d r) := hm.comp
      (f := fun y => (r,y)) (measurable_const.prodMk measurable_id)
    have htower := nativeEdge_tower R hr g a q 1 x hq.1.le hq.2.le (d q) (d 1)
      (hmeas q) (hmeas 1) (fun y => (hj q y).2.1) (fun y => (hj 1 y).2.1)
    refine htower.trans ?_
    rw [hF]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    have he : (∫ v, d 1 (edgeField R q (Y w q) v 1) ∂freshEdge R g q 1 (Y w q)) = z w q := by
      simp_rw [hd 1]
      exact (IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R hc g q (Y w q) f).symm.trans
        (hd q (Y w q)).symm
    change d q (Y w q) * (∫ v, d 1 (edgeField R q (Y w q) v 1) ∂freshEdge R g q 1 (Y w q)) = (z w q)^2
    rw [he, sq]
  have hi : IntegrableOn F (Ioo a 1) ν := by
    have hm1 : Measurable (fun w => z w 1) := hz.comp (measurable_id.prodMk measurable_const)
    have hp : Integrable (fun v : VectorBrownianSample ((D.N-1)+2) × Level =>
        z v.1 v.2 * z v.1 1) ((K 1).prod τ) := Integrable.of_bound
      (hz.mul (hm1.comp measurable_fst)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [one_mul] using mul_le_mul (hb v.1 v.2) (hb v.1 1) (abs_nonneg _) zero_le_one)
    apply hp.integral_prod_right.congr
    exact (ae_restrict_mem measurableSet_Ioo).mono ht
  have hfirst : (∫ w, z w 1 ∂K 1) = M a x := by
    change (∫ w, d 1 (Y w 1) ∂K 1) = M a x
    simp_rw [hd 1]
    exact (IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R hc g a x f).symm
  have hscore := probeField_conditionalMean_derivative R hc g a x i 0
  rw [rowFieldPerturbation_zero] at hscore
  rw [show deriv (U a x) = fun t => sourceConditionalMean R g a (rowFieldPerturbation x i t) f from
    funext fun t => hmean t a x]
  apply hscore.congr_deriv
  have hstart (w) : z w a = M a x := (congrArg (d a) (edgeField_self R a x w)).trans (hd a x)
  have hid : (∫ w, probeFieldScore R g a 1 x i 0 w * z w 1 + deriv (deriv (U 1 (Y w 1))) 0 ∂K 1) =
      ∫ w, (l*z w 1 - p*M a x - ∫ q, z w q ∂τ) * z w 1 + (1 - (z w 1)^2) ∂K 1 := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    change probeFieldScore R g a 1 x i 0 w * z w 1 + deriv (deriv (U 1 (Y w 1))) 0 =
      (l*z w 1 - p*M a x - ∫ q, z w q ∂τ) * z w 1 + (1 - (z w 1)^2)
    rw [hlast (Y w 1)]
    simp only [probeFieldScore, ite_eq_right ha.ne]
    change (l*z w 1 - p*z w a - ∫ q, z w q ∂τ) * z w 1 + (1 - (z w 1)^2) = _
    rw [hstart]
  change (∫ w, probeFieldScore R g a 1 x i 0 w * z w 1 + deriv (deriv (U 1 (Y w 1))) 0 ∂K 1) =
    1 - p * (M a x)^2 - ∫ r in Ioi a, F r ∂ν
  rw [hid, integrated_terminal_score (K 1) τ z hz hb l p (M a x), hfirst, ← hF,
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono ht), tail_integral_with_atom D ha F hi]
  dsimp only [l, τ, ν]
  ring

theorem compensatingProbeFeatureHeatV4_of_trialRows (rows : TrialRowsAdmissibleStatement) :
    CompensatingProbeFeatureHeatV3Statement := by
  intro D K tag domain ζ color g a x
  have hr := (rows D K tag domain.2.1 domain.2.2).1 ζ
  exact ⟨probeField_mean_zero D ζ hr g a x (probeSite D color),
    probeField_hessian_zero D ζ hr g a x (probeSite D color)⟩

theorem compensatingProbeFeatureHeatV4 : CompensatingProbeFeatureHeatV3Statement :=
  compensatingProbeFeatureHeatV4_of_trialRows physicalTrialRowsV4

end SKUpper.Marked
