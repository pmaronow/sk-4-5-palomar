module
public import SKUpper.MarkedAdapters.IncidentDirectionalJetsAtV5
public import SKUpper.MarkedAdapters.IncidentRootRankChargeV4
public import SKUpper.MarkedAdapters.IncidentRootDiagonalV4
public import SKUpper.MarkedAdapters.IncidentSelectedEdgeSumV4
public import SKUpper.MarkedAdapters.IncidentSiteAverageV5
public import SKUpper.MarkedAdapters.IncidentRawRecordTransferV4
import all SKUpper.MarkedAdapters.IncidentRootAtomV4
import all SKUpper.MarkedAdapters.IncidentRootRankChargeV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private integral_level_split_zero integrable_rootFutureSquare from SKUpper.MarkedAdapters.IncidentRootAtomV4
open private integrate_rank_pullback from SKUpper.MarkedAdapters.IncidentRootRankChargeV4
open private integral_stdGaussian_couplings incident_pair_average from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

private abbrev Sites (D : Trial) := (D.N - 1) + 2
private abbrev Disorder (D : Trial) := EuclideanSpace ℝ (Edge (Sites D))

private theorem rootCharge (D : Trial) (R : CascadeRow (Sites D))
    (hR : AdmissibleRow R) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    (g : Couplings (Sites D)) (F : SourceSpin D → ℝ) (hF : ∀ σ, ‖F σ‖ ≤ 1) :
    (cdf D 0 - D.s) * (sourceConditionalMean R g 0 0 F)^2 +
      (∫ r in Ioi (0 : Level), sourceFutureSquare R g 0 r 0 F ∂freeMeasure D) =
    ∫ r, sourceFutureSquare R g 0 r 0 F ∂freeMeasure D := by
  let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let H := fun r : Level => sourceFutureSquare R g 0 r 0 F
  have hint : Integrable H (freeMeasure D) := integrable_rootFutureSquare R hR (freeMeasure D) g F hF
  have hm := QuantitativeFollowup.parisiFreeMeasure_real_cdf R.μ R.s 0
    ⟨hR.1.1.le,hR.1.2.le⟩ hR.2.1 (left_mem_Icc.mpr zero_le_one)
  have hset : {q : Level | (q : ℝ) ≤ 0} = {0} := by
    ext q
    exact ⟨fun h => Subtype.ext (le_antisymm h q.property.1),
      fun h => le_of_eq (congrArg Subtype.val (mem_singleton_iff.mp h))⟩
  rw [hset, hμ, hs] at hm
  have h := integral_level_split_zero (freeMeasure D) H hint
  rw [show (freeMeasure D).real {0} = cdf D 0 - D.s from hm,
    show H 0 = (sourceConditionalMean R g 0 0 F)^2 from sourceFutureSquare_root_selfV4 R g 0 F] at h
  exact h.symm

private theorem physicalRootDiagonal (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) (i : Fin (D.N-1)) (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let R := incidentOnlyRow D ζ color x
    let S := incidentOnlyRow D ζ color 1
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) x g
    let b := EuclideanSpace.basisFun _ ℝ e
    let F := sourceIncidentFeature D color i
    fderiv ℝ (fderiv ℝ (rootWeight S)) z b b = rootWeight R g *
      (D.s * (incidentVariance D / (D.N-1 : ℕ)) *
        (1 - ∫ r, sourceFutureSquare R (WithLp.ofLp g) 0 r 0 F ∂freeMeasure D)) := by
  intro R S e z b F
  let U := fun x : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => rowPotential S (WithLp.ofLp x) 0 0
  let V := fun x => D.s * U x
  let c := Real.sqrt (S.bondVar e)
  let m := sourceConditionalMean R (WithLp.ofLp g) 0 0 F
  have hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag domain ζ color x
  have hS : AdmissibleRow S := PartialVarianceDirection.incident.admissible D K tag domain ζ color 1
  obtain ⟨_,_,hU⟩ := rowPotential_disorderJetsV4 S (fun j => (hS.2.2.2 j).2.1)
  have hV : ContDiff ℝ 2 V := contDiff_const.mul (hU 0 0).1
  have hW : rootWeight S = fun x => Real.exp (V x) := rfl
  have dV : fderiv ℝ V = D.s • fderiv ℝ U := fderiv_const_smul_field D.s
  have ddV : fderiv ℝ (fderiv ℝ V) = D.s • fderiv ℝ (fderiv ℝ U) := by
    rw [dV]
    exact fderiv_const_smul_field (f := fderiv ℝ U) D.s
  have hWeight : Real.exp (V z) = rootWeight R g := by
    have h := (incidentSelected_record_and_weight_eqV4 D ζ color hx g
      (fun _ => 0) FiniteTerminalGenealogy.leaf 0).1
    exact h
  obtain ⟨hfirst,hsecond⟩ := selectedPotential_basisJetsAtV5 D K tag domain ζ color x hx i g 0 0
  change fderiv ℝ U z b = c*m at hfirst
  change fderiv ℝ (fderiv ℝ U) z b b = c^2 * (1-cdf D 0*m^2-
    ∫ r in Ioi (0:Level), sourceFutureSquare R (WithLp.ofLp g) 0 r 0 F ∂freeMeasure D) at hsecond
  have hVar : c^2 = incidentVariance D / (D.N-1 : ℕ) := by
    change Real.sqrt (S.bondVar e)^2 = _
    rw [Real.sq_sqrt (hS.2.2.1 e)]
    exact incidentSelected_fullVarianceV4 D ζ color i
  have hCharge := rootCharge D R hR rfl rfl (WithLp.ofLp g) F (norm_incidentFeatureV4 D color i)
  change (cdf D 0 - D.s) * m^2 + _ = ∫ r, sourceFutureSquare R (WithLp.ofLp g) 0 r 0 F ∂freeMeasure D at hCharge
  change exponentialDensityHessian (rootWeight S) z b b = _
  rw [hW,exponentialDensityHessian_exp_potential _ hV]
  unfold exponentialDensityHessian
  rw [ddV,dV]
  change Real.exp (V z) * (D.s * fderiv ℝ (fderiv ℝ U) z b b +
    (D.s * fderiv ℝ U z b) * (D.s * fderiv ℝ U z b)) = _
  rw [hWeight,hfirst,hsecond,← hVar,← hCharge]
  ring

private theorem rootFutureSquare_rankIntegral (D : Trial) (R : CascadeRow (Sites D))
    (hR : AdmissibleRow R) (F : SourceSpin D → ℝ) (hF : ∀ σ, ‖F σ‖ ≤ 1) :
    (∫ g, (∫ r, sourceFutureSquare R g 0 r 0 F ∂freeMeasure D) ∂rowRoot R) =
      ∫ w, rowTestValue D R (independentPairTreeV4 (freeQuantile D w))
        (fun σ => F (σ 0) * F (σ 1)) ∂freeRanks D.s := by
  let m := (D.N-1)+2
  let Q : Level × Couplings m → ℝ := fun z => sourceFutureSquare R z.2 0 z.1 0 F
  let V := fun r : Level => rowTestValue D R (independentPairTreeV4 r) (fun σ => F (σ 0) * F (σ 1))
  let : IsProbabilityMeasure (rowRoot R) := rowRoot_probability R (rootTilt m R hR)
  let : IsFiniteMeasure (freeRanks D.s) := freeRanks_finite D
  have hmQ : Measurable Q := measurable_rootFutureSquareV4 (m := m) R hR 0 F
  have hb (z : Level × Couplings m) : ‖Q z‖ ≤ 1 := by
    simpa only [mul_one] using norm_rootFutureSquare_leV4 (m := m) R hR z.2 z.1 0 F 1 zero_le_one hF
  have hV (r : Level) : (∫ g, Q (r,g) ∂rowRoot R) = V r := rootFutureSquare_oldIntegralV4 D R hR r F
  have hquant : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  change (∫ g, ∫ r, Q (r,g) ∂freeMeasure D ∂rowRoot R) = ∫ w, V (freeQuantile D w) ∂freeRanks D.s
  rw [← hMap]
  exact integrate_rank_pullback (Ω := Couplings m) (rowRoot R) (freeRanks D.s) (freeQuantile D) hquant Q hmQ hb V hV

private def pairMoment (D : Trial) (R : CascadeRow (Sites D)) (F : SourceSpin D → ℝ) (r : Level) :=
  rowTestValue D R (independentPairTreeV4 r) (fun σ => F (σ 0) * F (σ 1))

private theorem pairMoment_measurable (D : Trial) (R : CascadeRow (Sites D))
    (hR : AdmissibleRow R) (F : SourceSpin D → ℝ) : Measurable (pairMoment D R F) := by
  have e (r : Level) : (∫ g, sourceFutureSquare R g 0 r 0 F ∂rowRoot R) = pairMoment D R F r :=
    rootFutureSquare_oldIntegralV4 D R hR r F
  let : IsProbabilityMeasure (rowRoot R) := rowRoot_probability R (rootTilt _ R hR)
  rw [← funext e]
  exact (measurable_rootFutureSquareV4 R hR 0 F).stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 160000 in
private theorem pairMoment_bound (D : Trial) (R : CascadeRow (Sites D)) (hR : AdmissibleRow R)
    (F : SourceSpin D → ℝ) (hF : ∀ σ, ‖F σ‖ ≤ 1) (r : Level) : ‖pairMoment D R F r‖ ≤ 1 := by
  let : IsProbabilityMeasure (rowRoot R) := rowRoot_probability R (rootTilt _ R hR)
  let f (g : Couplings (Sites D)) := sourceFutureSquare R g 0 r 0 F
  have he : (∫ g, f g ∂rowRoot R) = pairMoment D R F r := rootFutureSquare_oldIntegralV4 D R hR r F
  have hb (g : Couplings (Sites D)) : ‖f g‖ ≤ 1 :=
    (norm_rootFutureSquare_leV4 R hR g r 0 F 1 zero_le_one hF).trans_eq (one_mul 1)
  calc
    ‖pairMoment D R F r‖ = ‖∫ g, f g ∂rowRoot R‖ := congrArg norm he.symm
    _ ≤ (1 : ℝ) * (rowRoot R).real univ :=
      norm_integral_le_of_norm_le_const (μ := rowRoot R) (f := f) (.of_forall hb)
    _ = 1 := by rw [probReal_univ, mul_one]

set_option maxHeartbeats 400000 in
private theorem physicalRootHeatBySite (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    let S := incidentOnlyRow D ζ color 1
    let R := incidentOnlyRow D ζ color x
    gaussianHeatTrace (incidentMask D color) (rootWeight S) x =
      (1/2 : ℝ) * (rootNormalizer R * ((incidentVariance D / (D.N-1 : ℕ)) *
        ∑ i : Fin (D.N-1), D.s * (1 - ∫ w, pairMoment D R (sourceIncidentFeature D color i)
          (freeQuantile D w) ∂freeRanks D.s))) := by
  intro S R
  let hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag domain ζ color x
  let : IsProbabilityMeasure (rowRoot R) := rowRoot_probability R (rootTilt _ R hR)
  let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let F := sourceIncidentFeature D color
  let Q := fun (i : Fin (D.N-1)) (g : Couplings (Sites D)) =>
    ∫ r, sourceFutureSquare R g 0 r 0 (F i) ∂freeMeasure D
  have hQ (i : Fin (D.N-1)) : Measurable (Q i) :=
    ((measurable_rootFutureSquareV4 R hR 0 (F i)).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hI (i : Fin (D.N-1)) : Integrable (Q i) (rowRoot R) := by
    have hi : Integrable (fun z : Couplings (Sites D) × Level => sourceFutureSquare R z.1 0 z.2 0 (F i))
        ((rowRoot R).prod (freeMeasure D)) :=
      Integrable.of_bound ((measurable_rootFutureSquareV4 R hR 0 (F i)).comp measurable_swap).aestronglyMeasurable
        1 (.of_forall fun z => by simpa only [mul_one] using
          norm_rootFutureSquare_leV4 R hR z.1 z.2 0 (F i) 1 zero_le_one (norm_incidentFeatureV4 D color i))
    exact hi.integral_prod_left
  let J := fun g => ∑ i : Fin (D.N-1), D.s * (1-Q i g)
  have hmJ : Measurable J := Finset.measurable_sum _ fun i _ => (measurable_const.sub (hQ i)).const_mul D.s
  let c := incidentVariance D / (D.N-1 : ℕ)
  let U := fun g : Couplings (Sites D) => R.s * rowPotential R g 0 0
  have hmU : Measurable U :=
    ((Marked.measurable_rowPotential R (fun j => (hR.2.2.2 j).2.1.measurable)).comp
      (f := fun g : Couplings (Sites D) => (g, (0 : Level), (0 : Fin (Sites D) → ℝ)))
      (measurable_id.prodMk measurable_const)).const_mul _
  have hnorm : (∫ g : Disorder D, rootWeight R g * J (WithLp.ofLp g) ∂stdGaussian _) =
      rootNormalizer R * ∫ g, J g ∂rowRoot R := by
    let W (v : Couplings (Sites D)) := Real.exp (U v) * J v
    have hmW : Measurable W := hmU.exp.mul hmJ
    calc
      _ = ∫ g, W g ∂couplingLaw _ := integral_stdGaussian_couplings W hmW.stronglyMeasurable
      _ = _ := by
        change _ = rootNormalizer R * ∫ g, J g ∂(couplingLaw _).tilted U
        rw [integral_tilted]
        simp only [smul_eq_mul, div_mul_eq_mul_div]
        change _ = rootNormalizer R * ∫ g, W g / rootNormalizer R ∂couplingLaw _
        rw [integral_div, mul_div_cancel₀ _ (rootNormalizer_pos R (rootTilt _ R hR)).ne']
  have htrace (g : Disorder D) :
      (∑ e, if incidentMask D color e then
        fderiv ℝ (fderiv ℝ (rootWeight S)) (gaussianSelectedScale (incidentMask D color) x g)
          (EuclideanSpace.basisFun _ ℝ e) (EuclideanSpace.basisFun _ ℝ e) else 0) =
        c * (rootWeight R g * J (WithLp.ofLp g)) := by
    rw [incidentSelected_sum_eqV4]
    change _ = c * (rootWeight R g * ∑ i : Fin (D.N-1), D.s * (1 - Q i (WithLp.ofLp g)))
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := physicalRootDiagonal D K tag domain ζ color hx i g
    dsimp only at h
    rw [h]
    change rootWeight R g * (D.s * c * (1 - Q i (WithLp.ofLp g))) = _
    ring
  have hJ : (∫ g, J g ∂rowRoot R) =
      ∑ i : Fin (D.N-1), D.s * (1 - ∫ w, pairMoment D R (F i) (freeQuantile D w) ∂freeRanks D.s) := by
    have hQi (i : Fin (D.N-1)) : Integrable (fun g : Couplings (Sites D) => D.s * (1 - Q i g)) (rowRoot R) :=
      ((integrable_const (1 : ℝ)).sub (hI i)).const_mul _
    calc
      _ = ∑ i : Fin (D.N-1), ∫ g, D.s * (1 - Q i g) ∂rowRoot R :=
        integral_finsetSum _ (fun i _ => hQi i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul, integral_sub (f := fun _ : Couplings (Sites D) => (1 : ℝ))
          (g := Q i) (integrable_const _) (hI i), integral_const, probReal_univ, one_smul]
        exact congrArg (fun a : ℝ => D.s * (1-a))
          (rootFutureSquare_rankIntegral D R hR (F i) (norm_incidentFeatureV4 D color i))
  unfold gaussianHeatTrace
  simp_rw [htrace]
  rw [integral_const_mul, hnorm, hJ]
  ring

theorem physicalIncidentRootTrace (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    let R := incidentOnlyRow D ζ color x
    let S := incidentOnlyRow D ζ color 1
    gaussianHeatTrace (incidentMask D color) (rootWeight S) x =
      rootNormalizer R * (incidentVariance D / 2 * (D.s *
        (1 - ∫ w, rowTestValue D R (independentPairTreeV4 (freeQuantile D w))
          (fun σ => sourcePairTest D color (fun _ => sourceRestOverlap D)
            (freeQuantile D w) (σ 0) (σ 1)) ∂freeRanks D.s))) := by
  intro R S
  let n := D.N - 1
  let T := fun (i : Fin n) r => pairMoment D R (sourceIncidentFeature D color i) r
  let B := fun r => rowTestValue D R (independentPairTreeV4 r)
    (fun σ => sourcePairTest D color (fun _ => sourceRestOverlap D) r (σ 0) (σ 1))
  have hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag dom ζ color x
  let : IsFiniteMeasure (freeRanks D.s) := freeRanks_finite D
  have hn : (n : ℝ) ≠ 0 := by
    have := dom.2.1
    exact_mod_cast (show n ≠ 0 by dsimp [n]; omega)
  have hTi (i : Fin n) : Integrable (fun w => T i (freeQuantile D w)) (freeRanks D.s) :=
    Integrable.of_bound ((pairMoment_measurable D R hR _).comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)).aestronglyMeasurable
      1 (.of_forall fun w => pairMoment_bound D R hR _ (norm_incidentFeatureV4 D color i) _)
  have hB (r : Level) : B r = (∑ i : Fin n, T i r) / n := by
    change rowTestValue D R (independentPairTreeV4 r)
        (fun σ => sourcePairTest D color (fun _ => sourceRestOverlap D) r (σ 0) (σ 1)) = _
    simp_rw [incident_pair_average]
    exact rowTestValue_siteAverageV5 D R hR (independentPairTreeV4 r)
      (fun i σ => sourceIncidentFeature D color i (σ 0) * sourceIncidentFeature D color i (σ 1))
  have hRank : (∑ i : Fin n, ∫ w, T i (freeQuantile D w) ∂freeRanks D.s) =
      (n : ℝ) * ∫ w, B (freeQuantile D w) ∂freeRanks D.s := by
    simp_rw [hB]
    rw [integral_div, integral_finsetSum _ (fun i _ => hTi i), mul_div_cancel₀ _ hn]
  have h := physicalRootHeatBySite D K tag dom ζ color hx
  change _ = (1/2 : ℝ) * (rootNormalizer R * ((incidentVariance D / (n : ℝ)) *
    ∑ i : Fin n, D.s * (1 - ∫ w, T i (freeQuantile D w) ∂freeRanks D.s))) at h
  rw [h, ← Finset.mul_sum, Finset.sum_sub_distrib, hRank]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change (1/2 : ℝ) * (rootNormalizer R * (incidentVariance D / (n:ℝ) *
    (D.s * ((n:ℝ) - (n:ℝ) * ∫ w, B (freeQuantile D w) ∂freeRanks D.s)))) = _
  field_simp [hn]
  ring

end SKUpper.Marked.IncidentSpatial
