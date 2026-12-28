module
public import UActualPartial
public import SKUpper.Route.Marked.FiniteIncidentNativePrice
import all SKUpper.Route.Marked.IncidentRecordScore
import all SKUpper.MarkedAdapters.FiniteIncidentAtomHeatV5
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import all SKUpper.MarkedAdapters.AddressedRecordBasisJetsV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter FourPapersCommon QuantitativePaper SKUpper
  SKUpper.Marked SKUpper.Marked.IncidentSpatial SKUpper.Marked.FiveScore SKUpper.Route.MarkedHeat
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp
noncomputable section

open private rowEnergy_on_bond_line rowPotential_eq_of_terminalEnergy row_at_entered_parameter
  incident_energy_scale continuationLogDensity incident_axis_admissible measurable_readTreeTest
  from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private bondLineSharpV4 rowEnergy_incident_shift from SKUpper.MarkedAdapters.IncidentShiftAnalysis
open private measurable_rowPotential_apply measurable_sourceAddressField addressMeasure_finite from
  SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
open private along_sub_affine from SKUpper.MarkedAdapters.AddressedRecordBasisJetsV4
open private scalar_incident_curvature from SKUpper.Route.Marked.IncidentRecordScore
open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

private theorem actualFiniteSelectedPotentialJets (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Fin (D.N-1))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) :
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color v) j
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) v g
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let U := fun w : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => rowPotential S (WithLp.ofLp w) a x
    let F := sourceIncidentFeature D color i
    let m := sourceConditionalMean R (WithLp.ofLp g) a x F
    fderiv ℝ U z b = c*m ∧
      fderiv ℝ (fderiv ℝ U) z b b = c^2*(1-cdf (roundedTrialV5 D M j) a*m^2-
        ∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure (roundedTrialV5 D M j)) := by
  intro S R e z b c U F m
  let V := fun u => rowPotential (rowBondPerturbation R e u) (WithLp.ofLp g) a x
  let J := 1-cdf (roundedTrialV5 D M j) a*m^2-∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure (roundedTrialV5 D M j)
  have hR : AdmissibleRow R := admissible_rounded _ (actualPartialRows_admissible .incident D clock ζ color v) M j
  obtain ⟨_,_,hS⟩ := rowPotential_disorderJetsV4 S (fun i => (hR.2.2.2 i).2.1)
  have he : rowBondPerturbation R e 0 = R := by simp [rowBondPerturbation]
  have h₁ := bondShift_meanV4 (roundedTrialV5 D M j) e R hR rfl rfl (WithLp.ofLp g) a x 0
  have h₂ : HasDerivAt (deriv V) J 0 := by
    rcases a.property.2.lt_or_eq with ha | ha
    · have hh := bondShift_hessianV4 (roundedTrialV5 D M j) e R hR rfl rfl (WithLp.ofLp g) a ha x 0
      rw [he] at hh
      exact hh
    · have hea : a = 1 := Subtype.ext ha
      have htop : cdf (roundedTrialV5 D M j) a = 1 := Paper.parisiCDF_eq_one_of_one_le _ (by rw [hea]; exact le_rfl)
      have htop' : Paper.parisiCDF R.μ a = 1 := htop
      have hempty : Ioi a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r h => not_lt_of_ge (hea ▸ r.property.2) h
      obtain ⟨hU',_,lo,hi⟩ := bondLineSharpV4 e R (fun j => (hR.2.2.2 j).2.1) (WithLp.ofLp g) a x 0
      rw [htop',one_mul] at lo
      have hh := (hU'.differentiable_deriv_two 0).hasDerivAt
      rw [le_antisymm hi lo,h₁.deriv,he] at hh
      change HasDerivAt (deriv V) (1-m^2) 0 at hh
      change HasDerivAt (deriv V) (1-cdf (roundedTrialV5 D M j) a*m^2- ∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure (roundedTrialV5 D M j)) 0
      rw [hempty,setIntegral_empty,sub_zero,htop,one_mul]
      exact hh
  rw [he] at h₁
  change HasDerivAt V m 0 at h₁
  change HasDerivAt (deriv V) J 0 at h₂
  have eq : (fun t : ℝ => U (z+t • b)) = fun t => V (c*t) := by
    funext t
    exact congrFun (congrFun (rowPotential_eq_of_terminalEnergy (R := S) (S := rowBondPerturbation R e (c*t)) rfl rfl
      (finiteSelectedEnergyLine D ζ color v hv i M j g t)) a) x
  have along := directionalJets_onLineV4 U (hS a x).1 z b
  dsimp only at along
  rw [eq] at along
  have eq' : deriv (fun t => V (c*t)) = fun t => c*deriv V (c*t) := funext (deriv_comp_mul_left _ _)
  have hh : HasDerivAt (fun t => deriv V (c*t)) (J*c) 0 := by
    have hh₀ : HasDerivAt (deriv V) J (c*0) := by simpa only [mul_zero] using h₂
    have hlin : HasDerivAt (fun t : ℝ => c*t) c 0 := by simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul c
    exact hh₀.comp 0 hlin
  rw [eq'] at along
  obtain ⟨d₁,d₂⟩ := along
  change c*deriv V (c*0) = _ at d₁
  rw [mul_zero,h₁.deriv] at d₁
  exact ⟨d₁.symm,d₂.symm.trans (((hh.const_mul c).deriv).trans (by change c*(J*c)=c^2*J; ring))⟩

private theorem actualFiniteIncidentAddressJets (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Fin (D.N-1))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    {k : ℕ} (H : HistoryTree k) (y : RowRecords ((D.N-1)+2) H.original.tree)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color v) j
    let z := gaussianSelectedScale (incidentMask D color) v g
    let e := sourceEdge D color i
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let ν := addressMeasure (roundedTrialV5 D M j) H.skeleton
    let x := fun a => sourceAddressField R H a (WithLp.ofLp g,y)
    let Q := fun u : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => ∫ a, rowPotential S (WithLp.ofLp u) a.2 (x a) ∂ν
    let F := sourceIncidentFeature D color i
    let m := fun a => sourceConditionalMean R (WithLp.ofLp g) a.2 (x a) F
    let J := fun a => 1-cdf (roundedTrialV5 D M j) a.2*(m a)^2-
      ∫ r in Ioi a.2, sourceFutureSquare R (WithLp.ofLp g) a.2 r (x a) F ∂freeMeasure (roundedTrialV5 D M j)
    ContDiff ℝ 2 Q ∧ fderiv ℝ Q z b = c*(∫ a, m a ∂ν) ∧
      fderiv ℝ (fderiv ℝ Q) z b b = c^2*(∫ a, J a ∂ν) := by
  intro S R z e b c ν x Q F m J
  have hR : AdmissibleRow R := admissible_rounded _ (actualPartialRows_admissible .incident D clock ζ color v) M j
  have hc (j) : Monotone (S.clock j) := (hR.2.2.2 j).2.1
  let f := fun p : TreeAddress H.vertices × EuclideanSpace ℝ (Edge ((D.N-1)+2)) =>
    rowPotential S (WithLp.ofLp p.2) p.1.2 (x p.1)
  have hx : Measurable x := (measurable_sourceAddressField (R := R) (fun j => (hc j).measurable) H).comp
    (measurable_id.prodMk measurable_const)
  have hm : Measurable f := measurable_rowPotential_apply (fun j => (hc j).measurable)
    ((WithLp.measurable_ofLp 2 _).comp measurable_snd) measurable_fst.snd (hx.comp measurable_fst)
  have h₀ : Integrable (fun a => f (a,0)) ν := by
    have h := AddressedLikelihood.addressedPotential_integrableV4 (roundedTrialV5 D M j) S hc rfl H (WithLp.ofLp (p := 2) 0,y)
    convert h using 1
    funext a
    exact congrArg (rowPotential S (WithLp.ofLp (p := 2) 0) a.2)
      (sourceAddressField_of_clock_eqV4 (R := R) (S := S) rfl H a _ _ y)
  obtain ⟨C,hC,hJ⟩ := rowPotential_disorderJetsV4 S hc
  have hJets a : SpatialLogJetsV4 (fun u => f (a,u)) C := hJ a.2 (x a)
  let : IsFiniteMeasure ν := addressMeasure_finite (roundedTrialV5 D M j) H.skeleton
  have hi := integral_spatialLogJetsV4 ν f C hC hm hJets h₀
  obtain ⟨g₁,g₂⟩ := directional_integral_spatialLogJetsV4 ν f C hC hm hJets h₀ z b
  have h₁ a : fderiv ℝ (fun u => f (a,u)) z b = c*m a :=
    (actualFiniteSelectedPotentialJets D clock ζ color v hv i M j g a.2 (x a)).1
  have h₂ a : fderiv ℝ (fderiv ℝ (fun u => f (a,u))) z b b = c^2*J a :=
    (actualFiniteSelectedPotentialJets D clock ζ color v hv i M j g a.2 (x a)).2
  refine ⟨hi.1,?_,?_⟩
  · rw [g₁]
    simp_rw [h₁]
    rw [integral_const_mul]
  · rw [g₂]
    simp_rw [h₂]
    rw [integral_const_mul]

private theorem actualFiniteIncidentRecordJets (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Fin (D.N-1))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    {k : ℕ} (H : HistoryTree k) (y : RowRecords ((D.N-1)+2) H.original.tree)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color v) j
    let G := H.original
    let z := gaussianSelectedScale (incidentMask D color) v g
    let e := sourceEdge D color i
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let ν := addressMeasure (roundedTrialV5 D M j) H.skeleton
    let L := fun u => completeContinuationLogV4 S G.level G.tree 0 u y
    let F := sourceIncidentFeature D color i
    let σ := fun l => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels l) y
    let x := fun a => sourceAddressField R H a (WithLp.ofLp g,y)
    let m := fun a => sourceConditionalMean R (WithLp.ofLp g) a.2 (x a) F
    let J := fun a => 1-cdf (roundedTrialV5 D M j) a.2*(m a)^2-
      ∫ r in Ioi a.2, sourceFutureSquare R (WithLp.ofLp g) a.2 r (x a) F ∂freeMeasure (roundedTrialV5 D M j)
    fderiv ℝ L z b = c*((∑ l, F (σ l)) - ∫ a, m a ∂ν) ∧
      fderiv ℝ (fderiv ℝ L) z b b = -c^2*(∫ a, J a ∂ν) := by
  intro S R G z e b c ν L F σ x m J
  let Q := fun u : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => ∫ a, rowPotential S (WithLp.ofLp u) a.2 (x a) ∂ν
  let field := fun l => fieldAlong S G.level G.tree (G.labels l) 0 y 1
  let E := fun l => rowEnergy R (WithLp.ofLp g) (field l) (σ l)
  have rows := (rows_of_clockGeometry D clock).1
  have adm : AdmissibleRow S := admissible_rounded _ (incident_axis_admissible D ζ color rows 1) M j
  have hc j : Monotone (S.clock j) := (adm.2.2.2 j).2.1
  obtain ⟨C,_,hpot⟩ := rowPotential_disorderJetsV4 S hc
  obtain ⟨_,hcont⟩ := continuationSpatialLogControlV4 _ S adm G.depth G.level G.schedule.1 G.tree
  have hL : ContDiff ℝ 2 L := ((hpot 0 0).1.const_smul S.s).add (hcont 0 y).1
  have hjet := actualFiniteIncidentAddressJets D clock ζ color v hv i M j H y g
  change ContDiff ℝ 2 Q ∧ fderiv ℝ Q z b = c*(∫ a, m a ∂ν) ∧
    fderiv ℝ (fderiv ℝ Q) z b b = c^2*(∫ a, J a ∂ν) at hjet
  have line (t : ℝ) : L (z+t • b) = (∑ l, E l) + t*(c*∑ l, F (σ l)) - Q (z+t • b) := by
    have h := AddressedLikelihood.recursiveLog_eq_addressedV4 (roundedTrialV5 D M j) S hc rfl rfl H (WithLp.ofLp (z+t • b),y)
    change L (z+t • b) = (∑ l, rowEnergy S (WithLp.ofLp (z+t • b)) (field l) (σ l)) -
      ∫ a, rowPotential S (WithLp.ofLp (z+t • b)) a.2
        (sourceAddressField S H a (WithLp.ofLp (z+t • b),y)) ∂ν at h
    rw [h]
    apply congrArg₂ (· - ·)
    · have he (l) : rowEnergy S (WithLp.ofLp (z+t • b)) (field l) (σ l) = E l + (c*t)*F (σ l) := by
        rw [show rowEnergy S (WithLp.ofLp (z+t • b)) =
            rowEnergy (rowBondPerturbation R e (c*t)) (WithLp.ofLp g) from finiteSelectedEnergyLine D ζ color v hv i M j g t]
        exact rowEnergy_incident_shift D color i R _ _ _ _
      simp_rw [he]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    · apply integral_congr_ae
      exact .of_forall fun a => congrArg (rowPotential S _ a.2)
        (sourceAddressField_of_clock_eqV4 (R := S) (S := R) rfl H a _ _ y)
  obtain ⟨h₁,h₂⟩ := along_sub_affine L Q hL hjet.1 z b _ _ line
  rw [hjet.2.1] at h₁
  rw [hjet.2.2] at h₂
  exact ⟨h₁.trans (by ring),h₂.trans (by ring)⟩

private theorem actualFiniteIncidentRecordScore (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2) {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z₀ : RowRecord ((D.N-1)+2) k H) :
    let M := sourceMesh H.original
    let E := roundedTrialV5 D M j
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color t) j
    let L := completeContinuationLogV4 S H.original.level H.original.tree 0
    let p := incidentMask D color
    let z := gaussianSelectedScale p t (WithLp.toLp 2 z₀.1)
    selectedLogTraceV4 p L z z₀.2 = (incidentVariance D / (D.N-1 : ℕ)) *
      ∑ i : Fin (D.N-1), (D.s + rankedSourceEvaluation E H.skeleton (finiteRecordIncidentSlots (D := D) R H j color i z₀)) := by
  intro M E S R L p z
  let g := WithLp.toLp 2 z₀.1
  let ν := addressMeasure E H.skeleton
  let x := fun a => sourceAddressField R H a z₀
  have hR : AdmissibleRow R := admissible_rounded _ (actualPartialRows_admissible .incident D clock ζ color t) M j
  have hS : AdmissibleRow S := admissible_rounded _ (actualPartialRows_admissible .incident D clock ζ color 1) M j
  have hx : Measurable x := (measurable_sourceAddressField (fun j => (hR.2.2.2 j).2.1.measurable) H).comp
    (measurable_id.prodMk measurable_const)
  let traceE := fun e : Edge ((D.N-1)+2) =>
    let b := EuclideanSpace.basisFun _ ℝ e
    (fderiv ℝ (fun u => L u z₀.2) z b)^2 + fderiv ℝ (fderiv ℝ (fun u => L u z₀.2)) z b b
  change (∑ e, if incidentMask D color e then traceE e else 0) = _
  rw [incidentSelected_sum_eqV4 D color traceE,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let F := sourceIncidentFeature D color i
  let f := fun l => F (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels l) z₀.2)
  let mean := fun a => sourceConditionalMean R z₀.1 a.2 (x a) F
  let J := fun a r => sourceFutureSquare R z₀.1 a.2 r (x a) F
  let e := sourceEdge D color i
  let b := EuclideanSpace.basisFun _ ℝ e
  let c := Real.sqrt (S.bondVar e)
  let Q := fun a => 1-cdf E a.2*(mean a)^2 - ∫ r in Ioi a.2, J a r ∂freeMeasure E
  have hF (σ) : ‖F σ‖ ≤ 1 := by simp [F, sourceIncidentFeature, Real.norm_eq_abs]
  have hf l : (f l)^2 = 1 := by simp [f,F,sourceIncidentFeature,mul_pow]
  have hm : Measurable mean := SKUpper.Route.MarkedHeat.measurable_conditionalMean_at R hR F
    (fun _ => z₀.1) Prod.snd x measurable_const measurable_snd hx
  have hJ : Measurable (Function.uncurry J) := SKUpper.Route.MarkedHeat.measurable_futureSquare_at R hR F
    (fun _ => z₀.1) (fun u : TreeAddress H.vertices × Level => u.1.2) Prod.snd (x ∘ Prod.fst)
    measurable_const measurable_fst.snd measurable_snd (hx.comp measurable_fst)
  have hsplit := rankedRecord_curvatureV5 E H.skeleton hk f hf mean J hm
    (fun a => norm_sourceConditionalMean_le_oneV4 R hR F hF _ _ _) hJ
    (fun a r hr => norm_sourceFutureSquare_le_oneV4 R hR F hF _ hr.le _)
  obtain ⟨h₁,h₂⟩ := actualFiniteIncidentRecordJets D clock ζ color t ht i M j H z₀.2 g
  change fderiv ℝ (fun u => L u z₀.2) z b = c*((∑ l, f l)- ∫ a, mean a ∂ν) at h₁
  change fderiv ℝ (fderiv ℝ (fun u => L u z₀.2)) z b b = -c^2*(∫ a, Q a ∂ν) at h₂
  have hvar : c^2 = incidentVariance D / (D.N-1 : ℕ) :=
    (Real.sq_sqrt (hS.2.2.1 e)).trans (incidentSelected_fullVarianceV4 D ζ color i)
  exact scalar_incident_curvature _ _ c (∑ l, f l) (∫ a, mean a ∂ν) (∫ a, Q a ∂ν) _ _ h₁ h₂ hvar hsplit

private theorem actualFiniteIncidentTrace_eq_rankedNumerator (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (σ : Fin k → SourceSpin D) (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let M := sourceMesh H.original
    let E := roundedTrialV5 D M j
    let P := sourceSpinAtomV4 D σ
    let R := M.row (incidentOnlyRow D ζ color t) j
    let G := H.original
    let μ := rawLaw R G.level G.tree
    let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D G P z.2
    let F := fun i z => scaleRankedV5 (W z) (recordIncidentSlotsV5 E R color i H z)
    finiteIncidentAtomTraceV5 D H ζ color σ j t =
      (1/2 : ℝ) * (rootNormalizer R * ((incidentVariance D/(D.N-1 : ℕ)) *
        ∑ i, (D.s * rowTestValue D R G P + rankedSourceEvaluation E H.skeleton (expectRankedV5 μ (F i))))) := by
  intro M E P R G μ W F
  let S := M.row (incidentOnlyRow D ζ color 1) j
  let T := H.skeleton
  let p := incidentMask D color
  let c := incidentVariance D/(D.N-1 : ℕ)
  have hR : AdmissibleRow R := admissible_rounded _ (actualPartialRows_admissible .incident D clock ζ color t) M j
  let : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ G.level G.tree
    G.schedule.2.1 G.schedule.1 G.schedule.2.2
  dsimp only [finiteIncidentAtomTraceV5]
  rw [sourceMesh_tree_eq]
  apply congrArg ((1/2 : ℝ)*·)
  apply congrArg (rootNormalizer R * ·)
  let φ := fun i z => D.s * W z + rankedSourceEvaluation E T (F i z)
  have hf (i : Fin (D.N-1)) := integral_rankedSourceEvaluationV5 μ E T (F i)
    (recordIncidentSlots_jointIntegrableV5 E R hR color i H P μ)
  obtain ⟨C,hC⟩ := (Set.finite_range fun s => ‖P s‖).bddAbove
  have hW : Integrable W μ := Integrable.of_bound ((measurable_readTreeTest D G P).comp measurable_snd).aestronglyMeasurable
    C (.of_forall fun z => hC ⟨_,rfl⟩)
  have hi (i : Fin (D.N-1)) : Integrable (φ i) μ := (hW.const_mul D.s).add (hf i).1
  have hrow (z : RowRecord ((D.N-1)+2) k H) : selectedRawTracePayoffV4 D S G P p t z = c*∑ i, φ i z := by
    change W z * selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
      (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2 = _
    have h := actualFiniteIncidentRecordScore D clock ζ color H hk j t ht z
    change selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
      (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2 =
      c*∑ i, (D.s+rankedSourceEvaluation E T (recordIncidentSlotsV5 E R color i H z)) at h
    rw [h]
    rw [mul_left_comm,Finset.mul_sum]
    apply congrArg (c*·)
    apply Finset.sum_congr rfl
    intro i _
    change W z*(D.s+rankedSourceEvaluation E T (recordIncidentSlotsV5 E R color i H z)) =
      D.s*W z+rankedSourceEvaluation E T (scaleRankedV5 (W z) (recordIncidentSlotsV5 E R color i H z))
    rw [rankedSourceEvaluation_scaleV5,mul_add,mul_comm (W z) D.s]
  rw [integral_congr_ae (.of_forall hrow),integral_const_mul]
  apply congrArg (c*·)
  change (∫ z, ∑ i : Fin (D.N-1), φ i z ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ z, D.s*W z+rankedSourceEvaluation E T (F i z) ∂μ) = _
  rw [integral_add (hW.const_mul D.s) (hf i).1, integral_const_mul,(hf i).2]
  rfl

theorem actualFiniteIncidentAtomTrace_nativePrice (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let M := sourceMesh H.original
    let E := roundedTrialV5 D M j
    let A := gridSource D H j
    let P := sourceSpinAtomV4 D σ
    let R := M.row (incidentOnlyRow D ζ color x) j
    NativePayIntegrable A (incidentGraftValue D R P color) ∧
      finiteIncidentAtomTraceV5 D H ζ color σ j x =
      rootNormalizer R * (incidentVariance D / 2 * (D.s * rowTestValue D R H.original P +
        nativeFiveSum E A (incidentGraftValue D R P color))) := by
  intro M E A P R
  let μ : Measure (RowRecord ((D.N-1)+2) k H) := rawLaw R H.original.level H.original.tree
  let n := D.N - 1
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := hN; dsimp [n]; omega)
  have hR : AdmissibleRow R := admissible_rounded _ (actualPartialRows_admissible .incident D clock ζ color x) M j
  let prob : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ H.original.level H.original.tree
    H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2
  let fin : IsFiniteMeasure μ := inferInstance
  let f : Fin n → AddressedAppend H → ℝ := fun i : Fin n => siteFeatureReceiptV5 E R P color i (H := H)
  let W := fun z : RowRecord ((D.N-1)+2) k H => readTreeTest D H.original P z.2
  let F := fun (i : Fin n) (z : RowRecord ((D.N-1)+2) k H) => scaleRankedV5 (W z) (recordIncidentSlotsV5 E R color i H z)
  have hsite (i : Fin n) := expectRanked_eq_nativeFive μ hk A (F i) (f i)
    (@recordIncidentSlots_jointIntegrableV5 E R hR color i k H P μ fin)
    (expectedIncidentSite_legalV5 E R hR H hk P color i A (gridSource_geometry D H j))
  have havg : incidentGraftValue D R P color (H := H) = fun C => (n:ℝ)⁻¹ * ∑ i, f i C := by
    funext C
    rw [incidentGraftValue,insertedIncident_siteAverageV5 D R hR P C color,div_eq_inv_mul]
    rfl
  have hpaid : nativeFiveSum E A (incidentGraftValue D R P color) =
      (n:ℝ)⁻¹ * ∑ i, nativeFiveSum E A (f i) := by
    rw [havg,nativeFiveSum_mul,nativeFiveSum_siteSum A f (fun i => (hsite i).1)]
  constructor
  · rw [havg]
    exact (NativePayIntegrable.siteSum A f (fun i => (hsite i).1)).const_mul _
  have ht := actualFiniteIncidentTrace_eq_rankedNumerator D clock ζ color H hk σ j x hx
  change _ = (1/2:ℝ) * (rootNormalizer R * ((incidentVariance D/(n:ℝ)) *
    ∑ i : Fin n, (D.s * rowTestValue D R H.original P + rankedSourceEvaluation E H.skeleton (expectRankedV5 μ (F i))))) at ht
  rw [ht,hpaid,Finset.sum_add_distrib]
  simp only [(show ∀ i, rankedSourceEvaluation E H.skeleton (expectRankedV5 μ (F i)) = nativeFiveSum E A (f i)
    from fun i => (hsite i).2),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end
end SKSharp
