module
public import SKUpper.MarkedAdapters.FiniteRootPhysicalSplitV4
public import SKUpper.MarkedAdapters.IndependentPairPhysicalCutV4
public import SKUpper.MarkedAdapters.FiniteRootInteriorScoreV4
public import SKUpper.MarkedAdapters.FiniteRootSplitAtomSumV4
public import SKUpper.MarkedAdapters.FiniteProfileSupportingMeshV3
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon SpinGlass.AT
open scoped Classical BigOperators Topology
namespace SKUpper.Marked
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem rounded_root_creationRank_interiorV4 {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) l
    HasDerivAt (fun u => rootNormalizer (R u))
      (-(rootNormalizer (R x)) * (incidentVariance D / 2 *
        (D.s * ∫ w, rowTestValue D (R x) (independentPairTreeV4 (M.round l (freeQuantile D w)))
          (independentPairTestV4 D color (M.round l (freeQuantile D w))) ∂freeRanks D.s))) x := by
  intro R
  obtain ⟨q,n,_,hq,h0,hn,_,_,_,_,hMesh⟩ := retainedProfile_supportingMeshV3 M (independentPairTreeV4 0) l
  let a := finiteRootScheduleMass (R x) q n
  let L := finiteRootScheduleInput (R x) q n
  let F := fun r => rowTestValue D (R x) (independentPairTreeV4 r) (independentPairTestV4 D color r)
  let P := fun p => finiteStateCascadeCovarianceMoment (fun (_ : SourceSpin D) => 0) a L p (n+1-p) 0
    (sourcePairTest D color (sourceDefect D) (q p))
  have hr := admissible_rounded _ ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)) M l
  have hMass (j) (hj : j<n) : ((R x).μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0 :=
    roundedProfile_zero_openCellV3 M (twoProbeRow D (sourceAxis ζ color x)) l _ _ (hMesh j hj)
  have hV : rowEnergy (R x) 0 0 = fun (_ : SourceSpin D) => (0 : ℝ) := by
    funext σ
    simp [R,RetainedMesh.row,twoProbeRow,rowEnergy]
  have moment (p) (hp : p ≤ n) : P p = F (q p) := by
    have hsum : p+(n-p)=n := by omega
    have h := independentPair_full_splitLawV4 D (R x) hr q h0 hq p (n-p) (by rw [hsum]; exact hn)
      (by rw [hsum]; exact hMass) (independentPairTestV4 D color (q p))
    rw [hsum,hV] at h
    simp_rw [independentPairLabeledTestV4] at h
    rw [show n-p+1=n+1-p by omega] at h
    exact h.symm
  have hRank : (∫ w, F (M.round l (freeQuantile D w)) ∂freeRanks D.s) =
      (1-a 0)*F (q 0) + ∑ j ∈ Finset.range n, (a j-a (j+1))*F (q (j+1)) := by
    have hF : Measurable F := measurable_independentPairPhysicalCutV4 D (R x) hr color
    have hm : Measurable (M.round l ∘ freeQuantile D) := (M.measurable l).comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    calc
      _ = ∫ r, F r ∂(freeRanks D.s).map (M.round l ∘ freeQuantile D) :=
        (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by
        rw [roundedFreeQuantile_mapV4 D (sourceAxis ζ color x) M l]
        exact finiteProfile_freeRankSplitSumV4 (R x) hr q hq h0 n hn hMass F
          (integrable_independentPairPhysicalCutV4 D (R x) hr color)
  have hd := rounded_root_interior_scoreV4 M l D K tag domain ζ color q hq h0 n hn hMesh hx
  change HasDerivAt (fun u => rootNormalizer (R u))
    (-(rootNormalizer (R x)) * (D.s * (incidentVariance D / 2) *
        ((1-a 0) * P 0 + ∑ j ∈ Finset.range n, (a j - a (j+1)) * P (j+1)))) x at hd
  have sum : (∑ j ∈ Finset.range n, (a j-a (j+1))*P (j+1)) =
      ∑ j ∈ Finset.range n, (a j-a (j+1))*F (q (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [moment (j+1) (Finset.mem_range.mp hj)]
  rw [sum,moment 0 (Nat.zero_le _),← hRank] at hd
  apply hd.congr_deriv
  change -(rootNormalizer (R x)) * (D.s * (incidentVariance D / 2) * _) =
    -(rootNormalizer (R x)) * ((incidentVariance D / 2) * (D.s * ∫ w, F (M.round l (freeQuantile D w)) ∂freeRanks D.s))
  ring

end SKUpper.Marked
