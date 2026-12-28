module
public import SKUpper.MarkedAdapters.FiniteProfileRecordCovarianceV5
public import SKUpper.Route.Marked.ClockWholeProductHeat
import all SKUpper.Route.Marked.ClockWholeProductHeat
import all SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT

set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private finiteStateClockRankOne_siteCovariance from SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
open private extendedMean_monotone_here sourceDomain_posTime from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private gaussianSelectedScale_eq_diagonal clockWholeProductLog_eq_flat
  from SKUpper.Route.Marked.ClockWholeProductHeat

theorem clockTrace_fieldMap_eq_split (D : Trial) (ζ : SourceParameters) (color : Fin 2) (a b : Level)
    {x : ℝ} (hx : x ≤ 1) :
    finiteClockSplitFieldMapV5 D ζ color a b x =
      finiteStateGaussianSumMap (rowGaussianInput (compensatingOnlyRow D ζ color 1) a b)
        (Real.sqrt (1-x) • finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
          (incidentVariance D * (extendedMean D b - extendedMean D a))) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [finiteClockSplitFieldMap_applyV5 D ζ color a b hx,finiteStateGaussianSumMap_apply]
  rfl

theorem clockTrace_fieldCovariance_eq (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {a b : Level} (hab : a ≤ b) (σ τ : SourceSpin D) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    finiteStateSpectralCovariance (rowGaussianInput (compensatingOnlyRow D ζ color x) a b) σ τ =
      finiteStateSpectralCovariance (finiteClockSplitFieldMapV5 D ζ color a b x) σ τ := by
  have hmono := extendedMean_monotone_here D (sourceDomain_posTime domain)
  have hgain : 0 ≤ (1-x)*(incidentVariance D * (extendedMean D b-extendedMean D a)) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg (incidentVariance_nonneg D) (sub_nonneg.mpr (hmono hab)))
  rw [finiteClockFieldCovariance_affineV5 D K tag domain ζ color hab σ τ hx]
  dsimp only [finiteClockSplitFieldMapV5]
  rw [finiteStateSpectralCovariance_sumMap,finiteStateClockRankOne_siteCovariance _ _ hgain]
  rfl

theorem finiteClock_flatRecord_integral (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (G : OriginalTree k)
    (hM : ∀ i < G.depth, Disjoint (range (M.round j)) (Ioo (G.level (i+1)) (G.level i)))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (P : FiniteStateField (SourceSpin D) × Records (FiniteStateField (SourceSpin D)) (SourceSpin D) G.tree → ℝ)
    (hP : Measurable P) :
    let R := M.row (compensatingOnlyRow D ζ color x) j
    let V := rowEnergy R 0 0
    let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
    let A := fun i => finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) x
    let B := rowBondGaussianInput R
    rootNormalizer R * (∫ z, P (finiteProfileRootRecordV5 R G.level G.tree z) ∂rawLaw R G.level G.tree) =
      ∫ z, Real.exp (finiteGaussianFlatLogWeightV4 V a A R.s G.tree B z) *
        P (finiteCascadeTreeReferenceRootFlatRecord A G.tree B 0 z)
        ∂finiteCascadeTreeGaussianFlatReferenceMeasure (S:=SourceSpin D)
          (I:=Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) (J:=Edge ((D.N-1)+2)) G.tree := by
  intro R V a A B
  have hR : AdmissibleRow R := admissible_rounded _
    (PartialVarianceDirection.clock.admissible D K tag domain ζ color x) M j
  have hMass (i : ℕ) (hi : i < G.depth) : (R.μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
    roundedProfile_zero_openCellV3 M _ j _ _ (hM i hi)
  have hCov (i : ℕ) (σ τ : SourceSpin D) :
      finiteStateSpectralCovariance (rowGaussianInput R (G.level (i+1)) (G.level i)) σ τ =
        finiteStateSpectralCovariance (A i) σ τ :=
    clockTrace_fieldCovariance_eq D K tag domain ζ color (G.schedule.1 (Nat.le_succ i)) σ τ hx
  exact finiteProfile_flatRecord_integral_of_covarianceV5 R hR G.level G.schedule.2.1 G.schedule.1
    G.tree G.schedule.2.2 hMass A hCov P hP

private theorem clockReference_scaling {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (c : I → Bool) (t : ℝ)
    (hL : ∀ j, L t j = (A j).comp (finiteGaussianDiagonal (fun i => if c i then Real.sqrt t else 1)))
    (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)) (σ : TerminalSpins S T) :
    let w := gaussianSelectedScale (clockReferenceMask (J:=J) T c) t z
    finiteCascadeTreeReferenceRootFlatRecord (L t) T B 0 (z,σ) =
      finiteCascadeTreeReferenceRootFlatRecord A T B 0 (w,σ) ∧
    finiteGaussianFlatLogWeightV4 V a (L t) s T B (z,σ) = clockWholeProductLog V a s T L A B σ (t,w) := by
  intro w
  have hz : finiteCascadeTreeReferenceRootFlatRecord (L t) T B 0 (z,σ) =
      finiteCascadeTreeReferenceRootFlatRecord A T B 0 (w,σ) := by
    have h := finiteCascadeTreeReferenceRootFlatRecord_coordinate_scaling A
      (fun i => if c i then Real.sqrt t else 1) T B (0 : FiniteStateField S) z σ
    rw [← gaussianSelectedScale_eq_diagonal] at h
    rw [funext hL]
    exact h
  refine ⟨hz,?_⟩
  rw [← clockWholeProductLog_eq_flat]
  unfold clockWholeProductLog frozenVertexCLM
  have h (v : FiniteCascadeRecordVertex T) :
      finiteCascadeRecordVertexCLM (L t) T v (B (finiteGaussianLeft z),finiteGaussianRight z) =
        finiteCascadeRecordVertexCLM A T v (B (finiteGaussianLeft w),finiteGaussianRight w) := by
    have he := congrArg (fun p : FiniteStateField S × Records (FiniteStateField S) S T => v.field p.1 p.2) hz
    simpa only [finiteCascadeTreeReferenceRootFlatRecord,zero_add,finiteCascadeReference_vertex_field_eq_clm] using he
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  simp_rw [h]

theorem finiteClock_scaledRecord_integral (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (G : OriginalTree k)
    (hM : ∀ i < G.depth, Disjoint (range (M.round j)) (Ioo (G.level (i+1)) (G.level i)))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (P : FiniteStateField (SourceSpin D) × Records (FiniteStateField (SourceSpin D)) (SourceSpin D) G.tree → ℝ)
    (hP : Measurable P) :
    let R := fun u => M.row (compensatingOnlyRow D ζ color u) j
    let V := rowEnergy (R 1) 0 0
    let a := fun i => Paper.parisiCDF (R 1).μ (G.level (i+1))
    let base := fun i => rowGaussianInput (R 1) (G.level (i+1)) (G.level i)
    let gain := fun i => finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
      (incidentVariance D * (extendedMean D (G.level i) - extendedMean D (G.level (i+1))))
    let L := fun t i => finiteStateGaussianSumMap (base i) (Real.sqrt t • gain i)
    let A := fun i => finiteStateGaussianSumMap (base i) (gain i)
    let B := rowBondGaussianInput (R 1)
    let t := 1-x
    let c : Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2) → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let f := fun z => gaussianSelectedScale (clockReferenceMask (J:=Edge ((D.N-1)+2)) G.tree c) t z
    rootNormalizer (R x) * (∫ z, P (finiteProfileRootRecordV5 (R x) G.level G.tree z) ∂rawLaw (R x) G.level G.tree) =
      ∫ z, Real.exp (clockWholeProductLog V a (R 1).s G.tree L A B z.2 (t,f z.1)) *
        P (finiteCascadeTreeReferenceRootFlatRecord A G.tree B 0 (f z.1,z.2))
        ∂finiteCascadeTreeGaussianFlatReferenceMeasure (S:=SourceSpin D)
          (I:=Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) (J:=Edge ((D.N-1)+2)) G.tree := by
  intro R V a base gain L A B t c f
  have hL (i : ℕ) : L t i = (A i).comp (finiteGaussianDiagonal (fun p => if c p then Real.sqrt t else 1)) := by
    apply ContinuousLinearMap.ext
    intro z
    have hc : (fun p => if c p then Real.sqrt t else 1) =
        Sum.elim (fun _ : Fin ((D.N-1)+2) => 1) (fun _ : Fin ((D.N-1)+2) => Real.sqrt t) := by
      funext p
      cases p <;> simp [c]
    rw [hc]
    simp only [A,L,ContinuousLinearMap.comp_apply,finiteStateGaussianSumMap_apply,
      finiteGaussianLeft_diagonal,finiteGaussianRight_diagonal,smul_apply]
    congr 1
    · congr 1
      ext p
      simp
    · rw [← map_smul]
      congr 1
  have hMap (i : ℕ) : finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) x = L t i :=
    clockTrace_fieldMap_eq_split D ζ color _ _ hx.2
  rw [finiteClock_flatRecord_integral D K tag domain ζ color M j G hM hx P hP]
  simp_rw [hMap]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  obtain ⟨hr,he⟩ := clockReference_scaling V a (R 1).s G.tree L A B c t hL z.1 z.2
  change Real.exp (finiteGaussianFlatLogWeightV4 V a (L t) (R 1).s G.tree B (z.1,z.2)) *
    P (finiteCascadeTreeReferenceRootFlatRecord (L t) G.tree B 0 (z.1,z.2)) = _
  rw [hr,he]

end SKUpper.Route.MarkedHeat
