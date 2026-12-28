module
public import SKUpper.Route.Marked.ClockRecordScoreIntegrability
public import SKUpper.Route.Marked.ClockContractedAtom
public import FourPapersCommon.FiniteCascadeReferenceTerminalProjection
import all SKUpper.Route.Marked.ClockFlatRecordTransport
import all SKUpper.Route.Marked.ClockNativeRecordScore
import all SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy FiniteCascadeGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained QuantitativePaper SpinGlass.AT
open scoped Classical

set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private clockReference_scaling from SKUpper.Route.Marked.ClockFlatRecordTransport
open private clockRecordCofactor_congr from SKUpper.Route.Marked.ClockNativeRecordScore
open private measurable_terminalSamplesV4 from SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private theorem clockContractedRecordScore_eq_cofactor {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (σ : TerminalSpins S T) (t : ℝ)
    (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (I ⊕ I) T))
    (i : I) (K : FiniteStateField S) (Q : ℕ → ℝ) :
    let G := fun p => finiteStateClockRankOne i K (Q p-Q (p+1))
    let L := fun w p => finiteStateGaussianSumMap (A p) (Real.sqrt w • G p)
    let A' := fun p => finiteStateGaussianSumMap (A p) (G p)
    let Y := finiteCascadeTreeReferenceRootFlatRecord A' T B 0 (z,σ)
    clockContractedRecordScore V a s T A B σ t z i K Q =
      Real.exp (clockWholeProductLog V a s T L A' B σ (t,z)) * (1/2 : ℝ) *
        clockFiniteRecordCofactor V a s T (L t) K Q Y := by
  intro G L A' Y
  have hField (v : FiniteCascadeRecordVertex T) : frozenVertexCLM A' B v z = v.field Y.1 Y.2 := by
    simp only [Y,frozenVertexCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      finiteCascadeTreeReferenceRootFlatRecord,zero_add,finiteCascadeReference_vertex_field_eq_clm]
  have hs (j : ObservationLeaf T) : observationLeafTerminalSpin T j σ = observationLeafSpin T j Y.2 := by
    have hsp : finiteCascadeRecordTerminalSpins T Y.2 = σ :=
      finiteCascadeRecordTerminalSpins_referenceRoot A' T B 0 z σ
    rw [← hsp,observationLeafTerminalSpin_record]
  unfold clockFiniteRecordCofactor
  have he := clockRecordCofactor_congr a s T Q
    (fun j => congrArg K (hs j))
    (fun v => congrArg (fun y => fderiv ℝ (finiteStateGaussianTerminalCascade V a (L t) v.depth) y K) (hField v))
    (fun v p _ => congrArg (fun y => finiteStateCascadePairMoment V a (L t) (p+1) (v.depth-(p+1)) y K K)
      (hField v))
  exact congrArg (fun c => Real.exp (clockWholeProductLog V a s T L A' B σ (t,z)) * (1/2 : ℝ) * c) he

private theorem clockSplit_scaled {S I : Type} [Fintype S] [Fintype I]
    (A G : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (t : ℝ) (p : ℕ) :
    let c : I ⊕ I → Bool := Sum.elim (fun _ => false) (fun _ => true)
    finiteStateGaussianSumMap (A p) (Real.sqrt t • G p) =
      (finiteStateGaussianSumMap (A p) (G p)).comp
        (finiteGaussianDiagonal (fun i => if c i then Real.sqrt t else 1)) := by
  intro c
  apply ContinuousLinearMap.ext
  intro z
  have hc : (fun i => if c i then Real.sqrt t else 1) =
      Sum.elim (fun _ : I => 1) (fun _ : I => Real.sqrt t) := by
    funext p
    cases p <;> simp [c]
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply,finiteStateGaussianSumMap_apply,
    finiteGaussianLeft_diagonal,finiteGaussianRight_diagonal,smul_apply]
  congr 1
  · congr 1
    ext p
    simp
  · rw [← map_smul]
    congr 1

private theorem sum_clockContractedScore_eq_flat {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (t : ℝ) (i : I) (K : FiniteStateField S)
    (Q : ℕ → ℝ) (P : TerminalSpins S T → ℝ) (hP : Measurable P) (C : ℝ) (hC : 0 ≤ C)
    (hPb : ∀ τ, ‖P τ‖ ≤ C) :
    let G := fun p => finiteStateClockRankOne i K (Q p-Q (p+1))
    let L := fun w p => finiteStateGaussianSumMap (A p) (Real.sqrt w • G p)
    let Z := FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (I ⊕ I) T)
    let c : I ⊕ I → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let mask := clockReferenceMask (J:=J) T c
    let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=S) (I:=I ⊕ I) (J:=J) T
    (∑ τ : TerminalSpins S T, P τ * ∫ z : Z,
      clockContractedRecordScore V a s T A B τ t (gaussianSelectedScale mask t z) i K Q ∂stdGaussian Z) =
      (1/2 : ℝ) * ∫ z, Real.exp (finiteGaussianFlatLogWeightV4 V a (L t) s T B z) *
        (P z.2 * clockFiniteRecordCofactor V a s T (L t) K Q
          (finiteCascadeTreeReferenceRootFlatRecord (L t) T B 0 z)) ∂μ := by
  intro G L Z c mask μ
  let A' := fun p => finiteStateGaussianSumMap (A p) (G p)
  let Y := finiteCascadeTreeReferenceRootFlatRecord (L t) T B 0
  let Φ := clockFiniteRecordCofactor V a s T (L t) K Q
  let W := fun z => Real.exp (finiteGaussianFlatLogWeightV4 V a (L t) s T B z)
  let U := fun z => W z * (P z.2 * Φ (Y z))
  obtain ⟨hΦ,CΦ,hCΦ,hbΦ⟩ := clockFiniteRecordCofactor_control V a ha s T (L t) K Q
  let N := finiteCascadeTreeGaussianNormalizer V a (L t) s d B 0
  have hn : 0 < N := finiteCascadeTreeGaussianNormalizer_pos V a ha (L t) s d B 0
  have hW : Integrable W μ := by
    refine ((integrable_finiteCascadeTreeGaussianFlatDensity V a ha (L t) s T B 0).const_mul N).congr ?_
    refine .of_forall fun z => ?_
    change N * (W z / N) = W z
    field_simp
  have hy : Measurable Y := measurable_finiteCascadeTreeReferenceRootFlatRecord (L t) T B 0
  have hI : Integrable U μ := by
    have hPay : Measurable (fun z => P z.2 * Φ (Y z)) := (hP.comp measurable_snd).mul (hΦ.comp hy)
    refine (hW.mul_const (C*CΦ)).mono' (hW.aestronglyMeasurable.mul hPay.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    dsimp only [U]
    have hWpos : 0 ≤ W z := Real.exp_nonneg _
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hWpos]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hPb _) (hbΦ _) (norm_nonneg _) hC) hWpos
  change (∑ τ : TerminalSpins S T, P τ * ∫ z : Z,
      clockContractedRecordScore V a s T A B τ t (gaussianSelectedScale mask t z) i K Q ∂stdGaussian Z) =
    (1/2 : ℝ) * ∫ z, U z ∂μ
  have : IsFiniteMeasure (terminalSpinCountingLaw S T) := isFiniteMeasure_terminalSpinCountingLaw S T
  change _ = (1/2 : ℝ) * ∫ z, U z ∂(stdGaussian Z).prod (terminalSpinCountingLaw S T)
  rw [integral_prod_symm _ hI,terminalSpinCountingLaw_eq_count,integral_count,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  let w := gaussianSelectedScale mask t z
  have hL (p : ℕ) : L t p = (A' p).comp (finiteGaussianDiagonal (fun j => if c j then Real.sqrt t else 1)) :=
    clockSplit_scaled A G t p
  obtain ⟨hr,he⟩ := clockReference_scaling V a s T L A' B c t hL z σ
  change P σ * clockContractedRecordScore V a s T A B σ t w i K Q = (1/2 : ℝ) * U (z,σ)
  rw [clockContractedRecordScore_eq_cofactor]
  change P σ * (Real.exp (clockWholeProductLog V a s T L A' B σ (t,w)) * (1/2 : ℝ) *
      Φ (finiteCascadeTreeReferenceRootFlatRecord A' T B 0 (w,σ))) = (1/2 : ℝ) * (W (z,σ) * (P σ * Φ (Y (z,σ))))
  rw [← he,← hr]
  change P σ * (W (z,σ) * (1/2 : ℝ) * Φ (Y (z,σ))) = (1/2 : ℝ) * (W (z,σ) * (P σ * Φ (Y (z,σ))))
  ring

private theorem eval_terminalSamples_eq_leaf {S : Type} {d : ℕ}
    (T : FiniteTerminalGenealogy d) (i : ObservationLeaf T) (σ : TerminalSpins S T) :
    eval T.asGenealogy (genealogySpinAddress T i) (terminalSamplesV4 T σ) =
      observationLeafTerminalSpin T i σ := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih i σ
  | fork T U ihT ihU => cases i with
    | inl i => exact ihT i σ.1
    | inr i => exact ihU i σ.2

theorem finiteContractedClockAtom_eq_native (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (support : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i))) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let R := (sourceMesh H.original).row (compensatingOnlyRow D ζ color x) j
    let F := finiteClockSiteFeature (probeSite D color)
    let Q := fun p => incidentVariance D * extendedMean D (G.level p)
    let W := fun z : RawSample ((D.N-1)+2) G.tree =>
      sourceSpinAtomV4 D σ (fun i => observationLeafSpin G.tree (G.labels i) z.2)
    finiteContractedClockAtom D H G ζ color σ j x =
      -((1/2 : ℝ) * (rootNormalizer R * ∫ z,
        W z * clockNativeRecordCofactor R G.level G.tree F Q z ∂rawLaw R G.level G.tree)) := by
  intro R F Q W
  let M := sourceMesh H.original
  let R₁ := M.row (compensatingOnlyRow D ζ color 1) j
  let a := fun p => Paper.parisiCDF R₁.μ (G.level (p+1))
  let A := fun p => rowGaussianInput R₁ (G.level (p+1)) (G.level p)
  let t := 1-x
  let i := probeSite D color
  let B := rowBondGaussianInput R₁
  let V := rowEnergy R₁ 0 0
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  let C := fun τ : TerminalSpins (SourceSpin D) G.tree => P (terminalSamplesV4 G.tree τ)
  let L := fun p => finiteStateGaussianSumMap (A p) (Real.sqrt t • finiteStateClockRankOne i F (Q p-Q (p+1)))
  let Φ := clockFiniteRecordCofactor V a R₁.s G.tree L F Q
  let S := fun z : FiniteStateField (SourceSpin D) × Records (FiniteStateField (SourceSpin D)) (SourceSpin D) G.tree =>
    C (finiteCascadeRecordTerminalSpins G.tree z.2) * Φ z
  let Z := FiniteStateGaussianInput (Edge ((D.N-1)+2) ⊕
    GaussianCoordinateIndex (Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) G.tree)
  let mask := clockReferenceMask (J:=Edge ((D.N-1)+2)) G.tree
    (Sum.elim (fun _ : Fin ((D.N-1)+2) => false) (fun _ : Fin ((D.N-1)+2) => true))
  have hR : AdmissibleRow R := admissible_rounded _
    (PartialVarianceDirection.clock.admissible D K tag domain ζ color x) M j
  have hm (p : ℕ) (hp : p < G.depth) : (R.μ : Measure Level) (Ioo (G.level (p+1)) (G.level p)) = 0 :=
    roundedProfile_zero_openCellV3 M _ j _ _ (support p hp)
  have ha (p : ℕ) : 0 ≤ a p := Paper.parisiCDF_nonneg _ _
  have hP : Measurable P := (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
    (Measurable.of_eval fun l => measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels l)))
  have hC : Measurable C := hP.comp (measurable_terminalSamplesV4 G.tree)
  have hBound (τ : TerminalSpins (SourceSpin D) G.tree) : ‖C τ‖ ≤ 1 := by
    unfold C P finiteProfileLabeledTestV4 sourceSpinAtomV4
    split <;> simp
  have hS : Measurable S := (hC.comp ((measurable_finiteCascadeRecordTerminalSpins G.tree).comp measurable_snd)).mul
    (clockFiniteRecordCofactor_control V a ha R₁.s G.tree L F Q).1
  have hL (p : ℕ) : finiteClockSplitFieldMapV5 D ζ color (G.level (p+1)) (G.level p) x = L p := by
    rw [clockTrace_fieldMap_eq_split D ζ color _ _ hx.2]
    have he : Q p-Q (p+1) = incidentVariance D * (extendedMean D (G.level p)-extendedMean D (G.level (p+1))) := by
      dsimp [Q]
      ring
    simp only [L,A,t,i,F,he]
    rfl
  have hCov (p : ℕ) (τ π : SourceSpin D) :
      finiteStateSpectralCovariance (rowGaussianInput R (G.level (p+1)) (G.level p)) τ π =
        finiteStateSpectralCovariance (L p) τ π := by
    rw [← hL p]
    exact clockTrace_fieldCovariance_eq D K tag domain ζ color (G.schedule.1 (Nat.le_succ p)) τ π hx
  have hW (z : RawSample ((D.N-1)+2) G.tree) : S (finiteProfileRootRecordV5 R G.level G.tree z) =
      W z * clockNativeRecordCofactor R G.level G.tree F Q z := by
    change C (finiteCascadeRecordTerminalSpins G.tree (finiteProfileRootRecordV5 R G.level G.tree z).2) *
      Φ (finiteProfileRootRecordV5 R G.level G.tree z) = _
    have hRead : C (finiteCascadeRecordTerminalSpins G.tree (finiteProfileRootRecordV5 R G.level G.tree z).2) = W z := by
      unfold C P W finiteProfileLabeledTestV4
      congr 1
      funext l
      rw [eval_terminalSamples_eq_leaf,observationLeafTerminalSpin_record,finiteProfileRootRecord_spinV5]
    rw [hRead]
    congr 1
    exact clockFiniteRecordCofactor_eq_native R hR G.level G.schedule.2.1 G.schedule.1 G.tree hm L hCov F Q z
  have hNative := finiteProfile_flatRecord_integral_of_covarianceV5 R hR G.level G.schedule.2.1 G.schedule.1 G.tree
    G.schedule.2.2 hm L hCov S hS
  have hSum := sum_clockContractedScore_eq_flat V a ha R₁.s G.tree A B t i F Q C hC 1 zero_le_one hBound
  change -(∑ τ : TerminalSpins (SourceSpin D) G.tree, C τ * ∫ z : Z,
      clockContractedRecordScore V a R₁.s G.tree A B τ t (gaussianSelectedScale mask t z) i F Q
      ∂stdGaussian Z) = _
  rw [hSum]
  have he (z : Z × TerminalSpins (SourceSpin D) G.tree) :
      (C z.2 * Φ (finiteCascadeTreeReferenceRootFlatRecord L G.tree B 0 z)) =
        S (finiteCascadeTreeReferenceRootFlatRecord L G.tree B 0 z) := by
    unfold S
    rw [finiteCascadeRecordTerminalSpins_referenceRoot]
  let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=SourceSpin D)
    (I:=Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) (J:=Edge ((D.N-1)+2)) G.tree
  let w := fun z : Z × TerminalSpins (SourceSpin D) G.tree =>
    Real.exp (finiteGaussianFlatLogWeightV4 V a L R₁.s G.tree B z)
  let Y := finiteCascadeTreeReferenceRootFlatRecord L G.tree B 0
  change rootNormalizer R * (∫ z, S (finiteProfileRootRecordV5 R G.level G.tree z) ∂rawLaw R G.level G.tree) =
    ∫ z, w z * S (Y z) ∂μ at hNative
  apply congrArg (fun v : ℝ => -((1/2 : ℝ)*v))
  calc
    (∫ z, w z * (C z.2 * Φ (Y z)) ∂μ) = ∫ z, w z * S (Y z) ∂μ :=
      integral_congr_ae (.of_forall fun z => congrArg (fun r => w z*r) (he z))
    _ = rootNormalizer R * ∫ z, S (finiteProfileRootRecordV5 R G.level G.tree z) ∂rawLaw R G.level G.tree :=
      hNative.symm
    _ = _ := congrArg (fun v => rootNormalizer R*v) (integral_congr_ae (.of_forall hW))

end SKUpper.Route.MarkedHeat
