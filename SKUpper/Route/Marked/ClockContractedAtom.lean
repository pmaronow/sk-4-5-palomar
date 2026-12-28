module
public import SKUpper.Route.Marked.ClockProductCancellation
public import SKUpper.Route.Marked.FiniteSourceGaussianHeat
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained QuantitativePaper SpinGlass.AT
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route.MarkedHeat

open private extendedMean_monotone_here sourceDomain_posTime from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def clockContractedRecordScore {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (σ : TerminalSpins S T)
    (t : ℝ) (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (I ⊕ I) T))
    (i : I) (K : FiniteStateField S) (Q : ℕ → ℝ) : ℝ := by
  classical
  let G := fun p => finiteStateClockRankOne i K (Q p-Q (p+1))
  let L := fun w p => finiteStateGaussianSumMap (A p) (Real.sqrt w • G p)
  let A' := fun p => finiteStateGaussianSumMap (A p) (G p)
  let ℓ := clockWholeProductLog V a s T L A' B σ
  let U := finiteStateGaussianTerminalCascade V a (L t)
  let leaves := observationLeaves T
  let charges := finiteCascadeVertexCharges a s T
  let X := Fin leaves.length ⊕ Fin charges.length
  let v : X → FiniteCascadeRecordVertex T := Sum.elim
    (fun p => observationLeafVertex T leaves[p.val]) (fun p => charges[p.val].2)
  let H := fun w => frozenVertexCLM A' B w z
  let f : X → ℝ := Sum.elim (fun p => K (observationLeafTerminalSpin T leaves[p.val] σ))
    (fun p => -charges[p.val].1 * fderiv ℝ (U charges[p.val].2.depth) (H charges[p.val].2) K)
  let future (w : FiniteCascadeRecordVertex T) := ∑ p ∈ Finset.range w.depth,
    (a p-a (p+1)) * finiteStateCascadePairMoment V a (L t) (p+1) (w.depth-(p+1)) (H w) K K *
      (Q (p+1)-Q d)
  let contact (w : FiniteCascadeRecordVertex T) :=
    (Q w.depth-Q d) * a w.depth * (fderiv ℝ (U w.depth) (H w) K)^2
  exact Real.exp (ℓ (t,z)) * (1/2 : ℝ) *
    ((∑ p : Fin leaves.length ⊕ Fin charges.length, ∑ l : Fin leaves.length ⊕ Fin charges.length,
      f p * f l * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) -
    (charges.map (fun w => w.1*(Q 0-Q d-future w.2-contact w.2))).sum)

theorem clockSplitProductTrace_eq_contracted {S J : Type} {m : ℕ}
    [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hTop : a 0 = 1) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (A : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ)
    (i : Fin m) (K : FiniteStateField S) (hK : ∀ σ, K σ * K σ = 1)
    (Q : ℕ → ℝ) (hQ : Antitone Q) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    let G := fun p => finiteStateClockRankOne i K (Q p-Q (p+1))
    let L := fun w p => finiteStateGaussianSumMap (A p) (Real.sqrt w • G p)
    let A' := fun p => finiteStateGaussianSumMap (A p) (G p)
    let c : Fin m ⊕ Fin m → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let mask := clockReferenceMask (J:=J) T c
    clockWholeProductTrace T V a s L A' B c P t =
      ∑ σ : TerminalSpins S T, P (terminalSamplesV4 T σ) *
        ∫ z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (Fin m ⊕ Fin m) T),
          clockContractedRecordScore V a s T A B σ t (gaussianSelectedScale mask t z) i K Q
          ∂stdGaussian (FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (Fin m ⊕ Fin m) T)) := by
  classical
  intro G L A' c mask
  let Δ := fun p => Real.sqrt (Q p-Q (p+1))
  have hΔ (p : ℕ) : (Δ p)^2 = Q p-Q (p+1) := Real.sq_sqrt (sub_nonneg.mpr (hQ (Nat.le_succ p)))
  have hCov (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (p : ℕ) (σ τ : S) :
      finiteStateSpectralCovariance (L u p) σ τ = finiteStateSpectralCovariance (L 0 p) σ τ + u *
        finiteStateSpectralCovariance (finiteStateClockRankOne (Sum.inr i : Fin m ⊕ Fin m) K (Q p-Q (p+1))) σ τ :=
    clockSplit_spectralCovariance A i K Q u hu.1 p σ τ
  unfold clockWholeProductTrace
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  let y := gaussianSelectedScale mask t z
  have hLog := clockSplit_log_differentiable V a ha s T A B σ y i K Q ht
  exact clockWholeProductTrace_cancelPotentials V a (fun i => (ha i).le) hTop s T L A B σ t ht y i K hK
    Q Δ hQ hΔ hCov hLog

def finiteContractedClockAtom (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ) : ℝ := by
  classical
  let M := sourceMesh H.original
  let R := M.row (compensatingOnlyRow D ζ color 1) j
  let a := fun p => Paper.parisiCDF R.μ (G.level (p+1))
  let A := fun p => rowGaussianInput R (G.level (p+1)) (G.level p)
  let Q := fun p => incidentVariance D * extendedMean D (G.level p)
  let t := 1-x
  let i := probeSite D color
  let K := finiteClockSiteFeature i
  let B := rowBondGaussianInput R
  let V := rowEnergy R 0 0
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  let m := (D.N-1)+2
  let mask := clockReferenceMask (J:=Edge m) G.tree
    (Sum.elim (fun _ : Fin m => false) (fun _ : Fin m => true))
  exact -(∑ τ : TerminalSpins (SourceSpin D) G.tree, P (terminalSamplesV4 G.tree τ) *
    ∫ z : FiniteStateGaussianInput (Edge ((D.N-1)+2) ⊕
        GaussianCoordinateIndex (Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) G.tree),
      clockContractedRecordScore V a R.s G.tree A B τ t (gaussianSelectedScale mask t z) i K Q
      ∂stdGaussian (FiniteStateGaussianInput (Edge ((D.N-1)+2) ⊕
        GaussianCoordinateIndex (Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) G.tree)))

theorem finiteClockAtomTrace_eq_contracted (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (hTop : G.level 1 = 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    finiteClockAtomTrace D H G ζ color σ j x = finiteContractedClockAtom D H G ζ color σ j x := by
  classical
  let M := sourceMesh H.original
  let R := M.row (compensatingOnlyRow D ζ color 1) j
  let a := fun p => Paper.parisiCDF R.μ (G.level (p+1))
  let A := fun p => rowGaussianInput R (G.level (p+1)) (G.level p)
  let Q := fun p => incidentVariance D * extendedMean D (G.level p)
  let i := probeSite D color
  let F := finiteClockSiteFeature i
  have hr : AdmissibleRow R := admissible_rounded _
    (PartialVarianceDirection.clock.admissible D K tag domain ζ color 1) M j
  have ha (p : ℕ) : 0 < a p := hr.1.1.trans_le
    (scalarFloor_cdf_lower hr.2.1 (G.level (p+1)).property.1)
  have h₀ : a 0 = 1 := by
    dsimp only [a,Nat.zero_add]
    rw [hTop]
    exact Paper.parisiCDF_eq_one_of_one_le _ le_rfl
  have hF (σ : SourceSpin D) : F σ * F σ = 1 := by
    change Paper.spinSign (σ i)*Paper.spinSign (σ i) = 1
    rw [← pow_two,Paper.spinSign_sq]
  have hQ : Antitone Q := fun _ _ h => mul_le_mul_of_nonneg_left
    (extendedMean_monotone_here D (sourceDomain_posTime domain) (G.schedule.1 h)) (incidentVariance_nonneg D)
  have ht : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := congrArg Neg.neg (clockSplitProductTrace_eq_contracted (rowEnergy R 0 0) a ha h₀ R.s G.tree A
    (rowBondGaussianInput R) (finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)) i F hF Q hQ (1-x) ht)
  have hGain (p : ℕ) : Q p-Q (p+1) = incidentVariance D *
      (extendedMean D (G.level p)-extendedMean D (G.level (p+1))) := by
    dsimp only [Q]
    ring
  simpa only [finiteClockAtomTrace,finiteContractedClockAtom,hGain,R,M,a,A,i,F] using h

end SKUpper.Route.MarkedHeat
