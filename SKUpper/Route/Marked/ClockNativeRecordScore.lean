module
public import SKUpper.Route.Marked.ClockFlatRecordTransport
public import SKUpper.MarkedAdapters.NativeCanonicalFutureArmV4
public import FourPapersCommon.FiniteCascadeVertexCharges
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped Classical

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def clockRecordCofactor (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) (Q : ℕ → ℝ)
    (spin : ObservationLeaf T → ℝ) (mean : FiniteCascadeRecordVertex T → ℝ)
    (pair : FiniteCascadeRecordVertex T → ℕ → ℝ) : ℝ :=
  let leaves := observationLeaves T
  let charges := finiteCascadeVertexCharges a s T
  let v : Fin leaves.length ⊕ Fin charges.length → FiniteCascadeRecordVertex T := Sum.elim
    (fun p => observationLeafVertex T leaves[p.val]) (fun p => charges[p.val].2)
  let f : Fin leaves.length ⊕ Fin charges.length → ℝ := Sum.elim
    (fun p => spin leaves[p.val]) (fun p => -charges[p.val].1 * mean charges[p.val].2)
  let future (w : FiniteCascadeRecordVertex T) := ∑ p ∈ Finset.range w.depth,
    (a p-a (p+1)) * pair w p * (Q (p+1)-Q d)
  let contact (w : FiniteCascadeRecordVertex T) := (Q w.depth-Q d) * a w.depth * (mean w)^2
  (∑ p : Fin leaves.length ⊕ Fin charges.length, ∑ l : Fin leaves.length ⊕ Fin charges.length,
    f p * f l * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) -
    (charges.map (fun w => w.1*(Q 0-Q d-future w.2-contact w.2))).sum

private theorem clockRecordCofactor_congr (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (Q : ℕ → ℝ) {S S' : ObservationLeaf T → ℝ} {M M' : FiniteCascadeRecordVertex T → ℝ}
    {F F' : FiniteCascadeRecordVertex T → ℕ → ℝ} (hS : ∀ i, S i = S' i) (hM : ∀ v, M v = M' v)
    (hF : ∀ v p, p < v.depth → F v p = F' v p) :
    clockRecordCofactor a s T Q S M F = clockRecordCofactor a s T Q S' M' F' := by
  have he (v : FiniteCascadeRecordVertex T) :
      (∑ p ∈ Finset.range v.depth, (a p-a (p+1)) * F v p * (Q (p+1)-Q d)) =
        ∑ p ∈ Finset.range v.depth, (a p-a (p+1)) * F' v p * (Q (p+1)-Q d) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hF v p (Finset.mem_range.mp hp)]
  simp only [clockRecordCofactor,hS,hM,he]

def clockFiniteRecordCofactor {S I : Type} [Fintype S] [Fintype I] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (K : FiniteStateField S) (Q : ℕ → ℝ)
    (z : FiniteStateField S × Records (FiniteStateField S) S T) : ℝ :=
  clockRecordCofactor a s T Q (fun i => K (observationLeafSpin T i z.2))
    (fun v => fderiv ℝ (finiteStateGaussianTerminalCascade V a L v.depth) (v.field z.1 z.2) K)
    (fun v p => finiteStateCascadePairMoment V a L (p+1) (v.depth-(p+1)) (v.field z.1 z.2) K K)

def clockNativeRecordCofactor {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (K : FiniteStateField (Configuration m)) (Q : ℕ → ℝ) (z : RawSample m T) : ℝ :=
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let x := fun v => (nativeGraftEntranceV4 R q v z).2
  clockRecordCofactor a R.s T Q (fun i => K (observationLeafSpin T i z.2))
    (fun v => sourceConditionalMean R z.1 (q v.depth) (x v) (fun σ => K σ))
    (fun v p => sourceFutureSquare R z.1 (q v.depth) (q (p+1)) (x v) (fun σ => K σ))

theorem clockFiniteRecordCofactor_eq_native {m d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField (Configuration m))
    (hCov : ∀ j σ τ, finiteStateSpectralCovariance (rowGaussianInput R (q (j+1)) (q j)) σ τ =
      finiteStateSpectralCovariance (L j) σ τ)
    (K : FiniteStateField (Configuration m)) (Q : ℕ → ℝ) (z : RawSample m T) :
    clockFiniteRecordCofactor (rowEnergy R 0 0) (fun j => Paper.parisiCDF R.μ (q (j+1))) R.s T L K Q
      (finiteProfileRootRecordV5 R q T z) = clockNativeRecordCofactor R q T K Q z := by
  unfold clockFiniteRecordCofactor clockNativeRecordCofactor
  apply clockRecordCofactor_congr
  · intro i
    rw [finiteProfileRootRecord_spinV5]
  · intro v
    rw [finiteProfileRootRecord_vertexV5]
    exact finiteProfile_conditionalMean_of_covarianceV5 R hR q h0 hq v.depth
      (fun i hi => hMass i (hi.trans_le v.depth_le)) L hCov z.1 (nativeGraftEntranceV4 R q v z).2 K
  · intro v p hp
    rw [finiteProfileRootRecord_vertexV5]
    have he : p+1+(v.depth-(p+1)) = v.depth := by omega
    have hx (i : ℕ) (hi : i < p+1+(v.depth-(p+1))) :
        (R.μ : Measure Level) (Ioo (q (i+1)) (q i)) = 0 := hMass i ((hi.trans_eq he).trans_le v.depth_le)
    have h := finiteProfile_conditionalPairMoment_of_covarianceV5 R hR q h0 hq (p+1) (v.depth-(p+1))
      hx L hCov z.1 (nativeGraftEntranceV4 R q v z).2 K K
    rw [he] at h
    exact h.trans (nativeFuturePairKernelV4_integral R hR z.1 (q v.depth) (q (p+1))
      (hq (by omega)) (nativeGraftEntranceV4 R q v z).2 (fun σ => K σ))

end SKUpper.Route.MarkedHeat
