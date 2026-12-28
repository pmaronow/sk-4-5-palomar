module
public import SKUpper.Route.Marked.ClockProductVertexJets
import all SKUpper.Route.Marked.ClockProductVertexJets
import all SKUpper.Route.Marked.ClockWholeProductHeat
import all SKUpper.MarkedAdapters.FiniteCumulativeClock
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped ContDiff Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route.MarkedHeat

open private list_map_sum_fin from SKUpper.Route.Marked.ClockProductVertexJets
open private expSmooth_movingCascade clockWholeProductDensity_expSmooth from SKUpper.Route.Marked.ClockWholeProductHeat
open private covariance_smul from SKUpper.MarkedAdapters.FiniteCumulativeClock

private theorem contDiff_listSum {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xs : List A) (f : A → E → ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a)) :
    ContDiff ℝ 2 (fun z => (xs.map (fun a => f a z)).sum) := by
  induction xs with
  | nil => exact contDiff_const
  | cons a xs ih => exact (hf a).add ih

theorem clockWholeProductTrace_cancelPotentials {S I J : Type}
    [Fintype S] [Fintype I] [Fintype J] [Nonempty S] [DecidableEq I] [DecidableEq J]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hTop : a 0 = 1) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput (I ⊕ I) →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (σ : TerminalSpins S T) (t : ℝ) (ht : t ∈ Ioo 0 1)
    (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (I ⊕ I) T))
    (i : I) (K : FiniteStateField S) (hK : ∀ σ, K σ * K σ = 1)
    (Q Δ : ℕ → ℝ) (hQ : Antitone Q) (hΔ : ∀ p, (Δ p)^2 = Q p-Q (p+1))
    (hCov : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p σ τ, finiteStateSpectralCovariance (L t p) σ τ =
      finiteStateSpectralCovariance (L 0 p) σ τ + t *
        finiteStateSpectralCovariance (finiteStateClockRankOne (Sum.inr i : I ⊕ I) K (Q p-Q (p+1))) σ τ)
    (hLog : DifferentiableAt ℝ (clockWholeProductLog V a s T L
      (fun p => finiteStateGaussianSumMap (A p) ((Δ p) • (EuclideanSpace.proj i).smulRight K)) B σ) (t,z)) :
    let c : I ⊕ I → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let mask := clockReferenceMask (J:=J) T c
    let A' := fun p => finiteStateGaussianSumMap (A p) ((Δ p) • (EuclideanSpace.proj i).smulRight K)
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
    let contact (w : FiniteCascadeRecordVertex T) := (Q w.depth-Q d) * a w.depth * (fderiv ℝ (U w.depth) (H w) K)^2
    fderiv ℝ (fun p => Real.exp (ℓ p)) (t,z) (1,0) + (1/2 : ℝ) *
      ∑ e : J ⊕ GaussianCoordinateIndex (I ⊕ I) T, (if mask e then
        fderiv ℝ (fderiv ℝ (fun y => Real.exp (ℓ (t,y)))) z (EuclideanSpace.basisFun _ ℝ e)
          (EuclideanSpace.basisFun _ ℝ e) else 0) =
    Real.exp (ℓ (t,z)) * (1/2 : ℝ) *
      ((∑ p : Fin leaves.length ⊕ Fin charges.length, ∑ l : Fin leaves.length ⊕ Fin charges.length,
        f p * f l * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) -
      (charges.map (fun w => w.1*(Q 0-Q d-future w.2-contact w.2))).sum) := by
  classical
  intro c mask A' ℓ U leaves charges X v H f future contact
  let S₂ := fun (w : FiniteCascadeRecordVertex T) => fderiv ℝ (fderiv ℝ (U w.depth)) (H w) K K
  let W := fun w => (Q 0-Q d-future w-contact w-(Q w.depth-Q d)*S₂ w)/2
  have hW (w : FiniteCascadeRecordVertex T) :
      HasDerivAt (fun x => finiteStateGaussianTerminalCascade V a (L x) w.depth (H w)) (W w) t :=
    finiteClockPotentialTraceCancellationV5 V a ha hTop (L 0) L (Sum.inr i : I ⊕ I) (H w) K hK Q hQ hCov w.depth t ht (Q d)
  have htime := clockWholeProductLog_timeJet V a s T L A' B σ t z W hW hLog
  have hspace := clockWholeProductSpatialTrace V a ha s T L A B σ t z i K Q Δ hΔ
  have hLsp : ContDiff ℝ 2 (fun z => ℓ (t,z)) := by
    unfold ℓ clockWholeProductLog
    apply ContDiff.sub
    · apply contDiff_listSum
      intro i
      apply ContDiff.add _ contDiff_const
      exact (EuclideanSpace.proj (observationLeafTerminalSpin T i σ)).contDiff.comp
        (frozenVertexCLM A' B (observationLeafVertex T i)).contDiff
    · apply contDiff_listSum
      intro c
      exact contDiff_const.mul ((contDiff_two_finiteStateGaussianTerminalCascade V a ha (L t) c.2.depth).comp
        (frozenVertexCLM A' B c.2).contDiff)
  rw [clockSelectedDensityTrace_eq_logTrace mask ℓ t z hLog hLsp, htime]
  rw [show (∑ e : J ⊕ GaussianCoordinateIndex (I ⊕ I) T, (if mask e then
      (fderiv ℝ (fun y => ℓ (t,y)) z (EuclideanSpace.basisFun _ ℝ e))^2 +
      fderiv ℝ (fderiv ℝ (fun y => ℓ (t,y))) z (EuclideanSpace.basisFun _ ℝ e)
        (EuclideanSpace.basisFun _ ℝ e) else 0)) = _ from hspace]
  let B₁ := (charges.map (fun w => w.1*W w.2)).sum
  let B₂ := (charges.map (fun w => w.1*S₂ w.2*(Q w.2.depth-Q d))).sum
  have hc (p : Fin charges.length) :
      charges[p.val].1*(Q 0-Q d-future charges[p.val].2-contact charges[p.val].2) =
      2*(charges[p.val].1*W charges[p.val].2) +
        charges[p.val].1*S₂ charges[p.val].2*(Q charges[p.val].2.depth-Q d) := by
    dsimp [W]
    ring
  have hcharge : (charges.map (fun w => w.1*(Q 0-Q d-future w.2-contact w.2))).sum = 2*B₁+B₂ := by
    dsimp [B₁,B₂]
    simp only [list_map_sum_fin]
    simp_rw [hc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hcharge]
  change _ * (-B₁ + 1/2 * (_-B₂)) = _ * (1/2:ℝ) * (_ - (2*B₁+B₂))
  ring

private theorem right_clockColumn {S I : Type} [Fintype S] [Fintype I]
    (i : I) (K : FiniteStateField S) (q : ℝ) :
    finiteStateClockRankOne (Sum.inr i : I ⊕ I) K q =
      finiteStateGaussianSumMap (0 : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
        (finiteStateClockRankOne i K q) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [finiteStateClockRankOne,finiteStateGaussianSumMap_apply,zero_apply,zero_add,
    smul_apply,ContinuousLinearMap.smulRight_apply]
  all_goals rfl

theorem clockSplit_log_differentiable {S J : Type} [Fintype S] [Fintype J] {m : ℕ}
    [Nonempty S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (A : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (σ : TerminalSpins S T) (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (Fin m ⊕ Fin m) T))
    (i : Fin m) (K : FiniteStateField S) (Q : ℕ → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let G := fun p => finiteStateClockRankOne i K (Q p-Q (p+1))
    let L := fun w p => finiteStateGaussianSumMap (A p) (Real.sqrt w • G p)
    let A' := fun p => finiteStateGaussianSumMap (A p) (G p)
    DifferentiableAt ℝ (clockWholeProductLog V a s T L A' B σ) (t,z) := by
  intro G L A'

  classical
  obtain ⟨l,u,hl,hmid,hu,hF⟩ := expSmooth_movingCascade V a ha A G d ht
  have hD := (clockWholeProductDensity_expSmooth V a (fun i => (ha i).le) s T L A' B σ l u hl.le hu.le hF).smooth
    (t,z) ⟨hmid,mem_univ _⟩
  simpa only [Real.log_exp] using (hD.differentiableAt (by simp)).log (Real.exp_ne_zero _)

theorem clockSplit_spectralCovariance {S I : Type} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (i : I) (K : FiniteStateField S) (Q : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (p : ℕ) (σ τ : S) :
    let G := fun p => finiteStateClockRankOne i K (Q p-Q (p+1))
    let L := fun x p => finiteStateGaussianSumMap (A p) (Real.sqrt x • G p)
    finiteStateSpectralCovariance (L t p) σ τ = finiteStateSpectralCovariance (L 0 p) σ τ + t *
      finiteStateSpectralCovariance (finiteStateClockRankOne (Sum.inr i : I ⊕ I) K (Q p-Q (p+1))) σ τ := by
  intro G L
  have hz : finiteStateSpectralCovariance (0 : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) σ τ = 0 := by
    simp [finiteStateSpectralCovariance]
  simp only [L,finiteStateSpectralCovariance_sumMap,Real.sqrt_zero,hz,
    covariance_smul,Real.sq_sqrt ht,right_clockColumn,zero_add,G]
  ring

end SKUpper.Route.MarkedHeat
