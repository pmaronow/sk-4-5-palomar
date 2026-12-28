module
public import SKUpper.MarkedAdapters.FiniteGaussianFlatNumeratorV4
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy SpinGlass.AT

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J] [Nonempty S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

def finiteGaussianFlatLogWeightV4 (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (p : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T) × TerminalSpins S T) : ℝ :=
  let z := finiteCascadeTreeReferenceRootFlatRecord L T B 0 p
  s * finiteStateGaussianTerminalCascade V a L d z.1 +
    finiteCascadeTreeLogDensity V a L T z.1 z.2

private theorem contDiffOn_gaussianLeft {X A B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [Fintype B] {n : ℕ} {W : Set X}
    {z : X → FiniteStateGaussianInput (A ⊕ B)} (hz : ContDiffOn ℝ n z W) :
    ContDiffOn ℝ n (fun x => finiteGaussianLeft (z x)) W :=
  (finiteGaussianLeft (I:=A) (J:=B)).contDiff.comp_contDiffOn hz

private theorem contDiffOn_gaussianRight {X A B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [Fintype B] {n : ℕ} {W : Set X}
    {z : X → FiniteStateGaussianInput (A ⊕ B)} (hz : ContDiffOn ℝ n z W) :
    ContDiffOn ℝ n (fun x => finiteGaussianRight (z x)) W :=
  (finiteGaussianRight (I:=A) (J:=B)).contDiff.comp_contDiffOn hz

private theorem contDiffOn_referenceLogDensityV4 {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : S → ℝ) (a : ℕ → ℝ) (U : Set ℝ) (W : Set X) (n : ℕ)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ n (fun t => L t j) U)
    (hF : ∀ j ≤ d, ContDiffOn ℝ n (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (θ : X → ℝ) (hθ : ContDiffOn ℝ n θ W) (ht : MapsTo θ W U)
    (H : X → FiniteStateField S) (hH : ContDiffOn ℝ n H W)
    (z : X → FiniteStateGaussianInput (GaussianCoordinateIndex I T))
    (hz : ContDiffOn ℝ n z W) (σ : TerminalSpins S T) :
    ContDiffOn ℝ n (fun x => finiteCascadeTreeLogDensity V a (L (θ x)) T (H x)
      (finiteCascadeTreeReferenceFlatRecord (L (θ x)) T (H x) (z x,σ))) W := by
  induction T generalizing H with
  | leaf =>
    change ContDiffOn ℝ n (fun x => H x σ + V σ - gtStateLogPartition V (H x)) W
    exact ((((EuclideanSpace.proj σ).contDiff.comp_contDiffOn hH).add contDiffOn_const)).sub
      ((contDiff_gtStateLogPartition V).of_le (by simp) |>.comp_contDiffOn hH)
  | @advance j T ih =>
    let Y := fun x => H x + L (θ x) j (finiteGaussianLeft (z x))
    have hY : ContDiffOn ℝ n Y W :=
      hH.add (((hL j (Nat.lt_succ_self j)).comp hθ ht).clm_apply
        (contDiffOn_gaussianLeft hz))
    have hU (k : ℕ) (hk : k ≤ j+1) (F : X → FiniteStateField S) (hFs : ContDiffOn ℝ n F W) :
        ContDiffOn ℝ n (fun x => finiteStateGaussianTerminalCascade V a (L (θ x)) k (F x)) W :=
      (hF k hk).comp (hθ.prodMk hFs) (fun x hx => ⟨ht hx,mem_univ _⟩)
    have hRec := ih (fun i hi => hL i (hi.trans (Nat.lt_succ_self j)))
      (fun i hi => hF i (hi.trans (Nat.le_succ j))) Y hY
      (fun x => finiteGaussianRight (z x)) (contDiffOn_gaussianRight hz) σ
    exact (contDiffOn_const.mul ((hU j (Nat.le_succ j) Y hY).sub (hU (j+1) le_rfl H hH))).add hRec
  | fork T U ihT ihU =>
    exact (ihT hL hF H hH (fun x => finiteGaussianLeft (z x))
      (contDiffOn_gaussianLeft hz) σ.1).add
      (ihU hL hF H hH (fun x => finiteGaussianRight (z x))
        (contDiffOn_gaussianRight hz) σ.2)

theorem contDiffOn_finiteGaussianFlatLogWeightV4 (V : S → ℝ) (a : ℕ → ℝ) (U : Set ℝ)
    (n : ℕ) (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : ℝ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (hL : ∀ j < d, ContDiffOn ℝ n (fun t => L t j) U)
    (hB : ContDiffOn ℝ n B U)
    (hF : ∀ j ≤ d, ContDiffOn ℝ n (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (σ : TerminalSpins S T) :
    ContDiffOn ℝ n (fun p : ℝ × FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T) =>
      finiteGaussianFlatLogWeightV4 V a (L p.1) s T (B p.1) (p.2,σ)) (U ×ˢ univ) := by
  let X := ℝ × FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)
  let W : Set X := U ×ˢ univ
  let H := fun p : X => B p.1 (finiteGaussianLeft p.2)
  have hθ : MapsTo (Prod.fst : X → ℝ) W U := fun _ hp => hp.1
  have hH : ContDiffOn ℝ n H W :=
    (hB.comp contDiffOn_fst hθ).clm_apply (contDiffOn_gaussianLeft contDiffOn_snd)
  have hRoot : ContDiffOn ℝ n
      (fun p : X => finiteStateGaussianTerminalCascade V a (L p.1) d (H p)) W :=
    (hF d le_rfl).comp (contDiffOn_fst.prodMk hH) (fun _ hp => ⟨hp.1,mem_univ _⟩)
  have hSub := contDiffOn_referenceLogDensityV4 V a U W n L T hL hF Prod.fst
    contDiffOn_fst hθ H hH (fun p : X => finiteGaussianRight p.2)
    (contDiffOn_gaussianRight contDiffOn_snd) σ
  simpa only [finiteGaussianFlatLogWeightV4, finiteCascadeTreeReferenceRootFlatRecord,zero_add] using
    (contDiffOn_const.mul hRoot).add hSub

end SKUpper.Marked
