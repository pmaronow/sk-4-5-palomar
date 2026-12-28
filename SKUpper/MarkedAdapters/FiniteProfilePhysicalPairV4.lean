module
public import SKUpper.MarkedAdapters.FiniteProfileSplitLawV4
public import SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
import all SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon FiniteTerminalGenealogy FiniteCascadeGenealogy
open private observationLeafSpin_eq_eval from SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
open private fixedRowEdge_eq fixedRowEdge_markov from SKUpper.MarkedAdapters.NativeTerminalForkV3

theorem rowTestValue_eq_rootSpinIntegralV4 (D : Trial) {k : ℕ}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (G : OriginalTree k) (P : SourceTest D k) :
    rowTestValue D R G P = ∫ g, (∫ σ, finiteProfileLabeledTestV4 D G P σ ∂
      rowSpinKernel R G.level (fun j => rowFixedEdgeKernelV3 R (G.level (j+1)) (G.level j))
        G.tree (g,0)) ∂rowRoot R := by
  let m := (D.N-1)+2
  let q := G.level
  let E := fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)
  let Q := finiteProfileLabeledTestV4 D G P
  let X := fun w : Records (VectorBrownianSample m) (Configuration m) G.tree => Q (spins G.tree w)
  let K := rowRootRecordKernel R q E G.tree
  have hE (j : ℕ) : IsMarkovKernel (E j) := fixedRowEdge_markov R hR _ _ (G.schedule.1 (Nat.le_succ j))
  have hEp (j : ℕ) (z : RowEntrance m) : E j z = freshEdge R z.1 (q (j+1)) (q j) z.2 :=
    fixedRowEdge_eq R hR _ _ z
  have hX : Measurable X := (show Measurable P from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => (measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i))).comp (measurable_spins G.tree))
  have hQ : Measurable Q :=
    (show Measurable P from Measurable.of_discrete).comp (Measurable.of_eval fun i =>
      measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)))
  let := (normalizedRowLawsV3.1 m R hR).1
  let := rowRecordKernel_markov R q E hE G.tree
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  obtain ⟨C,hC⟩ := (Set.finite_range fun z => ‖P z‖).bddAbove
  have hi : Integrable (fun z => X z.2) (rowRoot R ⊗ₘ K) :=
    (integrable_const C).mono' (hX.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun z => hC ⟨_,rfl⟩)
  have hRaw : rowTestValue D R G P = ∫ g, (∫ w, X w ∂K g) ∂rowRoot R := by
    unfold rowTestValue
    simp_rw [observationLeafSpin_eq_eval G.tree]
    rw [rawLaw_eq_compProd R q E hE hEp]
    change (∫ w, X w.2 ∂rowRoot R ⊗ₘ K) = _
    exact Measure.integral_compProd hi
  rw [hRaw]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  change (∫ w, Q (spins G.tree w) ∂K g) = _
  rw [← integral_map (measurable_spins G.tree).aemeasurable hQ.aestronglyMeasurable]
  unfold K rowRootRecordKernel
  rw [Kernel.comap_apply, ← Kernel.map_apply _ (measurable_spins G.tree)]
  rfl

theorem independentPair_spinKernelV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a : Level) :
    let q := IndependentGenealogy.schedule a
    let E := fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)
    rowSpinKernel R q E IndependentGenealogy.tree =
      (rowTerminalFromV3 R a ×ₖ rowTerminalFromV3 R a) ∘ₖ rowFieldEndpointV3 R 0 a := by
  intro q E
  have he (j) : IsMarkovKernel (E j) := fixedRowEdge_markov R hr _ _
    ((independentPairTreeV4 a).schedule.1 (Nat.le_succ j))
  unfold IndependentGenealogy.tree
  rw [rowSpinKernel_advance R q E he, rowSpinKernel_fork R q E he,
    rowSpinKernel_advance R q E he, rowSpinKernel_leaf]
  rfl

theorem independentPair_root_splitLawV4 (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p k : ℕ) (hroot : q (p+k) = 0)
    (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) (P : SourceTest D 2) :
    rowTestValue D R (independentPairTreeV4 (q p)) P =
      ∫ g, (∫ σ, finiteProfileLabeledTestV4 D (independentPairTreeV4 (q p)) P σ ∂
        finiteStateCascadeSplitLaw (rowEnergy R g 0) (fun l => Paper.parisiCDF R.μ (q (l+1)))
          (fun l => rowGaussianInput R (q (l+1)) (q l)) p k (finiteProfileField 0)) ∂rowRoot R := by
  rw [rowTestValue_eq_rootSpinIntegralV4 D R hr]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  have h := finiteProfile_splitLawV4 R hr g q h0 hq p k hMass 0
  rw [hroot] at h
  have hK := congrArg (fun K : Kernel (RowEntrance ((D.N-1)+2))
    (Configuration ((D.N-1)+2) × Configuration ((D.N-1)+2)) => K (g,0))
    (independentPair_spinKernelV4 R hr (q p))
  exact congrArg (fun μ => ∫ σ, finiteProfileLabeledTestV4 D (independentPairTreeV4 (q p)) P σ ∂μ)
    (hK.trans h)

end SKUpper.Marked
