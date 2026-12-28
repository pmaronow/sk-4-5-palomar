module
public import SKUpper.MarkedAdapters.FiniteGaussianSpinFamilySmoothV4
public import SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff Classical

set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

theorem finiteProfileGaussianSignedAtom_smoothV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) :
    ∃ r > 1, ContDiffOn ℝ 2 (finiteProfileGaussianSignedAtomV4 D H G ζ color j σ) (Ioo (-r) r) := by
  let M := sourceMesh H.original
  let R := M.row (twoProbeRow D (sourceAxis ζ color 0)) j
  let V := rowEnergy R 0 0
  let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
  let L := fun t i => sourceSignedFieldMapV4 D ζ color (G.level (i+1)) (G.level i) t
  let B := fun (t : ℝ) => rowBondGaussianInput R + t • sourceIncidentGaussianDirectionV4 D ζ color
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  have hA : AdmissibleRow R := SKUpper.admissible_rounded _
    ((physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 (sourceAxis ζ color 0)) M j
  have ha (i : ℕ) : 0 < a i := hA.1.1.trans_le
    (scalarFloor_cdf_lower hA.2.1 (G.level (i+1)).property.1)
  have hP : Measurable P :=
    (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
      (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy
        (genealogySpinAddress G.tree (G.labels i)))
  have hPayoff (τ : FiniteCascadeGenealogy.Samples (SourceSpin D) G.tree.asGenealogy) : |P τ| ≤ 1 := by
    unfold P finiteProfileLabeledTestV4 sourceSpinAtomV4
    split <;> simp
  obtain ⟨R₁,hR₁,hF⟩ := finiteSignedCascade_exponentialSmoothV4 D K tag dom ζ color G V a ha
  obtain ⟨R₂,hR₂,hL⟩ := finiteProfileSignedFieldMaps_smoothV4 D K tag dom ζ color G
  let R₀ := min R₁ R₂
  let U := Ioo (-R₀) R₀
  let r := (1+R₀)/2
  have hMin : 1 < R₀ := lt_min hR₁ hR₂
  have hr : 1 < r := by dsimp [r]; linarith
  have hlt : r < R₀ := by dsimp [r]; linarith
  have hC : Icc (-r) r ⊆ U := fun t ht => ⟨by linarith [ht.1],lt_of_le_of_lt ht.2 hlt⟩
  have hU₁ : U ⊆ Ioo (-R₁) R₁ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hU₂ : U ⊆ Ioo (-R₂) R₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hL' (i : ℕ) (hi : i < G.depth) : ContDiffOn ℝ ∞ (fun t => L t i) U :=
    (hL i hi).mono hU₂
  have hF' (i : ℕ) (hi : i ≤ G.depth) : ExponentialSmoothOn (fun p : ℝ × FiniteStateField (SourceSpin D) =>
      finiteStateGaussianTerminalCascade V a (L p.1) i p.2) (U ×ˢ univ) := by
    have h := hF i hi
    refine ⟨fun p hp => h.smooth p ⟨hU₁ hp.1,mem_univ _⟩,?_⟩
    intro n
    obtain ⟨C,S,hC,hS,hb⟩ := h.bound n
    exact ⟨C,S,hC,hS,fun p hp => hb p ⟨hU₁ hp.1,mem_univ _⟩⟩
  have hB : ContDiffOn ℝ ∞ B U := contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
  exact ⟨r,hr,contDiffOn_finiteGaussianSpinNumeratorV4 V a (fun i => (ha i).le) L isOpen_Ioo
    (-r) r hC R.s G.tree hL' hF' B hB P hP 1 zero_le_one hPayoff⟩

private theorem finiteProfileGaussianAtom_regularV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) :
    let f := finiteProfileGaussianAtomV4 D H G ζ color j σ
    DifferentiableOn ℝ f (Ioo 0 1) ∧ ContinuousOn f (Icc 0 1) ∧
      ∃ slope : ℝ → ℝ, ContinuousOn slope (Icc 0 1) ∧ EqOn slope (deriv f) (Ioo 0 1) := by
  obtain ⟨r,hr,hs⟩ := finiteProfileGaussianSignedAtom_smoothV5 D K tag dom H G ζ color j σ
  exact finiteProfileGaussianAtom_of_signedC2V4 D H G ζ color j σ r hr hs

theorem finiteProfileGaussianAtomInteriorV5 : FiniteProfileGaussianAtomInteriorV4 := by
  intro D K tag dom k H hk G ζ color j hj σ
  exact (finiteProfileGaussianAtom_regularV5 D K tag dom H G ζ color j σ).1

theorem finiteProfileGaussianAtomBoundaryV5 : FiniteProfileGaussianAtomBoundaryV4 := by
  intro D K tag dom k H hk G ζ color j hj σ
  exact (finiteProfileGaussianAtom_regularV5 D K tag dom H G ζ color j σ).2

theorem finiteProfileRegularityV5 : FiniteProfileRegularityV3 :=
  finiteProfileRegularityV4_of_gaussianAtoms finiteProfileGaussianAtomInteriorV5 finiteProfileGaussianAtomBoundaryV5

end SKUpper.Marked
