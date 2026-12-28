module
public import SKUpper.MarkedAdapters.FiniteProfileAtomContinuityV4
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
public import SKUpper.MarkedAdapters.ClockRoundedRankLawV5
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory QuantitativePaper FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.ClockRetained

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem continuous_roundedClockValueV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (Y : RawTreeTest D) :
    Continuous (fun x => roundedValue (clock.row D ζ color x) M j Y) := by
  obtain ⟨G,hMeet,hSupport⟩ := retainedProfile_supportingTreeV3 M Y.history.original j
  let R := fun x => M.row (clock.row D ζ color x) j
  let V := rowEnergy (R 0) 0 0
  let a := fun i => Paper.parisiCDF (R 0).μ (G.level (i+1))
  let L := fun x i => rowGaussianInput (R x) (G.level (i+1)) (G.level i)
  let B := rowBondGaussianInput (R 0)
  let Z := fun x => rootNormalizer (R x)
  have ha (i : ℕ) : 0 ≤ a i := Paper.parisiCDF_nonneg _ _
  have hR (x : ℝ) : AdmissibleRow (R x) := admissible_rounded _
    (clock.admissible D K tag domain ζ color x) M j
  have hL (i : ℕ) : Continuous (fun x => L x i) :=
    continuous_sourceAxisFieldGaussianMapV4 D ζ color (G.level (i+1)) (G.level i)
  let N (P : SourceTest D Y.arity) := fun x =>
    finiteGaussianSpinNumeratorV4 V a (L x) (R 0).s G.tree B (finiteProfileLabeledTestV4 D G P)
  have hNum (P : SourceTest D Y.arity) : Continuous (N P) := by
    let Q := finiteProfileLabeledTestV4 D G P
    have hP : Measurable P := Measurable.of_discrete
    have hQ : Measurable Q := hP.comp (Measurable.of_eval fun i =>
      FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)))
    obtain ⟨C,hC⟩ := (Set.finite_range fun σ => |P σ|).bddAbove
    have hC0 : 0 ≤ C := (abs_nonneg (P fun _ _ => false)).trans (hC ⟨_,rfl⟩)
    exact continuous_finiteGaussianSpinNumeratorFamilyV4 V a ha L hL (R 0).s G.tree
      (fun _ => B) continuous_const Q hQ C hC0 (fun σ => hC ⟨_,rfl⟩)
  have hEq (P : SourceTest D Y.arity) (x : ℝ) :
      Z x * rowTestValue D (R x) G P = N P x := by
    have hm (i : ℕ) (hi : i < G.depth) :
        ((R x).μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
      roundedProfile_zero_openCellV3 M (clock.row D ζ color x) j _ _ (hSupport i hi)
    exact rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D (R x) (hR x) G P hm
  have hMass (x : ℝ) : rowTestValue D (R x) G (fun _ => 1) = 1 := by
    let _ : IsProbabilityMeasure (rawLaw (R x) G.level G.tree) :=
      (normalizedRowLawsV3.1 _ _ (hR x)).2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    simp [rowTestValue]
  have hz (x : ℝ) : Z x ≠ 0 := (normalizedRowLawsV3.1 _ _ (hR x)).2.2.2.2.2.2.1.ne'
  have hZ : Continuous Z := (hNum (fun _ => 1)).congr fun x => by
    rw [← hEq, hMass, mul_one]
  apply ((hNum Y.test).div hZ hz).congr
  intro x
  change N Y.test x / Z x = rowTestValue D (R x) (M.tree Y.history.original j) Y.test
  rw [← hEq, mul_comm, mul_div_cancel_right₀ _ (hz x)]
  exact rowTestValue_eq_of_labelled_meetsV4 D (R x) (hR x) _ _ Y.test hMeet

end SKUpper.Marked.ClockRetained
