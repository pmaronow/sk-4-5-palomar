module
public import SKUpper.Route.Marked.HeatBasis
public import SKUpper.Route.Marked.FiniteAxisValues
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.MarkedAdapters.ClockRetainedScoresV5
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.SourceConstruction
open MeasureTheory Set Filter
open scoped Topology BigOperators
open private roundedGraftTestValue abs_roundedGraftTestValue_le from
  SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private continuous_bounded_integral from SKUpper.MarkedAdapters.ClockRetainedScoresV5

namespace SKUpper.Route.MarkedHeat

@[expose] public def finiteAxisScore (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2)
    (P : SourceTest D k) (j : ℕ) (x : ℝ) : ℝ :=
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
    roundedWithinEvaluation D A η color P M j)

public theorem continuousOn_finiteAxisScore (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) (j : ℕ) :
    ContinuousOn (finiteAxisScore D (source k H) ζ color P j) (Icc 0 1) := by
  classical
  let A := source k H
  let M := sourceMesh H.original
  let η := fun x : Level => sourceAxis ζ color (x : ℝ)
  let F := fun x : Level => roundedWithinTerms D A (η x) color P M j
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := SKUpper.Marked.freeRanks_finite D
  have sec (x : Level) := roundedRankSectionsV4 D K tag dom source realized k H hk (η x) color P j
  obtain ⟨C,hC⟩ := (Set.finite_range fun σ => |P σ|).bddAbove
  have hC0 : 0 ≤ C := (abs_nonneg (P fun _ _ => false)).trans (hC ⟨_,rfl⟩)
  have hb (B : AddressedAppend H) (x : Level) :
      ‖roundedGraftTestValue D B (η x) color P M j‖ ≤ C * 2 := by
    rw [Real.norm_eq_abs]
    exact abs_roundedGraftTestValue_le D B (η x) color P M j
      ((physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 _) C hC0 (fun σ => hC ⟨_,rfl⟩)
  have hc (B : AddressedAppend H) :
      Continuous (fun x : Level => roundedGraftTestValue D B (η x) color P M j) :=
    ((continuous_finiteAxisValues D K tag dom ζ color M j B.after.original _).2).comp continuous_subtype_val
  have old : Continuous (fun x : Level =>
      ∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else (F x).oldPair i l) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro l _
    by_cases h : i = l
    · simp only [h,ite_true]
      exact continuous_const
    · simpa only [F,roundedWithinTerms,ite_eq_right h,dite_eq_left h] using hc (A.oldPair i l h)
  have fresh : Continuous (fun x : Level => ∑ i : Fin k, ∫ a, (F x).oldFresh i a ∂ω) :=
    continuous_finsetSum _ fun i _ => continuous_bounded_integral (C*2)
      (fun x => (sec x).1 i) (fun x a => hb (A.oldFresh i a) x) (fun a => hc (A.oldFresh i a))
  have sep : Continuous (fun x : Level => ∫ p, (F x).separate p.1 p.2 ∂ω.prod ω) :=
    continuous_bounded_integral (C*2) (fun x => (sec x).2.1)
      (fun x p => hb (A.separate p.1 p.2) x) (fun p => hc (A.separate p.1 p.2))
  have same : Continuous (fun x : Level => ∫ a, (F x).same a ∂ω) := by
    apply continuous_bounded_integral (C*2) (fun x => (sec x).2.2.1)
    · intro x a
      dsimp only [F,roundedWithinTerms]
      rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hb (A.same a) x)
    · exact fun a => (hc (A.same a)).const_mul _
  have branch : Continuous (fun x : Level => ∫ p, (F x).branch p.1 p.2 ∂ω.prod ν) := by
    apply continuous_bounded_integral (C*2) (fun x => (sec x).2.2.2)
    · intro x p
      dsimp only [Function.uncurry,F,roundedWithinTerms]
      split_ifs
      · exact hb (A.branch p.1 p.2) x
      · rw [norm_zero]; positivity
    · intro p
      by_cases h : M.round j (choiceAddress D H.skeleton p.1).2 < M.round j (freeQuantile D p.2)
      · change Continuous (fun x : Level => if M.round j (choiceAddress D H.skeleton p.1).2 < M.round j (freeQuantile D p.2) then roundedGraftTestValue D (A.branch p.1 p.2) (η x) color P M j else 0)
        simpa only [ite_eq_left h] using hc (A.branch p.1 p.2)
      · change Continuous (fun x : Level => if M.round j (choiceAddress D H.skeleton p.1).2 < M.round j (freeQuantile D p.2) then roundedGraftTestValue D (A.branch p.1 p.2) (η x) color P M j else 0)
        simp only [ite_eq_right h]
        exact continuous_const
  have hz : Continuous (fun x : Level => rootNormalizer (M.row (twoProbeRow D (η x)) j)) :=
    ((continuous_finiteAxisValues D K tag dom ζ color M j H.original P).1).comp continuous_subtype_val
  rw [continuousOn_iff_continuous_domRestrict]
  exact hz.mul (((((old.sub (fresh.const_mul 2)).add sep).add same).add branch).const_mul _)

@[expose] public def InteriorAtomHeatOn (D : Trial) (source : SourceChoices D) : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2)
    (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ), x ∈ Ioo 0 1 →
    HasDerivAt (profileMoment D H ζ color (sourceSpinAtomV4 D σ) j)
      (finiteAxisScore D (source k H) ζ color (sourceSpinAtomV4 D σ) j x) x

public theorem atomRemainderOn_of_interior (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    (heat : InteriorAtomHeatOn D source) : AtomRemainderOn D source := by
  intro k H hk ζ color σ u hu
  let P := sourceSpinAtomV4 D σ
  have h (j : ℕ) : EqOn (profileSlope (profileMoment D H ζ color P) j)
      (finiteAxisScore D (source k H) ζ color P j) (Ioo 0 1) := by
    intro x hx
    exact (heat k H hk ζ color σ j x hx).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x (Ioo_subset_Icc_self hx))
  have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  have he (j : ℕ) : profileSlope (profileMoment D H ζ color P) j u =
      finiteAxisScore D (source k H) ζ color P j u :=
    (h j).of_subset_closure (finiteProfileRegularityV5 D K tag dom k H hk ζ color P j).2
      (continuousOn_finiteAxisScore D K tag dom source realized H hk ζ color P j)
      Ioo_subset_Icc_self hcl hu
  change Tendsto (fun j => profileSlope (profileMoment D H ζ color P) j u -
    finiteAxisScore D (source k H) ζ color P j u) atTop (𝓝 0)
  simp only [he,sub_self,tendsto_const_nhds]

public theorem finiteFiveRemainderOn_of_interiorAtoms (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    (heat : InteriorAtomHeatOn D source) : FiniteFiveRemainderOn D source :=
  finiteFiveRemainderOn_of_atoms D K tag dom source realized
    (atomRemainderOn_of_interior D K tag dom source realized heat)

end SKUpper.Route.MarkedHeat
