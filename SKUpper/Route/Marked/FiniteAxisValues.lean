module
public import SKUpper.MarkedAdapters.FiniteRootPairPassV4
import all SKUpper.MarkedAdapters.FiniteRootPairPassV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
open SKUpper.Marked
open private finiteSpinNumerator_continuous from SKUpper.MarkedAdapters.FiniteRootPairPassV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

namespace SKUpper.Route.MarkedHeat

public theorem continuous_finiteAxisValues (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (T : OriginalTree k)
    (P : SourceTest D k) :
    (Continuous fun x => rootNormalizer (M.row (twoProbeRow D (sourceAxis ζ color x)) j)) ∧
    Continuous (fun x => rowTestValue D (M.row (twoProbeRow D (sourceAxis ζ color x)) j)
      (M.tree T j) P) := by
  let R := fun x => M.row (twoProbeRow D (sourceAxis ζ color x)) j
  have rows (x : ℝ) := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 (sourceAxis ζ color x)
  have hr (x : ℝ) : AdmissibleRow (R x) := admissible_rounded _ (rows x) M j
  obtain ⟨G,hMeet,hMass⟩ := retainedProfile_supportingTreeV3 M T j
  have mass (x : ℝ) : rowTestValue D (R x) G (fun _ => 1) = 1 := by
    let _ : IsProbabilityMeasure (rawLaw (R x) G.level G.tree) :=
      (normalizedRowLawsV3.1 _ _ (hr x)).2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    simp [rowTestValue]
  have hz : Continuous (fun x => rootNormalizer (R x)) :=
    (finiteSpinNumerator_continuous D M j ζ color G (fun _ => 1) rows hMass
      1 zero_le_one (by simp)).congr fun x => by change _ * rowTestValue D (R x) G _ = _; rw [mass,mul_one]
  refine ⟨hz, ?_⟩
  obtain ⟨C,hC⟩ := (Set.finite_range fun σ => |P σ|).bddAbove
  have hC0 : 0 ≤ C := (abs_nonneg (P fun _ _ => false)).trans (hC ⟨_,rfl⟩)
  have h := finiteSpinNumerator_continuous D M j ζ color G P rows hMass C hC0 fun σ => hC ⟨_,rfl⟩
  have hne (x : ℝ) : rootNormalizer (R x) ≠ 0 :=
    (normalizedRowLawsV3.1 _ _ (hr x)).2.2.2.2.2.2.1.ne'
  apply (h.div hz hne).congr
  intro x
  change (rootNormalizer (R x) * rowTestValue D (R x) G P) / rootNormalizer (R x) = _
  rw [mul_comm,mul_div_cancel_right₀ _ (hne x)]
  exact rowTestValue_eq_of_labelled_meetsV4 D (R x) (hr x) _ _ P hMeet

end SKUpper.Route.MarkedHeat
