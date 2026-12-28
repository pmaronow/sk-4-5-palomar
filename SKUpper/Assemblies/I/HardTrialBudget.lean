module
public import SKUpper.Statements.I.HardTrialBudget
public import SKUpper.Assemblies.I.HardTrialStep

@[expose] public section
noncomputable section
open Set
namespace SKUpper

theorem hardTrialBudget_of_deps :
    HardTrialConstructionStatement → TwoSecantBudgetStatement → HardRadiusScaleStatement →
    HardTrialBudgetStatement := by
  intro construction secants scale β hβ
  obtain ⟨C₀, hC₀, hscale⟩ := scale β hβ
  obtain ⟨C₁, hC₁, hscalar⟩ := secants.2.1 β hβ
  obtain ⟨C₂, hC₂, huniform⟩ := secants.2.2 β C₀ hβ hC₀
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro D K μ heq hwindow htrial
  have hβD : 1 < D.β := heq ▸ hβ
  have hpos := htrial.2.2.1
  have hupper : D.ρ ≤ stableStart D.N :=
    hwindow.2.2.2.trans hwindow.1.2.2.2.2.1.le
  have htime : D.ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hpos, (hupper.trans hwindow.1.2.2.2.2.2.1).trans_lt (by norm_num)⟩
  have hbudget := (construction.2.2 D K μ hβD hwindow htrial).1
  have hb := (construction.1 (atProfile D μ) K hβD hwindow htrial.2.1).2.1.1
  have hallow := objectiveAllowance_of_fixedCenterBudget hpos hb hbudget
  have hright := hscalar D K _ heq hwindow.1 hwindow.2.1 hpos hallow
  have hsize := hscale D K heq hwindow
  have hfinal := (huniform D K _ heq hwindow.1 hwindow.2.1 ⟨hwindow.2.2.1, hupper⟩ hallow).2 hsize
  have hbase : 0 ≤ baseDefect D.N β D.ρ := by
    unfold baseDefect clockMass fieldSpeed
    exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hpos.le)) _
  have hs : 0 ≤ D.s ^ 5 := pow_nonneg D.floorRange.1.le _
  have hp : 0 ≤ (D.N : ℝ)⁻¹ ^ 2 := sq_nonneg _
  refine ⟨⟨fun ht ν hOrd => secants.1 D _ ht ν htime hallow hOrd, ?_⟩, hbudget.2.2.2.1, ?_⟩
  · exact hright.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) le_rfl)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hbase)
    unfold paddedDefect at hfinal
    linarith only [hfinal, hp]

end SKUpper
