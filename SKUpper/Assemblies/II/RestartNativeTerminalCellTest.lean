module
public import SKUpper.Assemblies.II.RestartCellPairingStitch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem terminal_value_cell_pairing_of_mixed {Ω τ : Type}
    [MeasurableSpace Ω] [Preorder τ] {P : Measure Ω}
    {V : Filtration τ ‹MeasurableSpace Ω›} [SigmaFiniteFiltration P V]
    {M W : τ → Ω → ℝ} (hM : Martingale M V P) (hW : Martingale W V P)
    (hM₂ : ∀ t, MemLp (M t) 2 P) (hW₂ : ∀ t, MemLp (W t) 2 P)
    {s t b : τ} (hst : s ≤ t) (htb : t ≤ b) {A : Set Ω}
    (hA : MeasurableSet[V s] A) :
    (∫ ω in A, M b ω * (W t ω - W s ω) ∂P) =
      ∫ ω in A, (M t ω - M s ω) * (W t ω - W s ω) ∂P := by
  let Y := fun ω => W t ω - W s ω
  let H := A.indicator (M s)
  have hH : StronglyMeasurable[V s] H := (hM.stronglyMeasurable s).indicator hA
  have hH₂ : MemLp H 2 P := (hM₂ s).indicator (V.le s A hA)
  have hY₂ : MemLp Y 2 P := (hW₂ t).sub (hW₂ s)
  have hzero := FRSB.integral_known_mul_martingaleIncrement_eq_zero hW hst H hH
    (hH₂.integrable_mul hY₂)
  have hsplit : (fun ω => H ω * Y ω) = A.indicator (fun ω => M s ω * Y ω) := by
    funext ω
    by_cases hw : ω ∈ A <;> simp [H, hw]
  change (∫ ω, H ω * Y ω ∂P) = 0 at hzero
  rw [hsplit, integral_indicator (V.le s A hA)] at hzero
  have hdiff := terminal_cell_pairing_of_mixed hM hW hM₂ hW₂ le_rfl hst htb hA
  have hm (r : τ) : Integrable (fun ω => M r ω * Y ω) (P.restrict A) :=
    ((hM₂ r).integrable_mul hY₂).integrableOn
  simp_rw [sub_mul] at hdiff
  rw [integral_sub (hm b) (hm s), hzero, sub_zero] at hdiff
  simpa only [sub_mul] using hdiff

end SKUpper
