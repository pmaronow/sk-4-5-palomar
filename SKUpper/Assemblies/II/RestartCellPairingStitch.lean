module
public import SKUpper.Statements.II.RestartInnovationParts
public import FRSB.MartingaleCrossSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem stitch_terminal_interval_pairing {τ Ω : Type} [LinearOrder τ]
    [TopologicalSpace τ] [OrderTopology τ] [MeasurableSpace τ] [OpensMeasurableSpace τ]
    [MeasurableSpace Ω] (P : Measure Ω) (Q : Measure (τ × Ω))
    {A : Set Ω} (hA : MeasurableSet A) (Y : Ω → ℝ) (W : τ → Ω → ℝ)
    (f : τ × Ω → ℝ) (hf : Integrable f Q)
    (cut : ℕ → τ) (hcut : Monotone cut) (N : ℕ)
    (hW : ∀ n, Integrable (fun ω => Y ω * W (cut n) ω) (P.restrict A))
    (hpart : ∀ n < N, (∫ ω in A, Y ω * (W (cut (n + 1)) ω - W (cut n) ω) ∂P) =
      ∫ u in Ioc (cut n) (cut (n + 1)) ×ˢ A, f u ∂Q) :
    (∫ ω in A, Y ω * (W (cut N) ω - W (cut 0) ω) ∂P) =
      ∫ u in Ioc (cut 0) (cut N) ×ˢ A, f u ∂Q := by
  induction N with
  | zero => simp
  | succ n ihn =>
    have hinc (i j : ℕ) : Integrable (fun ω => Y ω * (W (cut j) ω - W (cut i) ω))
        (P.restrict A) := by
      simpa only [mul_sub, Pi.sub_def] using (hW j).sub (hW i)
    have hWadd :
        (fun ω => Y ω * (W (cut (n + 1)) ω - W (cut 0) ω)) =
          (fun ω => Y ω * (W (cut n) ω - W (cut 0) ω)) +
          (fun ω => Y ω * (W (cut (n + 1)) ω - W (cut n) ω)) := by
      funext ω
      simp only [Pi.add_apply]
      ring
    have hadd := integral_add (hinc 0 n) (hinc n (n + 1))
    rw [hWadd]
    change (∫ ω in A, Y ω * (W (cut n) ω - W (cut 0) ω) +
      Y ω * (W (cut (n + 1)) ω - W (cut n) ω) ∂P) = _
    rw [hadd, ihn (fun i hi => hpart i (hi.trans (Nat.lt_succ_self n))),
      hpart n (Nat.lt_succ_self n)]
    have hU :
        (Ioc (cut 0) (cut n) ×ˢ A) ∪ (Ioc (cut n) (cut (n + 1)) ×ˢ A) =
          Ioc (cut 0) (cut (n + 1)) ×ˢ A := by
      rw [← union_prod, Ioc_union_Ioc_eq_Ioc (hcut (Nat.zero_le n)) (hcut (Nat.le_succ n))]
    have hD : Disjoint (Ioc (cut 0) (cut n) ×ˢ A) (Ioc (cut n) (cut (n + 1)) ×ˢ A) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.1.2 h₂.1.1).elim
    rw [← hU, setIntegral_union hD (measurableSet_Ioc.prod hA)
      hf.integrableOn hf.integrableOn]

theorem terminal_cell_pairing_of_mixed {Ω τ : Type}
    [MeasurableSpace Ω] [Preorder τ] {P : Measure Ω}
    {V : Filtration τ ‹MeasurableSpace Ω›} [SigmaFiniteFiltration P V]
    {M W : τ → Ω → ℝ} (hM : Martingale M V P) (hW : Martingale W V P)
    (hM₂ : ∀ t, MemLp (M t) 2 P) (hW₂ : ∀ t, MemLp (W t) 2 P)
    {o s t b : τ} (hos : o ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {A : Set Ω} (hA : MeasurableSet[V s] A) :
    (∫ ω in A, (M b ω - M o ω) * (W t ω - W s ω) ∂P) =
      ∫ ω in A, (M t ω - M s ω) * (W t ω - W s ω) ∂P := by
  let H : Ω → ℝ := A.indicator (fun _ => 1)
  have hH : StronglyMeasurable[V s] H := stronglyMeasurable_const.indicator hA
  have hbound : ∀ ω, ‖H ω‖ ≤ (1 : ℝ≥0) := by
    intro ω
    by_cases h : ω ∈ A
    · simp [H, h]
    · simp [H, h]
  have h := FRSB.terminal_martingale_cross_increment hM hW hM₂ hW₂ hos hst htb H hH 1 hbound
  have hA' := V.le s A hA
  rw [← integral_indicator hA', ← integral_indicator hA']
  convert h using 1
  · apply congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P)
    funext ω
    by_cases hw : ω ∈ A <;> simp [H, hw]
  · apply congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P)
    funext ω
    by_cases hw : ω ∈ A <;> simp [H, hw]

end SKUpper
