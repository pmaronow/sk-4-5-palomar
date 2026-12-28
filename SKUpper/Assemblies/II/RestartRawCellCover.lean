module
public import SKUpper.Assemblies.II.RestartCompletedIntervalTests
public import SKUpper.Assemblies.II.RestartCellPairingStitch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem exists_cropped_interval_cuts {τ : Type} [LinearOrder τ]
    (u : ℕ → τ) (hu : Monotone u) (N : ℕ) {s b : τ}
    (hsb : s ≤ b) (hs : u 0 ≤ s) (hb : b ≤ u N) :
    ∃ cut : ℕ → τ, Monotone cut ∧ cut 0 = s ∧ cut N = b ∧
      ∀ n < N, cut n < cut (n + 1) →
        u n ≤ cut n ∧ cut (n + 1) ≤ u (n + 1) := by
  let cut (n : ℕ) := max s (min b (u n))
  refine ⟨cut, fun _ _ hij => max_le_max_left _ (min_le_min_left _ (hu hij)),
    max_eq_left ((min_le_right _ _).trans hs),
    by rw [show cut N = max s (min b (u N)) from rfl, min_eq_left hb, max_eq_right hsb],
    fun n _ hn => ?_⟩
  have hb' : cut (n + 1) ≤ b := max_le hsb (min_le_left _ _)
  have hs' : s ≤ cut n := le_max_left _ _
  constructor
  · have hnb : u n ≤ b := by
      by_contra! h
      exact (not_le_of_gt (hn.trans_le hb'))
        ((min_eq_left h.le).symm.trans_le (le_max_right _ _))
    exact (min_eq_right hnb).symm.trans_le (le_max_right _ _)
  · have hns : s ≤ u (n + 1) := by
      by_contra! h
      exact (not_lt_of_ge hs') (hn.trans_le (max_le le_rfl ((min_le_right _ _).trans h.le)))
    exact max_le hns (min_le_right _ _)

theorem interval_test_at_right_cell_node {τ Ω : Type}
    [LinearOrder τ] [DenselyOrdered τ] [TopologicalSpace τ] [OrderTopology τ] [FirstCountableTopology τ]
    [MeasurableSpace τ] [OpensMeasurableSpace τ] [MeasurableSpace Ω]
    (Q : Measure (τ × Ω)) {s b : τ} (hsb : s < b) {A : Set Ω} (hA : MeasurableSet A)
    (f : τ × Ω → ℝ) (hf : Integrable f Q)
    (hb : Q (({b} : Set τ) ×ˢ (univ : Set Ω)) = 0)
    (I : τ → ℝ) (hI : Tendsto I (𝓝[<] b) (𝓝 (I b)))
    (hpart : ∀ t, s ≤ t → t < b → I t = ∫ u in Ioc s t ×ˢ A, f u ∂Q) :
    I b = ∫ u in Ioc s b ×ˢ A, f u ∂Q := by
  let : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsb⟩
  apply tendsto_nhds_unique_of_eventuallyEq hI
    (tendsto_setIntegral_Ioc_prod_left Q hA f hf s b hb)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsb),
    eventually_mem_nhdsWithin (s := Iio b) (a := b)] with t hst htb
  exact hpart t (show s < t from hst).le htb

theorem stitch_open_grid_pairings {τ Ω : Type}
    [LinearOrder τ] [DenselyOrdered τ] [TopologicalSpace τ] [OrderTopology τ] [FirstCountableTopology τ]
    [MeasurableSpace τ] [OpensMeasurableSpace τ] [MeasurableSpace Ω]
    (P : Measure Ω) (Q : Measure (τ × Ω)) {A : Set Ω} (hA : MeasurableSet A)
    (Y : Ω → ℝ) (W : τ → Ω → ℝ) (f : τ × Ω → ℝ) (hf : Integrable f Q)
    (hQ : ∀ b : τ, Q ({b} ×ˢ (univ : Set Ω)) = 0)
    (u : ℕ → τ) (hu : Monotone u) (N : ℕ) {s b : τ}
    (hsb : s ≤ b) (hs : u 0 ≤ s) (hb : b ≤ u N)
    (hW : ∀ t, Integrable (fun ω => Y ω * W t ω) (P.restrict A))
    (hL : ∀ r t, s ≤ r → r < t → t ≤ b →
      Tendsto (fun v => ∫ ω in A, Y ω * (W v ω - W r ω) ∂P) (𝓝[<] t)
        (𝓝 (∫ ω in A, Y ω * (W t ω - W r ω) ∂P)))
    (hpart : ∀ n < N, ∀ r t, s ≤ r → u n ≤ r → r ≤ t → t ≤ b → t < u (n + 1) →
      (∫ ω in A, Y ω * (W t ω - W r ω) ∂P) =
        ∫ v in Ioc r t ×ˢ A, f v ∂Q) :
    (∫ ω in A, Y ω * (W b ω - W s ω) ∂P) =
      ∫ v in Ioc s b ×ˢ A, f v ∂Q := by
  obtain ⟨cut, hcut, hcut₀, hcutN, hinside⟩ := exists_cropped_interval_cuts u hu N hsb hs hb
  rw [← hcut₀, ← hcutN]
  apply stitch_terminal_interval_pairing P Q hA Y W f hf cut hcut N (fun n => hW (cut n))
  intro n hn
  have hleft : s ≤ cut n := hcut₀ ▸ hcut (Nat.zero_le n)
  have hright : cut (n + 1) ≤ b := hcutN ▸ hcut (Nat.succ_le_iff.mpr hn)
  rcases (hcut (Nat.le_succ n)).lt_or_eq with hlt | he
  · obtain ⟨hl, hr⟩ := hinside n hn hlt
    apply interval_test_at_right_cell_node Q hlt hA f hf (hQ _) _
      (hL _ _ hleft hlt hright)
    exact fun t hlt' htr => hpart n hn _ t hleft hl hlt' (htr.le.trans hright) (htr.trans_le hr)
  · simp [he]

end SKUpper
