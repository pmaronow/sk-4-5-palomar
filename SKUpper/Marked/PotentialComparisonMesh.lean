module
public import SKUpper.Marked.PotentialComparisonRefinement
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

namespace SKUpper.Marked

open QuantitativePaper

private def sortedGrid (S : Finset Levelᵒᵈ) (hS : 0 < S.card) (j : ℕ) : Level :=
  OrderDual.ofDual (S.orderEmbOfFin rfl
    ⟨min j (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩)

private theorem sortedGrid_antitone (S : Finset Levelᵒᵈ) (hS : 0 < S.card) :
    Antitone (sortedGrid S hS) := by
  intro i j hij
  change S.orderEmbOfFin rfl ⟨min i (S.card - 1), _⟩ ≤
    S.orderEmbOfFin rfl ⟨min j (S.card - 1), _⟩
  exact (S.orderEmbOfFin rfl).monotone (min_le_min_right _ hij)

private theorem sortedGrid_inj (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    {i j : ℕ} (hi : i ≤ S.card - 1) (hj : j ≤ S.card - 1)
    (h : sortedGrid S hS i = sortedGrid S hS j) :
    i = j := by
  change S.orderEmbOfFin rfl ⟨min i (S.card - 1), _⟩ =
    S.orderEmbOfFin rfl ⟨min j (S.card - 1), _⟩ at h
  have hh := congrArg Fin.val ((S.orderEmbOfFin rfl).injective h)
  simpa only [min_eq_left hi, min_eq_left hj] using hh

private theorem sortedGrid_zero (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    (h₁ : OrderDual.toDual (1 : Level) ∈ S) :
    sortedGrid S hS 0 = 1 := by
  unfold sortedGrid
  simp only [Nat.zero_min]
  rw [Finset.orderEmbOfFin_zero rfl hS]
  exact le_antisymm (OrderDual.ofDual (S.min' (Finset.card_pos.mp hS))).property.2
    (S.min'_le _ h₁)

private theorem sortedGrid_last (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    (u : Level) (hu : OrderDual.toDual u ∈ S)
    (hmin : ∀ v ∈ S, u ≤ OrderDual.ofDual v) :
    sortedGrid S hS (S.card - 1) = u := by
  unfold sortedGrid
  simp only [min_self]
  rw [Finset.orderEmbOfFin_last rfl hS]
  exact le_antisymm (S.le_max' _ hu) (hmin _ (S.max'_mem (Finset.card_pos.mp hS)))

private theorem sortedGrid_reindex (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    (q : ℕ → Level) (n : ℕ) (hq : Antitone q) (u : Level)
    (hq₀ : q 0 = 1) (hqn : q n = u)
    (hmem : ∀ j ≤ n, OrderDual.toDual (q j) ∈ S) (hmin : ∀ v ∈ S, u ≤ OrderDual.ofDual v) :
    ∃ e : ℕ → ℕ, e 0 = 0 ∧ e n = S.card - 1 ∧
      (∀ j < n, e j ≤ e (j + 1)) ∧ (∀ j ≤ n, sortedGrid S hS (e j) = q j) := by
  let O := S.orderIsoOfFin rfl
  let index (j : ℕ) (hj : j ≤ n) : Fin S.card :=
    O.symm ⟨OrderDual.toDual (q j), hmem j hj⟩
  let e (j : ℕ) : ℕ := if hj : j ≤ n then (index j hj).val else S.card - 1
  have he (j : ℕ) (hj : j ≤ n) : e j = (index j hj).val := dite_eq_left hj
  have hle (j : ℕ) (hj : j ≤ n) : e j ≤ S.card - 1 := by
    rw [he j hj]
    have h := (index j hj).isLt
    omega
  have heq (j : ℕ) (hj : j ≤ n) : sortedGrid S hS (e j) = q j := by
    have hi : (⟨min (e j) (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩ :
        Fin S.card) = index j hj :=
      Fin.ext ((min_eq_left (hle j hj)).trans (he j hj))
    unfold sortedGrid
    rw [hi]
    change OrderDual.ofDual (O (index j hj)).val = q j
    exact congrArg (fun v : S => OrderDual.ofDual v.val) (O.apply_symm_apply _)
  have h1 : OrderDual.toDual (1 : Level) ∈ S := hq₀ ▸ hmem 0 (Nat.zero_le n)
  have hu : OrderDual.toDual u ∈ S := hqn ▸ hmem n le_rfl
  refine ⟨e, ?_, ?_, ?_, heq⟩
  · apply sortedGrid_inj S hS (hle _ (Nat.zero_le _)) (Nat.zero_le _)
    rw [heq _ (Nat.zero_le _), hq₀, sortedGrid_zero S hS h1]
  · apply sortedGrid_inj S hS (hle _ le_rfl) le_rfl
    rw [heq _ le_rfl, hqn, sortedGrid_last S hS u hu hmin]
  · intro j hj
    rw [he j hj.le, he (j + 1) hj]
    apply O.symm.monotone
    exact hq (Nat.le_succ j)

private theorem exists_markedGrid_common_refinement (p q : ℕ → Level) (n k : ℕ)
    (hp : Antitone p) (hq : Antitone q) (u : Level)
    (hp₀ : p 0 = 1) (hq₀ : q 0 = 1) (hpn : p n = u) (hqk : q k = u) :
    ∃ (Q : ℕ → Level) (N : ℕ) (e f : ℕ → ℕ), Antitone Q ∧
      e 0 = 0 ∧ e n = N ∧ (∀ j < n, e j ≤ e (j + 1)) ∧ (∀ j ≤ n, Q (e j) = p j) ∧
      f 0 = 0 ∧ f k = N ∧ (∀ j < k, f j ≤ f (j + 1)) ∧ (∀ j ≤ k, Q (f j) = q j) := by
  classical
  let P : Finset Levelᵒᵈ := (Finset.range (n + 1)).image (OrderDual.toDual ∘ p)
  let T : Finset Levelᵒᵈ := (Finset.range (k + 1)).image (OrderDual.toDual ∘ q)
  let S := P ∪ T
  have hP (j : ℕ) (hj : j ≤ n) : OrderDual.toDual (p j) ∈ S :=
    Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
  have hT (j : ℕ) (hj : j ≤ k) : OrderDual.toDual (q j) ∈ S :=
    Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_, hP 0 (Nat.zero_le _)⟩
  have hmin (v : Levelᵒᵈ) (hv : v ∈ S) : u ≤ OrderDual.ofDual v := by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [← hpn]
      exact hp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [← hqk]
      exact hq (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨e, he₀, hen, he, hep⟩ := sortedGrid_reindex S hS p n hp u hp₀ hpn hP hmin
  obtain ⟨f, hf₀, hfk, hf, hfq⟩ := sortedGrid_reindex S hS q k hq u hq₀ hqk hT hmin
  exact ⟨sortedGrid S hS, S.card - 1, e, f, sortedGrid_antitone S hS,
    he₀, hen, he, hep, hf₀, hfk, hf, hfq⟩

theorem markedGridPotential_compare_abs_sub_le {m : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m)
    (p q : ℕ → Level) (n k : ℕ) (hp : Antitone p) (hq : Antitone q) (u : Level)
    (hp₀ : p 0 = 1) (hq₀ : q 0 = 1) (hpn : p n = u) (hqk : q k = u)
    (B C : ℝ) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hB : ∀ j < n, rowClockIncrement R (p (j + 1)) (p j) ≤ B)
    (hC : ∀ j < k, rowClockIncrement R (q (j + 1)) (q j) ≤ C)
    (x : Fin m → ℝ) :
    |markedGridPotential R g p n x - markedGridPotential R g q k x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * (B + C) := by
  obtain ⟨Q, N, e, f, hQ, he₀, hen, he, hep, hf₀, hfk, hf, hfq⟩ :=
    exists_markedGrid_common_refinement p q n k hp hq u hp₀ hq₀ hpn hqk
  have hphase (a b : Level) : Paper.parisiCDF R.μ a - Paper.parisiCDF R.μ b ≤ 1 := by
    linarith [Paper.parisiCDF_nonneg R.μ b, Paper.parisiCDF_le_one R.μ a]
  have h₁ := markedGridPotential_refinement_abs_sub_le R hc g p Q hp hQ n e he₀ he hep B hB x
  have h₂ := markedGridPotential_refinement_abs_sub_le R hc g q Q hq hQ k f hf₀ hf hfq C hC x
  rw [hen] at h₁
  rw [hfk, abs_sub_comm] at h₂
  have h₁' : |markedGridPotential R g p n x - markedGridPotential R g Q N x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * B := by
    apply h₁.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hphase (p 0) (p n)) (mul_nonneg (sq_nonneg _) hB₀)
  have h₂' : |markedGridPotential R g Q N x - markedGridPotential R g q k x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * C := by
    apply h₂.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hphase (q 0) (q k)) (mul_nonneg (sq_nonneg _) hC₀)
  rw [mul_add]
  exact (abs_sub_le _ (markedGridPotential R g Q N x) _).trans (add_le_add h₁' h₂')

end SKUpper.Marked
