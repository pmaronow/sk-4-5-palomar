module
public import SKUpper.Definitions.MarkedReceiving

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper

def ChronologyChoice.prefixLengthsV2 {I : Type} (B : ChronologyChoice I) : ChronologyChoice I :=
  { B with
    last := fun d h => B.last d h + 1
    level := fun d h n => B.level d h (n-1)
    levelMono := fun d h _ _ hab => B.levelMono d h (Nat.sub_le_sub_right hab 1)
    approx := fun d h q => B.approx d h q + 1
    approxValid := fun d h q => Nat.add_le_add_right (B.approxValid d h q) 1 }

def prefixValueV2 {A : Type} [Zero A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | j+1 => f j

def chronologyIncrementV2 (f : ℕ → ℝ) (j b : ℕ) :=
  let start := b * 2^(j+1)
  prefixValueV2 f (start + 2^j) - prefixValueV2 f start

private theorem bitDifference (F : ℕ → ℝ) (n j : ℕ) :
    (match chronologicalBlock n j with
     | none => (0:ℝ)
     | some b => F (b * 2^(j+1) + 2^j) - F (b * 2^(j+1))) =
      F (n / 2^j * 2^j) - F (n / 2^(j+1) * 2^(j+1)) := by
  let t := n / 2^j
  have hd : n / 2^(j+1) = t / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have ht : t / 2 * 2 + t % 2 = t := by omega
  unfold chronologicalBlock
  rw [hd]
  by_cases h : t % 2 = 1
  · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    simp only
    congr 2
    calc
      t / 2 * 2^(j+1) + 2^j = (t / 2 * 2 + 1) * 2^j := by rw [pow_succ]; ring
      _ = _ := by rw [← h, ht]
  · rw [ite_eq_right_iff.mpr (fun hh => (h hh).elim)]
    have he : t / 2 * 2 = t := by omega
    have hloc : t / 2 * 2^(j+1) = t * 2^j := by
      calc
        _ = (t / 2 * 2) * 2^j := by rw [pow_succ]; ring
        _ = _ := congrArg (· * 2^j) he
    simp [hloc, t]

theorem chronologyExpansionV2 (f : ℕ → ℝ) (last u : ℕ) (hu : u ≤ last) :
    (∑ j ∈ Finset.range ((last+1).log2+1),
      match chronologicalBlock (u+1) j with
      | none => (0:ℝ)
      | some b => chronologyIncrementV2 f j b) = f u := by
  let n := u+1
  let L := (last+1).log2+1
  have hpow := ((Nat.log2_eq_iff (n := last+1) (by omega)).mp rfl).2
  have hz : n / 2^L = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.succ_le_succ hu) hpow)
  change (∑ j ∈ Finset.range L, _) = _
  trans ∑ j ∈ Finset.range L, (prefixValueV2 f (n / 2^j * 2^j) -
    prefixValueV2 f (n / 2^(j+1) * 2^(j+1)))
  · apply Finset.sum_congr rfl
    intro j _
    exact bitDifference (prefixValueV2 f) n j
  · rw [Finset.sum_range_sub' (fun j => prefixValueV2 f (n / 2^j * 2^j))]
    simp [hz, n, prefixValueV2]

theorem ChronologyChoice.selector_in_rangeV2 {I : Type} (B : ChronologyChoice I)
    (d : Option ℕ) (h j : ℕ) (q : Level) {b : ℕ}
    (hb : chronologicalBlock (B.approx d h q + 1) j = some b) :
    b < B.prefixLengthsV2.count d h j := by
  unfold chronologicalBlock at hb
  split at hb
  · cases hb
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.succ_le_succ (B.approxValid d h q)))
  · contradiction

theorem ChronologyChoice.projection_sumV2 {I Γ : Type} [MeasurableSpace Γ]
    (B : ChronologyChoice I) (P : Measure Γ) (past : Level → MeasurableSpace Γ)
    (d : Option ℕ) (h : ℕ) (Z : Γ → ℝ) (q : Level) (x : Γ) :
    (∑ j ∈ Finset.range ((B.last d h + 1).log2 + 1),
      match chronologicalBlock (B.approx d h q + 1) j with
      | none => (0:ℝ)
      | some b => chronologyIncrementV2 (fun t => P[Z | past (B.level d h t)] x) j b) =
      P[Z | past (B.level d h (B.approx d h q))] x :=
  chronologyExpansionV2 _ _ _ (B.approxValid d h q)

def ChronologyProjectionContractV2 {I Γ : Type} [MeasurableSpace Γ] (P : ProbabilityMeasure Γ)
    (past : Level → MeasurableSpace Γ) (B : ChronologyChoice I) (N K : ℕ) (ε : ℝ)
    (Z : Option ℕ → ℕ → Γ → ℝ) : Prop :=
  0 ≤ ε ∧ Monotone past ∧ (∀ q, past q ≤ ‹MeasurableSpace Γ›) ∧
  ∀ d h, h ∈ rankCells d →
    B.last d h + 1 ≤ 2 + N^(2*K) ∧
    Integrable (Z d h) (P : Measure Γ) ∧ (∃ C : ℝ, ∀ x, |Z d h x| ≤ C) ∧
    ∀ q, let Q := (P : Measure Γ)
      (∫ x, |Q[Z d h | past (B.level d h (B.approx d h q))] x - Q[Z d h | past q] x|^2 ∂Q) ≤ ε^2

end SKUpper
