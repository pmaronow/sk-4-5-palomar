module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open Set SKUpper SKSharp.EL SKSharp.Heat SKSharp.Heat.Sites SKSharp.Cavity
open scoped Classical

noncomputable section

private def MixGood (s : SKSharp.EL.Site) (F : Level → ℝ) (n : ℕ) : Prop :=
  ∃ rows : List SKSharp.EL.MixRoute, rows.length ≤ n ∧
    ∀ p : Level, physicalInterior.indicator F p = (rows.map fun r => r.value s p).sum

private lemma mp_ind_add (F G : Level → ℝ) (p : Level) :
    physicalInterior.indicator (fun q => F q + G q) p =
      physicalInterior.indicator F p + physicalInterior.indicator G p := by
  simp only [Set.indicator_apply]
  split_ifs <;> simp

private lemma mp_good_add {s : SKSharp.EL.Site} {F G : Level → ℝ} {n m : ℕ}
    (hF : MixGood s F n) (hG : MixGood s G m) :
    MixGood s (fun q => F q + G q) (n + m) := by
  obtain ⟨R₁, h₁, v₁⟩ := hF
  obtain ⟨R₂, h₂, v₂⟩ := hG
  unfold MixGood
  refine ⟨R₁ ++ R₂, ?_, fun p => ?_⟩
  · rw [List.length_append]; omega
  · rw [mp_ind_add, v₁ p, v₂ p, List.map_append, List.sum_append]

private lemma mp_good_sum {ι : Type} [DecidableEq ι] (s : SKSharp.EL.Site) (T : Finset ι)
    (F : ι → Level → ℝ) (n : ℕ) :
    (∀ i ∈ T, MixGood s (F i) n) →
      MixGood s (fun q => ∑ i ∈ T, F i q) (T.card * n) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    unfold MixGood
    refine ⟨[], by simp, fun p => ?_⟩
    simp [Set.indicator_apply]
  | @insert a T ha ih =>
    intro h
    have h1 : MixGood s (F a) n := h a (Finset.mem_insert_self a T)
    have h2 : MixGood s (fun q => ∑ i ∈ T, F i q) (T.card * n) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := mp_good_add h1 h2
    rw [Finset.card_insert_of_notMem ha]
    have e : (T.card + 1) * n = n + T.card * n := by ring
    rw [e]
    simp only [Finset.sum_insert ha]
    exact h3

private def mpSlot (s : SKSharp.EL.Site) (S : Finset ℕ) (q : Level) : ℝ :=
  combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1) (jointTree (emptyTimes q)) q
      (combMark S) (combMark (S.erase (combMark S))) false true +
    combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1) (jointTree (emptyTimes q)) q
      (combMark S) (combMark (S.erase (combMark S))) true false

private lemma mp_slot_good (s : SKSharp.EL.Site)
    (hG : ∀ i j : ℕ, i ≠ j → SKSharp.EL.MixedGates s i j) (S : Finset ℕ) (hS : S.card = 2) :
    MixGood s (mpSlot s S) (22 ^ 4 + 22 ^ 4) := by
  have hne : combMark S ≠ combMark (S.erase (combMark S)) := (combMark_pair hS).1
  have h0 : MixGood s (fun q => combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
      (jointTree (emptyTimes q)) q (combMark S) (combMark (S.erase (combMark S))) false true)
      (22 ^ 4) := hG _ _ hne false
  have h1 : MixGood s (fun q => combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
      (jointTree (emptyTimes q)) q (combMark S) (combMark (S.erase (combMark S))) true false)
      (22 ^ 4) := hG _ _ hne true
  exact mp_good_add h0 h1

private lemma mp_term_eq (s : SKSharp.EL.Site) (q : Level) :
    s.term 4 q = s.Q.alpha ^ 2 / 8 * ((6:ℝ)⁻¹ * ∑ S ∈ pool.powersetCard 2, mpSlot s S q) := by
  have h6 : ((pool.card.choose 2 : ℕ) : ℝ) = 6 := by
    simp [SKSharp.EL.pool, show Nat.choose 4 2 = 6 from rfl]
  show combOneCurrent s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
    (jointTree (emptyTimes q)) q pool = _
  unfold combOneCurrent poolAverage
  rw [h6]
  rfl

private lemma mp_indicator_term (s : SKSharp.EL.Site) (p : Level) :
    physicalInterior.indicator (s.term 4) p =
      s.Q.alpha ^ 2 / 8 * ((6:ℝ)⁻¹ * physicalInterior.indicator
        (fun q => ∑ S ∈ pool.powersetCard 2, mpSlot s S q) p) := by
  by_cases hp : p ∈ physicalInterior
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    exact mp_term_eq s p
  · simp [hp]

public theorem MixedPool : SKSharp.EL.MixedPoolStatement := by
  unfold SKSharp.EL.MixedPoolStatement
  intro s hG
  obtain ⟨rows, hlen, hval⟩ := mp_good_sum s (pool.powersetCard 2) (mpSlot s) (22 ^ 4 + 22 ^ 4)
    (fun S hS => mp_slot_good s hG S (Finset.mem_powersetCard.mp hS).2)
  have hc : (pool.powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard]
    simp [SKSharp.EL.pool, show Nat.choose 4 2 = 6 from rfl]
  have hα : s.Q.alpha = incidentVariance s.D :=
    CompactRow.ofTrial_alpha s.D s.hm s.size s.time _
  rw [hc] at hlen
  unfold SKSharp.EL.MixedRows
  refine ⟨rows, le_trans hlen (by norm_num), fun p => ?_⟩
  rw [mp_indicator_term s p, hval p, hα]

end

end SKSharp.EarlyLong.Proofs
