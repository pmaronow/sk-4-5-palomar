module
public import SX.Short.Statements.PrimitiveBV

open scoped Classical
open MeasureTheory Set

namespace SKSharp.Short.Proofs

open SKUpper

private theorem occ_card_le_two {α : Type*} [PartialOrder α] (m : ℕ) (x : ℕ → α)
    (hx : Monotone x) (q : α) (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ i : Fin m, P i → x i < x (i.val + 1)) :
    (Finset.univ.filter (fun i : Fin m => P i ∧ q ∈ Icc (x i) (x (i.val + 1)))).card ≤ 2 := by
  have key : ∀ a b : Fin m, a.val < b.val → x (a.val + 1) ≤ x b.val :=
    fun a b h => hx (Nat.succ_le_of_lt h)
  have hsplit : Finset.univ.filter (fun i : Fin m => P i ∧ q ∈ Icc (x i) (x (i.val + 1)))
      ⊆ Finset.univ.filter (fun i : Fin m => P i ∧ q ∈ Icc (x i) (x (i.val + 1)) ∧ x i < q)
        ∪ Finset.univ.filter (fun i : Fin m => P i ∧ q ∈ Icc (x i) (x (i.val + 1)) ∧ x i = q) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    obtain ⟨hPi, hqi⟩ := hi
    have hl : x i ≤ q := (Set.mem_Icc.mp hqi).1
    rcases lt_or_eq_of_le hl with h | h
    · exact Or.inl ⟨hPi, hqi, h⟩
    · exact Or.inr ⟨hPi, hqi, h⟩
  have hA : (Finset.univ.filter
      (fun i : Fin m => P i ∧ q ∈ Icc (x i) (x (i.val + 1)) ∧ x i < q)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨-, hqa, hxa⟩ := ha
    obtain ⟨-, hqb, hxb⟩ := hb
    have hqa' : q ≤ x (a.val + 1) := (Set.mem_Icc.mp hqa).2
    have hqb' : q ≤ x (b.val + 1) := (Set.mem_Icc.mp hqb).2
    rcases lt_trichotomy a b with h | h | h
    · exact (lt_irrefl q (lt_of_le_of_lt (hqa'.trans (key a b h)) hxb)).elim
    · exact h
    · exact (lt_irrefl q (lt_of_le_of_lt (hqb'.trans (key b a h)) hxa)).elim
  have hB : (Finset.univ.filter
      (fun i : Fin m => P i ∧ q ∈ Icc (x i) (x (i.val + 1)) ∧ x i = q)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨hPa, -, hxa⟩ := ha
    obtain ⟨hPb, -, hxb⟩ := hb
    have hsa : x a < x (a.val + 1) := hP a hPa
    have hsb : x b < x (b.val + 1) := hP b hPb
    rcases lt_trichotomy a b with h | h | h
    · have h1 := key a b h
      rw [hxb] at h1
      rw [hxa] at hsa
      exact (lt_irrefl q (lt_of_lt_of_le hsa h1)).elim
    · exact h
    · have h1 := key b a h
      rw [hxa] at h1
      rw [hxb] at hsb
      exact (lt_irrefl q (lt_of_lt_of_le hsb h1)).elim
  refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
  exact (add_le_add hA hB).trans (by norm_num)

private theorem sample_occ (m : ℕ) (x : ℕ → SKUpper.Level) (hx : Monotone x)
    (q : SKUpper.Level) :
    (SKSharp.Primitive.sample m x).real {i : Fin m | q ∈ Icc (x i) (x (i.val + 1))} ≤ 2 := by
  have hmeas : MeasurableSet {i : Fin m | q ∈ Icc (x i) (x (i.val + 1))} :=
    MeasurableSet.of_discrete
  have hset : {i : Fin m | q ∈ Icc (x i) (x (i.val + 1))} ∩
        {i : Fin m | SKSharp.Primitive.step m x i}
      = ↑(Finset.univ.filter (fun i : Fin m =>
          SKSharp.Primitive.step m x i ∧ q ∈ Icc (x i) (x (i.val + 1)))) := by
    ext i
    simp [and_comm]
  rw [SKSharp.Primitive.sample, measureReal_restrict_apply hmeas, hset, measureReal_def,
    Measure.count_apply_finset, ENNReal.toReal_natCast]
  exact_mod_cast occ_card_le_two m x hx q (SKSharp.Primitive.step m x)
    (fun i h => h.2.2)

private theorem sample_real_singleton (m : ℕ) (x : ℕ → SKUpper.Level) (i : Fin m) :
    (SKSharp.Primitive.sample m x).real {i} =
      if SKSharp.Primitive.step m x i then 1 else 0 := by
  rw [SKSharp.Primitive.sample, measureReal_restrict_apply (measurableSet_singleton i)]
  by_cases h : SKSharp.Primitive.step m x i
  · have hs : ({i} : Set (Fin m)) ∩ {j : Fin m | SKSharp.Primitive.step m x j} = {i} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
    rw [hs]
    simp [h, measureReal_def]
  · have hs : ({i} : Set (Fin m)) ∩ {j : Fin m | SKSharp.Primitive.step m x j} = ∅ := by
      ext j
      constructor
      · rintro ⟨hj1, hj2⟩
        rw [Set.mem_singleton_iff] at hj1
        rw [hj1] at hj2
        exact absurd hj2 h
      · intro hj
        simp at hj
    rw [hs]
    simp [h, measureReal_def]

private theorem sample_listAbs (m : ℕ) (x : ℕ → SKUpper.Level) (f : Fin m → ℝ) :
    SKSharp.UpperFlank.listAbs (SKSharp.Primitive.sample m x) f =
      ∑ i : Fin m, if SKSharp.Primitive.step m x i then |f i| else 0 := by
  unfold SKSharp.UpperFlank.listAbs
  rw [MeasureTheory.integral_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sample_real_singleton]
    split_ifs <;> simp
  · exact MeasureTheory.Integrable.of_finite

public theorem PrimitiveCounting : SKSharp.Primitive.CountingStatement := by
  unfold SKSharp.Primitive.CountingStatement SKSharp.Primitive.Counting
  intro m x hx
  exact ⟨fun q => sample_occ m x hx q, fun f => sample_listAbs m x f⟩

end SKSharp.Short.Proofs
