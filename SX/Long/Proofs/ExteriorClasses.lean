module
public import SX.Long.Statements.ExteriorMotion

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Long.Exterior
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig
open SKSharp.Thermal

noncomputable section

private theorem outer_free_or_fork {X : Type} {S : Spine X} {k : ℕ} {T : Fin k → CompactTree X}
    {R : Route X} {l : List (X × ClockLevel)} {x y : X} {P : ClockLevel}
    {bs : Observations X}
    (hR : R ∈ routes 0 l (combTree x y P bs))
    (hf : Frame R.tree P (combTree x y P bs) x y S T)
    {q : ClockLevel} (hq : q ∈ outerSlots S) :
    q ∈ R.freeSlots ∨ q ∈ bs.map Prod.fst := by
  have hw : R.tree.windowForks univ =
      outerSlots S + (CompactTree.fork P (indexedForest T)).windowForks univ := by
    rw [hf.plug, plug_slots]
  have hfork : q ∈ R.tree.forkNodes := by
    have h1 : q ∈ R.tree.windowForks univ := by
      rw [hw]
      exact Multiset.mem_add.mpr (Or.inl hq)
    exact ((CompactTree.mem_windowForks univ q R.tree).mp h1).2
  have hne : q ≠ P := by
    intro hqP
    rw [hqP] at hq
    have hnd := hf.levels
    rw [hw, Multiset.nodup_add] at hnd
    have hP : P ∈ (CompactTree.fork P (indexedForest T)).windowForks univ :=
      (CompactTree.mem_windowForks univ P _).mpr ⟨Set.mem_univ _, by simp [CompactTree.forkNodes]⟩
    exact Multiset.disjoint_left.mp hnd.2.2 hq hP
  rcases (route_has_slot hR q).mp hfork with h | h
  · exact Or.inl h
  · exact Or.inr (((comb_forks q).mp h).resolve_right hne)

public theorem ExteriorClasses : SKSharp.Long.Exterior.ClassesStatement := by
  intro w
  by_cases hσ : ∃ σ : Times, StrictAt (σ 0) (w.r.tree.retimeClocks σ)
  · obtain ⟨σ, hσ⟩ := hσ
    have hm : w.r ∈ routes 0 w.f.slots (historyTree a b w.f.pivot (history w.f.old)) :=
      List.mem_of_mem_filter w.mem
    obtain ⟨S, k, T, hF⟩ := w.f.comb.frame hm hσ
    have key : ∀ x, x ∈ S.labels →
        exteriorDeparture 0 S x = w.f.old ∨ exteriorDeparture 0 S x ∈ w.r.freeSlots := by
      intro x hx
      rcases outer_free_or_fork hm hF (exteriorDeparture_mem_outer S 0 x hx) with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa [history] using h)
    by_cases hu : ∃ r s, TwoUsed T markLeft markRight w.f.i w.f.j r s
    · obtain ⟨r, s, hu⟩ := hu
      have hN := w.f.comb.route_labels hm
      have h2 := (List.mem_filter.mp w.mem).2
      have hO : OffPair w.r.tree w.f.pivot {w.f.i, w.f.j} := (of_decide_eq_true h2).1
      rcases pair_slots_classify hN hO hF hu with
        hB | ⟨x, hx, hI⟩ | ⟨y, hI, hy⟩ | ⟨x, y, hx, hy⟩
      · have h : SKSharp.Long.Exterior.Later w := by
          unfold SKSharp.Long.Exterior.Later
          exact ⟨S, k, T, hF, r, s, hB⟩
        exact Or.inr (Or.inl h)
      · have h : SKSharp.Long.Exterior.Mixed w := by
          unfold SKSharp.Long.Exterior.Mixed
          exact ⟨S, k, T, hF, r, s, x, hu.diff, Or.inl ⟨hx, hI⟩, key x hx.exterior⟩
        exact Or.inr (Or.inr (Or.inl h))
      · have h : SKSharp.Long.Exterior.Mixed w := by
          unfold SKSharp.Long.Exterior.Mixed
          exact ⟨S, k, T, hF, s, r, y, hu.diff.symm, Or.inr ⟨hy, hI⟩, key y hy.exterior⟩
        exact Or.inr (Or.inr (Or.inl h))
      · have hdx := key x hx.exterior
        have hdy := key y hy.exterior
        by_cases hxy : exteriorDeparture 0 S x = exteriorDeparture 0 S y
        · by_cases ho : exteriorDeparture 0 S x = w.f.old
          · have h : SKSharp.Long.Exterior.Prescribed w := by
              unfold SKSharp.Long.Exterior.Prescribed SKSharp.Long.Exterior.Earlier
              exact ⟨S, k, T, hF, r, s, x, y, hu.diff, hx, hy, ho, by rw [← hxy]; exact ho⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · have h : SKSharp.Long.Exterior.Repeated w := by
              unfold SKSharp.Long.Exterior.Repeated SKSharp.Long.Exterior.Earlier
              exact ⟨S, k, T, hF, r, s, x, y, hu.diff, hx, hy, hxy, hdx.resolve_left ho⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · have h : SKSharp.Long.Exterior.Separate w := by
            unfold SKSharp.Long.Exterior.Separate SKSharp.Long.Exterior.Earlier
              SKSharp.Long.Exterior.Lateral
            exact ⟨S, k, T, hF, r, s, x, y, hu.diff, hx, hy, hxy, hdx, hdy⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have h : SKSharp.Long.Exterior.Idle w := by
        unfold SKSharp.Long.Exterior.Idle
        exact Or.inr ⟨S, k, T, hF, hu⟩
      exact Or.inl h
  · have h : SKSharp.Long.Exterior.Idle w := by
      unfold SKSharp.Long.Exterior.Idle
      exact Or.inl hσ
    exact Or.inl h

end

end SKSharp.Long.Proofs
