module
public import SX.Expand.Statements.StrictBase

@[expose] public section

open Set
open SKUpper SKSharp.Heat
open scoped Classical

namespace SKSharp.Expand.Proofs

private theorem comb_avoidsWindow_of_le {X : Type} (B : Heat.Placement.Observations X)
    (l : Level) (hB : ∀ p ∈ B.map Prod.fst, p ≤ l) :
    (Heat.Placement.comb B).avoidsWindow (Ioo l 1) := by
  induction B with
  | nil => simp [Heat.Placement.comb, Heat.Spine.avoidsWindow]
  | cons z B ih =>
    obtain ⟨p,c,d⟩ := z
    have hp : p ≤ l := hB p (by simp)
    have hB' : ∀ q ∈ B.map Prod.fst, q ≤ l := by
      intro q hq
      apply hB q
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr hq
    have hnot : p ∉ Ioo l 1 := by
      intro hpwin
      exact (not_lt_of_ge hp) hpwin.1
    simp only [Heat.Placement.comb, Heat.Spine.avoidsWindow]
    refine ⟨hnot, ?_, ih hB', ?_⟩
    · simp [Heat.CompactForest.windowForks]
    · simp [Heat.CompactForest.windowForks]

public theorem StrictWindow : SKSharp.expStrictWindowStatement := by
  classical
  intro D hc j x hx
  change (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
    (∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0 : Level) 1 ∩ freeSupport D) at hx
  rcases hx with ⟨hpair, hsupport⟩
  have htime : x.2 ∈ Ioo (0 : Level) 1 ∩ freeSupport D := by
    apply hsupport x.2
    simp
  have hprev (i : Fin j) : x.1 i < x.2 := by
    exact (List.pairwise_append.mp hpair).2.2 _
      (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (by simp)
  have hφ := Heat.CompactRow.trialVarianceClock_properties D hc
  let q : Level := varianceMap D x.2
  have hq0 : (0 : Level) < q := by
    have h := hφ.2.1 htime.1.1
    rw [hφ.2.2.1] at h
    simpa [q] using h
  have hq1 : q < 1 := by
    have h := hφ.2.1 htime.1.2
    rw [hφ.2.2.2] at h
    simpa [q] using h
  let A : Finset Level := insert 0 (Finset.univ.image fun i : Fin j => varianceMap D (x.1 i))
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  let l : Level := A.max' hA
  have hlq : l < q := by
    have hmem : l ∈ A := Finset.max'_mem A hA
    have hbelow : ∀ z ∈ A, z < q := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz0 | hzimg
      · rw [hz0]
        exact hq0
      · rcases Finset.mem_image.mp hzimg with ⟨i, _, heq⟩
        rw [← heq]
        exact hφ.2.1 (hprev i)
    exact hbelow l hmem
  have hbound (i : Fin j) : varianceMap D (x.1 i) ≤ l := by
    apply Finset.le_max' A _
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hproj : (jointPast (varianceMap D ∘ x.1)).map Prod.fst =
      List.ofFn (fun i : Fin j => varianceMap D (x.1 i)) := by
    simp only [jointPast, List.map_ofFn]
    congr 1
  have hpast : ∀ p ∈ (jointPast (varianceMap D ∘ x.1)).map Prod.fst,
      p ≤ l := by
    intro p hp
    rw [hproj] at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hbound i
  refine ⟨l, ⟨hlq, hq1⟩, ?_⟩
  change (Heat.Placement.comb (jointPast (varianceMap D ∘ x.1))).avoidsWindow
    (Ioo l 1)
  exact comb_avoidsWindow_of_le _ l hpast

end SKSharp.Expand.Proofs
