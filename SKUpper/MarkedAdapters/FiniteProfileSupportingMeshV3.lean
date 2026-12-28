module
public import SKUpper.MarkedAdapters.FiniteProfileNativeCellsV3
import all SKUpper.Marked.PotentialComparisonMesh
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private sortedGrid sortedGrid_antitone sortedGrid_zero sortedGrid_last sortedGrid_reindex from
  SKUpper.Marked.PotentialComparisonMesh

theorem retainedProfile_supportingMeshV3 {k : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (G : OriginalTree k) (n : ℕ) :
    ∃ (q : ℕ → Level) (d : ℕ) (e : ℕ → ℕ), Antitone q ∧ q 0 = 1 ∧ q d = 0 ∧
      e 0 = 0 ∧ e G.depth = d ∧ (∀ j < G.depth, e j ≤ e (j+1)) ∧
      (∀ j ≤ G.depth, q (e j) = (M.tree G n).level j) ∧
      ∀ j < d, Disjoint (range (M.round n)) (Ioo (q (j+1)) (q j)) := by
  let S : Finset Levelᵒᵈ := (M.finite n).toFinset.image OrderDual.toDual
  have hMem (z : Level) : OrderDual.toDual z ∈ S ↔ z ∈ range (M.round n) := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
      have hvz : v = z := he
      exact hvz ▸ ((Set.Finite.mem_toFinset _).mp hv)
    · intro h
      exact Finset.mem_image.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr h, rfl⟩
  have hTop : OrderDual.toDual (1 : Level) ∈ S := (hMem 1).2 ⟨1,M.one n⟩
  have hBottom : OrderDual.toDual (0 : Level) ∈ S := (hMem 0).2 ⟨0,M.zero n⟩
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_,hTop⟩
  let q := sortedGrid S hS
  let d := S.card-1
  have hq : Antitone q := sortedGrid_antitone S hS
  have lower (v : Levelᵒᵈ) (_ : v ∈ S) : (0 : Level) ≤ OrderDual.ofDual v := v.property.1
  have h0 : q 0 = 1 := sortedGrid_zero S hS hTop
  have hd : q d = 0 := sortedGrid_last S hS 0 hBottom lower
  let J := M.tree G n
  have hJ (j : ℕ) (_ : j ≤ G.depth) : OrderDual.toDual (J.level j) ∈ S :=
    (hMem _).2 ⟨G.level j,rfl⟩
  obtain ⟨e,e₀,ed,hMono,hEq⟩ := sortedGrid_reindex S hS J.level G.depth J.schedule.1 0
    J.schedule.2.1 J.schedule.2.2 hJ lower
  refine ⟨q,d,e,hq,h0,hd,e₀,ed,hMono,hEq,?_⟩
  intro j hj
  apply Set.disjoint_left.mpr
  intro z hz hs
  let O := S.orderIsoOfFin rfl
  let i := O.symm ⟨OrderDual.toDual z,(hMem z).2 hz⟩
  have hi : i.val ≤ d := by
    have hlt := i.isLt
    change i.val ≤ S.card-1
    omega
  have heq : q i.val = z := by
    have he : (⟨min i.val (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩ : Fin S.card) = i :=
      Fin.ext (min_eq_left hi)
    unfold q sortedGrid
    rw [he]
    exact congrArg (fun v : S => OrderDual.ofDual v.val) (O.apply_symm_apply _)
  have lo : j < i.val := by
    by_contra! h
    exact hs.2.not_ge (by simpa only [heq] using hq h)
  have hi' : i.val < j+1 := by
    by_contra! h
    exact hs.1.not_ge (by simpa only [heq] using hq h)
  omega

end SKUpper.Marked
