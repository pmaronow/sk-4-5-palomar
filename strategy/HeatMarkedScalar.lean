module
public import HeatMarkedTests

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open Signed MarkedNames

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

def scalarMoment (L : (O → Bool) → ℝ) (t : P.MarkTree O) : Cavity.ScalarMoment :=
  fun b U => P.scalarRoot (labels P.rootIndex t).toFinset (fun a => lastPart L b U (readAssignment a)) t / P.scalarZ O

theorem scalarMoment_eq (L : (O → Bool) → ℝ) {A : Cavity.Labels} {t : P.MarkTree O}
    (ht : valid P.rootIndex A t) (b : Bool) (U : Cavity.Labels) :
    P.scalarMoment L t b U = P.scalarRoot (active A) (fun a => lastPart L b U (readAssignment a)) t / P.scalarZ O := by
  rw [scalarMoment,present_eq ht]

omit [Fintype O] in
theorem lastPart_false_empty (L : (O → Bool) → ℝ) (z : Name O → Bool) : lastPart L false ∅ z = 1 := by
  simp [lastPart]

theorem scalarMoment_norm (L : (O → Bool) → ℝ) {A : Cavity.Labels} {t : P.MarkTree O}
    (ht : valid P.rootIndex A t) : P.scalarMoment L t false ∅ = 1 := by
  rw [P.scalarMoment_eq L ht]
  simp only [lastPart_false_empty,P.scalarRoot_one ht,div_self (P.scalarZ_pos (O := O)).ne']

theorem scalarRoot_prune {A : Cavity.Labels} (F : Assignment Bool (active (O := O) A) → ℝ)
    {t s : P.MarkTree O}
    (hp : prune (fun x => x ∈ active A) P.rootIndex t = prune (fun x => x ∈ active A) P.rootIndex s) :
    P.scalarRoot (active A) F t = P.scalarRoot (active A) F s := by
  let d := P.scalarCascade (X := Name O) (fun _ _ => 1)
  let keep := fun x => x ∈ active (O := O) A
  have hm (u : P.MarkTree O) :
      d.jointMoment (active A) F P.depth (P.mass P.rootIndex) (u ::ₘ 0) 0 =
        d.jointMoment (active A) F P.depth (P.mass P.rootIndex) (prune keep P.depth (u ::ₘ 0)) 0 :=
    d.jointMoment_prune (active A) F keep (fun _ h => h) (fun _ _ => rfl) _ _ _ _
  unfold scalarRoot
  change d.jointMoment (active A) F P.depth (P.mass P.rootIndex) (t ::ₘ 0) 0 =
    d.jointMoment (active A) F P.depth (P.mass P.rootIndex) (s ::ₘ 0) 0
  have hprune : prune keep (P.rootIndex+1) (t ::ₘ 0) = prune keep (P.rootIndex+1) (s ::ₘ 0) := by
    rw [prune,prune,trim_cons,trim_cons]
    rw [show prune keep P.rootIndex t = prune keep P.rootIndex s from hp]
  rw [hm t,hm s,hprune]

theorem scalarRoot_ignore_name (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels) (B : Finset (Name O))
    (hU : active (O := O) U ⊆ B) (t : P.MarkTree O) {x : Name O} (hx : x ∉ B)
    (hocc : (labels P.rootIndex t).count x = 1) :
    P.scalarRoot (insert x B) (fun a => lastPart L b U (readAssignment a)) t =
      P.scalarRoot B (fun a => lastPart L b U (readAssignment a)) t := by
  let d := P.scalarCascade (X := Name O) (fun _ _ => 1)
  let F (a : Assignment Bool B) := lastPart L b U (readAssignment a)
  have htest (a : Assignment Bool (insert x B)) : lastPart L b U (readAssignment a) = F ((assignmentInsert B hx a).2) := by
    apply lastPart_congr L b U
    intro z hz
    rw [assignmentInsert_restrict]
    exact (read_restrict (fun _ h => Finset.mem_insert_of_mem h) a (hU hz)).symm
  unfold scalarRoot
  rw [show (fun a : Assignment Bool (insert x B) => lastPart L b U (readAssignment a)) = _ from funext htest]
  change d.jointMoment (insert x B) (fun a => F ((assignmentInsert B hx a).2)) _ _ _ _ = d.jointMoment B F _ _ _ _
  apply d.jointMoment_insert_ignore B hx F
  · rw [P.root_labels]
    exact hocc
  · rfl

theorem scalarMoment_preserved (L : (O → Bool) → ℝ) {A : Cavity.Labels} {t s : P.MarkTree O}
    (ht : valid P.rootIndex A t) {i : ℕ} (hi : i ∉ A) (hs : valid P.rootIndex (insert i A) s)
    (hp : prune (fun x => x ∈ active A) P.rootIndex s = prune (fun x => x ∈ active A) P.rootIndex t)
    (b : Bool) {U : Cavity.Labels} (hU : U ⊆ A) :
    P.scalarMoment L s b U = P.scalarMoment L t b U := by
  rw [P.scalarMoment_eq L hs b U,P.scalarMoment_eq L ht b U,active_insert]
  have hx : mark (O := O) i false ∉ active A := by simpa only [active_mark] using hi
  have hy : mark (O := O) i true ∉ active A := by simpa only [active_mark] using hi
  have hxy : mark (O := O) i false ∉ insert (mark (O := O) i true) (active A) := by simp [mark_distinct,hx]
  have hoccx := count_valid hs ((active_mark (insert i A) i false).mpr (Finset.mem_insert_self _ _))
  have hoccy := count_valid hs ((active_mark (insert i A) i true).mpr (Finset.mem_insert_self _ _))
  have hsub : active (O := O) U ⊆ active A := active_mono hU
  rw [P.scalarRoot_ignore_name L b U _ (fun _ hz => Finset.mem_insert_of_mem (hsub hz)) s hxy hoccx,
    P.scalarRoot_ignore_name L b U _ hsub s hy hoccy,P.scalarRoot_prune _ hp]

theorem W_factor (F : (O → QuantitativePaper.Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (b : Bool) {A U : Cavity.Labels} {t : P.MarkTree O} (ht : valid P.rootIndex A t) (hU : U ⊆ A) :
    P.W F L b A U t 0 = P.scalarMoment L t b U * P.W F L false A ∅ t 0 := by
  rw [P.W_zero_product F L b A U hU t,P.W_zero_product F L false A ∅ (Finset.empty_subset _) t,
    P.scalarMoment_eq L ht]
  simp only [lastPart_false_empty,P.scalarRoot_one ht]
  field_simp [(P.scalarZ_pos (O := O)).ne']

end
end SKSharp.Heat.SKRow.Schedule
