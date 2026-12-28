module
public import HeatRelativeTransfer

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed

namespace Cascade

variable {S X I : Type} [Fintype S] [Nonempty S] [Fintype I]

theorem jointMoment_restrict (d : Cascade S I X) {M L : Finset X} (h : M ⊆ L)
    (F : Assignment S M → ℝ) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hocc : ∀ x ∈ L, (labels n A).count x = 1) (hobs : ∀ x, d.observation x = fun _ => 1)
    (H : FiniteStateField S) :
    d.jointMoment L (fun a => F (restrictAssignment h a)) n u A H = d.jointMoment M F n u A H := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases he : L = M
    · subst L
      rfl
    have hn : ¬ L ⊆ M := fun hs => he (Finset.Subset.antisymm hs h)
    change ¬ ∀ x ∈ L, x ∈ M at hn
    push Not at hn
    obtain ⟨x,hxL,hxM⟩ := hn
    let V := L.erase x
    have hx : x ∉ V := Finset.notMem_erase _ _
    have hV : M ⊆ V := fun y hy => Finset.mem_erase.mpr ⟨fun e => hxM (e ▸ hy),h hy⟩
    have hVL : V ⊆ L := Finset.erase_subset _ _
    have hind := ih V (Finset.erase_ssubset hxL) hV (fun y hy => hocc y (hVL hy))
    have hd : insert x V = L := Finset.insert_erase hxL
    have hocc' : (labels n A).count x = 1 := hocc x hxL
    have hstep := d.jointMoment_insert_ignore V hx (fun a => F (restrictAssignment hV a)) n u A hocc' (hobs x) H
    have hrewrite (L' : Finset X) (h' : M ⊆ L') : L'=insert x V →
        d.jointMoment L' (fun a => F (restrictAssignment h' a)) n u A H =
          d.jointMoment V (fun a => F (restrictAssignment hV a)) n u A H := by
      rintro rfl
      have heq : (fun a => F (restrictAssignment h' a)) =
          (fun a => F (restrictAssignment hV ((assignmentInsert V hx a).2))) := by
        funext a
        rw [assignmentInsert_restrict]
        rfl
      rw [heq]
      exact hstep
    exact (hrewrite L h hd.symm).trans hind

end Cascade

namespace SKRow.Schedule

open QuantitativePaper

variable {n k : ℕ} (P : Schedule n k) {X : Type}

theorem jointValue_restrict {M L : Finset X} (h : M ⊆ L) (F : Assignment (Configuration (n+1)) M → ℝ)
    (A : Tree X P.rootIndex) (hocc : ∀ x ∈ L, (labels P.rootIndex A).count x = 1) (ζ : ℝ) :
    P.jointValue (fun _ _ => 1) L (fun a => F (restrictAssignment h a)) ζ A 0 =
      P.jointValue (fun _ _ => 1) M F ζ A 0 := by
  rw [P.jointValue_eq_jointMoment,P.jointValue_eq_jointMoment]
  exact (P.actualCascade _ ζ).jointMoment_restrict h F _ _ _
    (fun x hx => by simpa only [P.root_labels] using hocc x hx) (fun _ => rfl) 0

theorem jointValue_finsetSum {L : Finset X} {J : Type} (s : Finset J)
    (F : J → Assignment (Configuration (n+1)) L → ℝ) (A : Tree X P.rootIndex) (ζ : ℝ) :
    P.jointValue (fun _ _ => 1) L (fun a => ∑ j ∈ s, F j a) ζ A 0 =
      ∑ j ∈ s, P.jointValue (fun _ _ => 1) L (F j) ζ A 0 := by
  unfold jointValue
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

end SKRow.Schedule
end
end SKSharp.Heat
