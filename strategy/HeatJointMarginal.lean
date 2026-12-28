module
public import HeatJointProduct
public import HeatPruneGeometry

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed

variable {S X : Type}

def restrictAssignment {L M : Finset X} (h : L ⊆ M) (a : Assignment S M) : Assignment S L :=
  fun x => a ⟨x.val,h x.property⟩

def readAssignment [Inhabited S] {L : Finset X} (a : Assignment S L) (x : X) : S :=
  if hx : x ∈ L then a ⟨x,hx⟩ else default

theorem read_mem [Inhabited S] {L : Finset X} (a : Assignment S L) {x : X} (hx : x ∈ L) :
    readAssignment a x = a ⟨x,hx⟩ := dite_eq_left hx

theorem read_restrict [Inhabited S] {L M : Finset X} (h : L ⊆ M) (a : Assignment S M)
    {x : X} (hx : x ∈ L) : readAssignment (restrictAssignment h a) x = readAssignment a x := by
  rw [read_mem _ hx,read_mem _ (h hx)]
  rfl

theorem assignmentInsert_restrict {L : Finset X} {x : X} (hx : x ∉ L)
    (a : Assignment S (insert x L)) : (assignmentInsert L hx a).2 =
      restrictAssignment (fun _ h => Finset.mem_insert_of_mem h) a := rfl

namespace Cascade

variable {I : Type} [Fintype S] [Nonempty S] [Fintype I]

theorem jointMoment_insert_ignore (d : Cascade S I X) (L : Finset X) {x : X} (hx : x ∉ L)
    (F : Assignment S L → ℝ) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hocc : (labels n A).count x = 1) (hobs : d.observation x = fun _ => 1) (H : FiniteStateField S) :
    d.jointMoment (insert x L) (fun a => F ((assignmentInsert L hx a).2)) n u A H =
      d.jointMoment L F n u A H := by
  let E := assignmentInsert (S := S) L hx
  unfold jointMoment
  rw [← E.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let e := d.observe (indicatorObs d.observation L a)
  have hOne : e.observation x = (fun _ => 1) := by
    simp [e,observe,indicatorObs,hx,hobs]
  have hE : e.changeMark x (fun _ => 1) = e := by
    unfold changeMark
    rw [← hOne,Function.update_eq_self]
    rfl
  have hEq (σ : S) : (d.observe (indicatorObs d.observation (insert x L) (E.symm (σ,a)))) =
      e.changeMark x (stateIndicator σ) := by
    rw [indicatorObs_insert d.observation L hx]
    change d.observe (Function.update (indicatorObs d.observation L (E (E.symm (σ,a))).2)
      x (stateIndicator (E (E.symm (σ,a))).1)) = _
    rw [E.apply_symm_apply]
    rfl
  simp only [hEq,show ∀ σ : S, (assignmentInsert L hx (E.symm (σ,a))).2 = a from
    fun σ => congrArg Prod.snd (E.apply_symm_apply (σ,a)),← Finset.mul_sum]
  congr 1
  have hs := e.value_change_stateSum x (fun _ => 1) n u A hocc H
  rw [hE] at hs
  simpa only [one_mul,← stateIndicator_apply] using hs.symm

theorem jointMoment_prune (d : Cascade S I X) (L : Finset X) (F : Assignment S L → ℝ)
    (keep : X → Prop) (hkeep : ∀ x ∈ L, keep x) (hobs : ∀ x, ¬keep x → d.observation x = fun _ => 1)
    (n : ℕ) (u : ℝ) (A : Tree X n) (H : FiniteStateField S) :
    d.jointMoment L F n u A H = d.jointMoment L F n u (prune keep n A) H := by
  unfold jointMoment
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply value_prune
  intro x hx σ
  have hx' : x ∉ L := fun hm => hx (hkeep x hm)
  simp [observe,indicatorObs,hx',hobs x hx]

theorem jointMoment_const_one (d : Cascade S I X) (L : Finset X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hocc : ∀ x ∈ L, (labels n A).count x = 1) (hobs : ∀ x, d.observation x = fun _ => 1)
    (hu : n = 0 → u = 1) (H : FiniteStateField S) :
    d.jointMoment L (fun _ => 1) n u A H = Real.exp (u*d.potential n H) := by
  rw [d.jointMoment_one L n u A hocc (fun x _ => hobs x) H,
    d.value_prune (fun _ => False) (fun x _ σ => congrFun (hobs x) σ),prune_no_names,d.value_empty n u H hu]

end Cascade
end
end SKSharp.Heat
