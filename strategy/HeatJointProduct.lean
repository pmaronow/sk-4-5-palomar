module
public import HeatJoint
public import HeatSKProduct

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper Signed

namespace Cascade

variable {S I X : Type} [Fintype S] [Fintype I]

def jointMoment (d : Cascade S I X) (L : Finset X) (F : Assignment S L → ℝ)
    (n : ℕ) (u : ℝ) (A : Tree X n) (H : FiniteStateField S) : ℝ :=
  ∑ a, F a*(d.observe (indicatorObs d.observation L a)).value n u A H

variable [Nonempty S]

theorem jointMoment_one (d : Cascade S I X) (L : Finset X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hocc : ∀ x ∈ L, (labels n A).count x = 1) (hobs : ∀ x ∈ L, d.observation x = fun _ => 1)
    (H : FiniteStateField S) : d.jointMoment L (fun _ => 1) n u A H = d.value n u A H := by
  induction L using Finset.induction_on with
  | empty =>
    unfold jointMoment
    have h : ∀ a : Assignment S (∅ : Finset X), indicatorObs d.observation ∅ a = d.observation := by
      intro a
      funext x
      simp [indicatorObs]
    let _ : Unique (Assignment S (∅ : Finset X)) :=
      { default := fun x => False.elim (Finset.notMem_empty x.val x.property)
        uniq := fun a => funext fun x => False.elim (Finset.notMem_empty x.val x.property) }
    rw [Fintype.sum_unique]
    simp only [h,one_mul]
    rfl
  | insert x L hx ih =>
    let E := assignmentInsert (S := S) L hx
    unfold jointMoment
    rw [← E.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    have hOcc : (labels n A).count x = 1 := hocc x (Finset.mem_insert_self _ _)
    have hObs : d.observation x = fun _ => 1 := hobs x (Finset.mem_insert_self _ _)
    have hv (a : Assignment S L) : (d.observe (indicatorObs d.observation L a)).observation x = fun _ => 1 := by
      simp [indicatorObs,hx,observe,hObs]
    have hfun (a : Assignment S L) (σ : S) :
        d.observe (indicatorObs d.observation (insert x L) (E.symm (σ,a))) =
          (d.observe (indicatorObs d.observation L a)).changeMark x (stateIndicator σ) := by
      rw [indicatorObs_insert d.observation L hx]
      change d.observe (Function.update (indicatorObs d.observation L (E (E.symm (σ,a))).2) x
        (stateIndicator (E (E.symm (σ,a))).1)) = _
      rw [E.apply_symm_apply]
      rfl
    have hsum (a : Assignment S L) :
        (∑ σ : S, ((d.observe (indicatorObs d.observation L a)).changeMark x (stateIndicator σ)).value n u A H) =
          (d.observe (indicatorObs d.observation L a)).value n u A H := by
      let e := d.observe (indicatorObs d.observation L a)
      have ht : e.changeMark x (fun _ => 1) = e := by
        unfold changeMark
        rw [← hv a,Function.update_eq_self]
        rfl
      have hs := e.value_change_stateSum x (fun _ => 1) n u A hOcc H
      rw [ht] at hs
      simpa only [one_mul,← stateIndicator_apply] using hs.symm
    simp only [one_mul,hfun,hsum]
    simpa only [jointMoment,one_mul] using
      ih (fun x hx => hocc x (Finset.mem_insert_of_mem hx)) (fun x hx => hobs x (Finset.mem_insert_of_mem hx))

end Cascade

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {X : Type}

def productAssignment (L : Finset X) : Assignment (Configuration (n+1)) L ≃
    Assignment (Configuration n) L × Assignment Bool L where
  toFun a := (fun x => restConfiguration (a x),fun x => a x (Fin.last n))
  invFun p := fun x => (spinProduct n).symm (p.1 x,p.2 x)
  left_inv a := funext fun x => (spinProduct n).symm_apply_apply (a x)
  right_inv p := by
    apply Prod.ext <;> funext x
    · exact congrArg Prod.fst ((spinProduct n).apply_symm_apply (p.1 x,p.2 x))
    · exact congrArg Prod.snd ((spinProduct n).apply_symm_apply (p.1 x,p.2 x))

theorem product_indicator (old : X → Configuration n → ℝ) (last : X → Bool → ℝ) (L : Finset X)
    (a : Assignment (Configuration (n+1)) L) (x : X) (σ : Configuration (n+1)) :
    indicatorObs (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) L a x σ =
      indicatorObs old L ((productAssignment (n := n) L a).1) x (restConfiguration σ)*
      indicatorObs last L ((productAssignment (n := n) L a).2) x (σ (Fin.last n)) := by
  by_cases hx : x ∈ L
  · let z := a ⟨x,hx⟩
    by_cases h : σ=z
    · dsimp only [z] at h
      simp [indicatorObs,hx,Cascade.stateIndicator,h,productAssignment]
    · by_cases hr : restConfiguration σ=restConfiguration z
      · have hs : σ (Fin.last n) ≠ z (Fin.last n) := fun he =>
          h ((spinProduct n).injective (Prod.ext hr he))
        dsimp only [z] at h hs
        simp [indicatorObs,hx,Cascade.stateIndicator,h,hs,productAssignment]
      · dsimp only [z] at h hr
        simp [indicatorObs,hx,Cascade.stateIndicator,h,hr,productAssignment]
  · simp only [indicatorObs,dite_eq_right hx]

theorem jointValue_zero_product (old : X → Configuration n → ℝ) (last : X → Bool → ℝ) (L : Finset X)
    (F : Assignment (Configuration n) L → ℝ) (G : Assignment Bool L → ℝ) (A : Tree X P.rootIndex) :
    P.jointValue (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) L
      (fun a => F ((productAssignment (n := n) L a).1)*G ((productAssignment (n := n) L a).2)) 0 A 0 =
    (P.oldCascade old).jointMoment L F P.depth (P.mass P.rootIndex) (A ::ₘ 0) 0 *
      (P.scalarCascade last).jointMoment L G P.depth (P.mass P.rootIndex) (A ::ₘ 0) 0 := by
  let E := productAssignment (n := n) L
  unfold jointValue Cascade.jointMoment
  rw [← E.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let c := E.symm (a,b)
  have hc : E c = (a,b) := E.apply_symm_apply _
  have hc₁ : (E c).1 = a := congrArg Prod.fst hc
  have hc₂ : (E c).2 = b := congrArg Prod.snd hc
  change (F (E c).1 * G (E c).2) * P.rootValue
       (indicatorObs (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) L c) 0 A 0 = _
  have hp : indicatorObs (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) L c =
      fun x z => indicatorObs old L a x (restConfiguration z)*indicatorObs last L b x (z (Fin.last n)) := by
    funext x z
    have hh := product_indicator old last L c x z
    change _ = indicatorObs old L (E c).1 x (restConfiguration z)*indicatorObs last L (E c).2 x (z (Fin.last n)) at hh
    rw [hc₁,hc₂] at hh
    exact hh
  rw [hc₁,hc₂,hp,rootValue,P.independent_product _ _ _ _ _ (fun h => by change k+3=0 at h; omega)]
  change F a*G b*(((P.oldCascade (indicatorObs old L a)).value _ _ _ _) *
    ((P.scalarCascade (indicatorObs last L b)).value _ _ _ _)) = F a *
      ((P.oldCascade (indicatorObs old L a)).value _ _ _ _) *
        (G b*((P.scalarCascade (indicatorObs last L b)).value _ _ _ _))
  ring

end SKRow.Schedule
end
end SKSharp.Heat
