module
public import HeatSKOneRow

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

variable {S X : Type}

abbrev Assignment (S : Type) (L : Finset X) := (x : L) → S

def indicatorObs (obs : X → S → ℝ) (L : Finset X) (a : Assignment S L) (x : X) : S → ℝ :=
  if hx : x ∈ L then Cascade.stateIndicator (a ⟨x,hx⟩) else obs x

def assignmentInsert (L : Finset X) {x : X} (hx : x ∉ L) : Assignment S (insert x L) ≃ S×Assignment S L where
  toFun a := (a ⟨x,Finset.mem_insert_self _ _⟩,fun y => a ⟨y,Finset.mem_insert_of_mem y.property⟩)
  invFun p y := if he : y.val=x then p.1 else p.2 ⟨y,((Finset.mem_insert.mp y.property).resolve_left he)⟩
  left_inv a := by
    funext y
    by_cases h : y.val=x
    · simp only [dite_eq_left h]
      congr 1
      exact Subtype.ext h.symm
    · simp only [dite_eq_right h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext y
      have h : y.val ≠ x := fun he => hx (he ▸ y.property)
      simp only [dite_eq_right h]

theorem indicatorObs_insert (obs : X → S → ℝ) (L : Finset X) {x : X} (hx : x ∉ L)
    (a : Assignment S (insert x L)) :
    indicatorObs obs (insert x L) a = Function.update
      (indicatorObs obs L (assignmentInsert L hx a).2) x (Cascade.stateIndicator (assignmentInsert L hx a).1) := by
  funext y
  by_cases h : y=x
  · subst y
    simp [indicatorObs,assignmentInsert]
  · by_cases hy : y ∈ L
    · have hy' : y ∈ insert x L := Finset.mem_insert_of_mem hy
      simp [indicatorObs,assignmentInsert,h,hy,hy']
    · have hy' : y ∉ insert x L := fun hh => (Finset.mem_insert.mp hh).elim h hy
      simp [indicatorObs,h,hy,hy']

namespace SKRow.Schedule

open FourPapersCommon QuantitativePaper Signed

variable {n k : ℕ} (P : Schedule n k)

def jointValue (obs : X → Configuration (n+1) → ℝ) (L : Finset X)
    (F : Assignment (Configuration (n+1)) L → ℝ) (t : ℝ) (A : Tree X P.rootIndex)
    (H : FiniteStateField (Configuration (n+1))) : ℝ :=
  ∑ a, F a*P.rootValue (indicatorObs obs L a) t A H

def centeredJointTest (obs : X → Configuration (n+1) → ℝ) (L : Finset X)
    (F : Assignment (Configuration (n+1)) L → ℝ) (g : ℝ → ℝ) (t : ℝ) (x y : X)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1))) : ℝ :=
  ∑ a, F a*P.centeredRootTest (indicatorObs obs L a) g t x y B H

theorem joint_derivative_centered (obs : X → Configuration (n+1) → ℝ) (L : Finset X)
    (F : Assignment (Configuration (n+1)) L → ℝ) (g : ℝ → ℝ) {x y : X} (hxy : x ≠ y)
    (A : Tree X P.rootIndex) (hn : 0 < n) (hx : x ∉ labels P.rootIndex A) (hy : y ∉ labels P.rootIndex A)
    (hs : Supported (many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A) (fun B =>
      let j := pairHeight x y P.rootIndex B
      j ≠ 0 → P.scalarRate*P.clock (P.level j) = P.fieldRate*P.level j+P.alpha*g (P.level j)))
    (H : FiniteStateField (Configuration (n+1))) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun q => P.jointValue obs L F q A H)
      ((P.alpha/2)*many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A
        (fun B => P.centeredJointTest obs L F g t x y B H)) (Icc 0 1) t := by
  let M := many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A
  have hM : FiniteSum M := finite_many_pair P.mass x y P.rootIndex (P.mass P.rootIndex) A
  let K (a : Assignment (Configuration (n+1)) L) :=
    fun B => P.centeredRootTest (indicatorObs obs L a) g t x y B H
  have hd (a : Assignment (Configuration (n+1)) L) :
      HasDerivWithinAt (fun q => F a*P.rootValue (indicatorObs obs L a) q A H)
        (F a*((P.alpha/2)*M (K a))) (Icc 0 1) t :=
    (P.root_derivative_centered (indicatorObs obs L a) g hxy A hn hx hy hs H ht).const_mul _
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun a _ => hd a)
  apply hsum.congr_deriv
  change (∑ a, F a*((P.alpha/2)*M (K a))) = (P.alpha/2)*M (fun B => ∑ a, F a*K a B)
  rw [hM.sum]
  simp_rw [hM.mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem rootPairValue_update (obs : X → Configuration (n+1) → ℝ) (t : ℝ) (x y : X)
    (B : Tree X P.rootIndex) (H : FiniteStateField (Configuration (n+1)))
    (σ τ : Configuration (n+1)) :
    P.rootPairValue obs t x y B H σ τ = P.rootValue
      (Function.update (Function.update obs x (Cascade.stateIndicator σ)) y (Cascade.stateIndicator τ)) t B H := rfl

def extendPairTest (L : Finset X) (F : Assignment (Configuration (n+1)) L → ℝ) (g : ℝ)
    {x y : X} (hx : x ∉ insert y L) (hy : y ∉ L) (a : Assignment (Configuration (n+1)) (insert x (insert y L))) : ℝ :=
  let ax := assignmentInsert (insert y L) hx a
  let ay := assignmentInsert L hy ax.2
  F ay.2 * lastProduct ax.1 ay.1 * (overlap n (restConfiguration ax.1) (restConfiguration ay.1)-g)

theorem centeredJointTest_insert (obs : X → Configuration (n+1) → ℝ) (L : Finset X)
    (F : Assignment (Configuration (n+1)) L → ℝ) (g : ℝ → ℝ) (t : ℝ) {x y : X}
    (hx : x ∉ insert y L) (hy : y ∉ L) (B : Tree X P.rootIndex)
    (H : FiniteStateField (Configuration (n+1))) :
    P.centeredJointTest obs L F g t x y B H =
      let j := pairHeight x y P.rootIndex B
      if j=0 then 0 else P.jointValue obs (insert x (insert y L))
        (extendPairTest L F (g (P.level j)) hx hy) t B H := by
  let j := pairHeight x y P.rootIndex B
  have hxy : x ≠ y := fun he => hx (he ▸ Finset.mem_insert_self y L)
  by_cases hj : j=0
  · have hj' : pairHeight x y P.rootIndex B = 0 := hj
    simp [centeredJointTest,centeredRootTest,hj']
  · have hj' : pairHeight x y P.rootIndex B ≠ 0 := hj
    simp only [centeredJointTest,centeredRootTest,ite_eq_right hj',jointValue]
    let E : Assignment (Configuration (n+1)) (insert x (insert y L)) ≃
        Configuration (n+1) × (Configuration (n+1) × Assignment (Configuration (n+1)) L) :=
      (assignmentInsert (insert y L) hx).trans (Equiv.prodCongr (Equiv.refl _) (assignmentInsert L hy))
    rw [← E.symm.sum_comp,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro a _
    let A := E.symm (σ,τ,a)
    have hA : E A = (σ,τ,a) := E.apply_symm_apply _
    have hA₁ : (assignmentInsert (insert y L) hx A).1 = σ := congrArg Prod.fst hA
    have hA₂ : (assignmentInsert L hy (assignmentInsert (insert y L) hx A).2).1 = τ :=
      congrArg (fun p => p.2.1) hA
    have hA₃ : (assignmentInsert L hy (assignmentInsert (insert y L) hx A).2).2 = a :=
      congrArg (fun p => p.2.2) hA
    change F a * (lastProduct σ τ * (overlap n (restConfiguration σ) (restConfiguration τ)-g (P.level j)) *
      P.rootPairValue (indicatorObs obs L a) t x y B H σ τ) =
      extendPairTest L F (g (P.level j)) hx hy A * P.rootValue (indicatorObs obs _ A) t B H
    rw [rootPairValue_update, indicatorObs_insert obs (insert y L) hx,
      indicatorObs_insert obs L hy]
    simp only [extendPairTest,hA₁,hA₂,hA₃]
    rw [Function.update_comm hxy]
    ring

end SKRow.Schedule
end
end SKSharp.Heat
