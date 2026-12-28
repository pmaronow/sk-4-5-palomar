module
public import UQScalarArm

@[expose] public section

open MeasureTheory Set Paper SKSharp.Heat SKSharp.Scalar SKSharp.Thermal
open scoped Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

variable {X : Type} {n : ℕ}

def assignedChildRun (w : CompactWeights) (q : ClockLevel) :
    List (Fin n × X) → (Fin n → CompactTree X) → ((Fin n → CompactTree X) → ℝ) → ℝ
  | [], T, F => F T
  | (i,x)::p, T, F =>
    (T i).choose w x q (fun U => assignedChildRun w q p (Function.update T i U) F)

def childNames (i : Fin n) (p : List (Fin n × X)) : List X :=
  p.filterMap (fun j => if j.1 = i then some j.2 else none)

theorem assignedChildRun_one_sum (w : CompactWeights) (q : ClockLevel)
    (T : Fin n → CompactTree X) (x : X) (F : CompactForest X → ℝ) :
    (∑ i, assignedChildRun w q [(i,x)] T (fun U => F (indexedForest U))) =
      CompactTree.chooseChildren w x q (indexedForest T) F := by
  rw [chooseChildren_indexed]
  rfl

private theorem prod_after_single_update (T : Fin n → CompactTree X)
    (G : (i : Fin n) → CompactTree X → ℝ) (i : Fin n) (U : CompactTree X) :
    (∏ j, G j (Function.update T i U j)) = G i U *
      ∏ j ∈ Finset.univ.erase i, G j (T j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  apply congrArg (fun z : ℝ => G i U*z)
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem assignedChildRun_product (w : CompactWeights) (q : ClockLevel) (p : List (Fin n × X))
    (T : Fin n → CompactTree X) (f : (i : Fin n) → CompactTree X → ℝ) :
    assignedChildRun w q p T (fun U => ∏ j, f j (U j)) =
      ∏ j, (T j).run w q (childNames j p) (f j) := by
  induction p generalizing T with
  | nil => simp [assignedChildRun,childNames,CompactTree.run]
  | cons e p ih =>
    obtain ⟨i,x⟩ := e
    let G (j : Fin n) (U : CompactTree X) := U.run w q (childNames j p) (f j)
    let C := ∏ j ∈ Finset.univ.erase i, G j (T j)
    have hEq : (fun U => assignedChildRun w q p (Function.update T i U) (fun V => ∏ j, f j (V j))) =
        fun U => C*G i U := by
      ext U
      rw [ih]
      exact (prod_after_single_update T G i U).trans (mul_comm _ _)
    rw [assignedChildRun,hEq,CompactTree.choose_mulConst]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hI : childNames i ((i,x)::p) = x::childNames i p := by
      simp [childNames]
    rw [hI,CompactTree.run]
    have hRest : (∏ j ∈ Finset.univ.erase i, (T j).run w q (childNames j ((i,x)::p)) (f j)) = C := by
      apply Finset.prod_congr rfl
      intro j hj
      have hn := (Finset.ne_of_mem_erase hj).symm
      have he : childNames j ((i,x)::p) = childNames j p := by simp [childNames,hn]
      rw [he]
    rw [hRest]
    exact mul_comm _ _

theorem exteriorChild_two_choices_at_indexedFork (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ QuantitativePaper.scalarFloor s) (q : ClockLevel)
    (T : Fin n → CompactTree X) (i : Fin n) (keep : X → Bool)
    (old x y : X) (hT : T i = .twig old)
    (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true) (v : ℝ) :
    let a := parisiCDF μ q
    let m := scalarMagnetization β μ q v
    assignedChildRun (nativeScalarWeights μ s) q [(i,x),(i,y)] T
      (fun U => maskedScalarTree β μ q keep (indexedFork q U) v) =
      (a*parisiHessian β μ (q,v)+a^2*m^2)*
        (∏ j ∈ Finset.univ.erase i, maskedScalarTree β μ q keep (T j) v) := by
  intro a m
  simp_rw [maskedTree_indexedFork β hβ μ q keep]
  rw [assignedChildRun_product (nativeScalarWeights μ s) q [(i,x),(i,y)] T
    (fun _ V => maskedScalarTree β μ q keep V v), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hI : childNames i [(i,x),(i,y)] = [x,y] := by simp [childNames]
  rw [hI,hT,exteriorTwig_two_choices β hβ μ s hs hμ q keep old x y hOld hx hy v]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne := (Finset.ne_of_mem_erase hj).symm
  simp only [childNames,List.filterMap_cons,hne,ite_false,List.filterMap_nil,CompactTree.run]

theorem abs_exteriorChild_two_choices_at_indexedFork (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ QuantitativePaper.scalarFloor s) (q : ClockLevel)
    (T : Fin n → CompactTree X) (i : Fin n) (keep : X → Bool)
    (old x y : X) (hT : T i = .twig old)
    (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true) (v : ℝ) :
    |assignedChildRun (nativeScalarWeights μ s) q [(i,x),(i,y)] T
      (fun U => maskedScalarTree β μ q keep (indexedFork q U) v)| ≤ parisiCDF μ q := by
  rw [exteriorChild_two_choices_at_indexedFork β hβ μ s hs hμ q T i keep old x y hT hOld hx hy v]
  have hA := exteriorTwig_two_choices_between β hβ μ s hs hμ q keep old x y hOld hx hy v
  rw [exteriorTwig_two_choices β hβ μ s hs hμ q keep old x y hOld hx hy v] at hA
  rw [abs_mul,abs_of_nonneg hA.1,Finset.abs_prod]
  apply (mul_le_of_le_one_right hA.1 ?_).trans hA.2
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ =>
    (scalarTreeValue_control β μ (selectTreeMarks keep (T j)) q).2 v

end
end SKSharp.UpperFlank
