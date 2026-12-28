module
public import HeatSKSchedule

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open QuantitativePaper Signed

variable {n k : ℕ} (P : Schedule n k)

def fieldDifference (j : ℕ) : ℝ := P.fieldRate*P.level j - P.scalarRate*P.clock (P.level j)

@[simp] theorem fieldDifference_root : P.fieldDifference P.rootIndex = 0 := by
  simp [fieldDifference,P.clock_zero]

theorem fieldDifference_leaf : P.fieldDifference 0 = -P.alpha := by
  simp only [fieldDifference,level_zero,P.clock_one,mul_one,scalarRate]
  ring

private theorem sum_clock_difference (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j-f (j+1)) = f a-f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih => rw [Finset.sum_Ico_succ_top h,ih]; ring

theorem variance_rate_below (j : ℕ) (hj : j < P.rootIndex) (i : Coord (n+1)) :
    P.variance true j i - P.variance false j i = rowRate (P.fieldDifference j-P.fieldDifference (j+1)) 0 i := by
  have hr : j ≠ P.rootIndex := hj.ne
  rcases i with i | i
  · by_cases hi : i = Fin.last n
    · simp only [variance,rowRate,fieldDifference,ite_eq_left hj,hi,Bool.true_eq_false,false_and,
        ite_false,true_and,ite_true]
      ring
    · simp [variance,rowRate,hj,hi]
  · cases i <;> simp [variance,rowRate,hr]

theorem variance_rate_root (i : Coord (n+1)) :
    P.variance true P.rootIndex i - P.variance false P.rootIndex i = rowRate 0 P.bondVariance i := by
  rcases i with i | i
  · simp [variance,rowRate]
  · cases i with
    | none => simp [variance,rowRate]
    | some i => by_cases hi : incident i <;> simp [variance,rowRate,hi]

theorem variance_rate_share {j : ℕ} (hj : j ≤ P.rootIndex) (i : Coord (n+1)) :
    (∑ m ∈ Finset.Ico j P.depth, (P.variance true m i-P.variance false m i)) =
      rowRate (P.fieldDifference j) P.bondVariance i := by
  change (∑ m ∈ Finset.Ico j (P.rootIndex+1), (P.variance true m i-P.variance false m i)) = _
  rw [Finset.sum_Ico_succ_top hj,P.variance_rate_root]
  have hsum : (∑ m ∈ Finset.Ico j P.rootIndex, (P.variance true m i-P.variance false m i)) =
      ∑ m ∈ Finset.Ico j P.rootIndex, rowRate (P.fieldDifference m-P.fieldDifference (m+1)) 0 i :=
    Finset.sum_congr rfl (fun m hm => P.variance_rate_below m (Finset.mem_Ico.mp hm).2 i)
  rw [hsum]
  rcases i with i | i
  · by_cases hi : i = Fin.last n
    · simp only [rowRate,hi,ite_true,add_zero,sum_clock_difference _ hj,fieldDifference_root,sub_zero]
    · simp [rowRate,hi]
  · cases i <;> simp [rowRate]

theorem covariance_contraction {j : ℕ} (hj : j ≤ P.rootIndex) (hn : 0 < n)
    (σ τ : Configuration (n+1)) :
    (∑ i : Coord (n+1), (∑ m ∈ Finset.Ico j P.depth, (P.variance true m i-P.variance false m i)/2) *
        feature i σ*feature i τ) =
      (lastProduct σ τ/2) * (P.fieldDifference j+P.alpha*overlap n (restConfiguration σ) (restConfiguration τ)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : P.alpha/(n:ℝ) = P.bondVariance := mul_div_cancel_left₀ _ hn'
  simp_rw [← Finset.sum_div,P.variance_rate_share hj,← hb]
  have hs (i : Coord (n+1)) : rowRate (P.fieldDifference j) (P.alpha/(n:ℝ)) i/2*feature i σ*feature i τ =
      (rowRate (P.fieldDifference j) (P.alpha/(n:ℝ)) i*feature i σ*feature i τ)/2 := by ring
  simp only [hs,← Finset.sum_div,rowRate_contraction hn]
  ring

theorem covariance_centered {j : ℕ} (hj : j ≤ P.rootIndex) (hn : 0 < n)
    (σ τ : Configuration (n+1)) (g : ℝ) (hg : P.scalarRate*P.clock (P.level j) =
      P.fieldRate*P.level j+P.alpha*g) :
    (∑ i : Coord (n+1), (∑ m ∈ Finset.Ico j P.depth, (P.variance true m i-P.variance false m i)/2) *
        feature i σ*feature i τ) =
      (P.alpha/2)*lastProduct σ τ*(overlap n (restConfiguration σ) (restConfiguration τ)-g) := by
  rw [P.covariance_contraction hj hn,fieldDifference,hg]
  ring

theorem covariance_diagonal (hn : 0 < n) (σ : Configuration (n+1)) :
    (∑ i : Coord (n+1), (∑ m ∈ Finset.Ico 0 P.depth, (P.variance true m i-P.variance false m i)/2) *
        feature i σ*feature i σ) = 0 := by
  rw [P.covariance_contraction (Nat.zero_le _) hn,P.fieldDifference_leaf,lastProduct_self,restOverlap_self hn]
  ring

end
end SKSharp.Heat.SKRow.Schedule
