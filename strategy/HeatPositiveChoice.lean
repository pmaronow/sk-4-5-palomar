module
public import HeatVariationLimit
public import SpineSupport

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

variable {X : Type}

mutual

  def choosePositive (w : CompactWeights) (x : X) (a : ClockLevel) :
      CompactTree X → (CompactTree X → ℝ) → ℝ
    | .leaf M, f => f (.leaf (x ::ₘ M)) + ∫ q in Ioc a 1, f (branchAt q x (.leaf M)) ∂w.free
    | .fork q cs, f => chooseForestPositive w x q cs (fun ds => f (.fork q ds)) +
        ((cs.length:ℝ)-1)*w.right q*f (.fork q (.cons (twig x) cs)) +
        ∫ r in Ioo a q, f (branchAt r x (.fork q cs)) ∂w.free

  def chooseForestPositive (w : CompactWeights) (x : X) (a : ClockLevel) :
      CompactForest X → (CompactForest X → ℝ) → ℝ
    | .nil, _ => 0
    | .cons T ts, f => choosePositive w x a T (fun U => f (.cons U ts)) +
        chooseForestPositive w x a ts (fun us => f (.cons T us))
end

def runPositive (w : CompactWeights) (a : ClockLevel) : List X → CompactTree X → (CompactTree X → ℝ) → ℝ
  | [], T, f => f T
  | x::xs, T, f => choosePositive w x a T (fun U => runPositive w a xs U f)

def forestParity (ts : CompactForest X) : ℝ := (-1:ℝ)^ts.leafCount

theorem parity_mul_self (T : CompactTree X) : T.parity*T.parity=1 := by
  rw [parity,← pow_add,← two_mul,pow_mul]
  simp

theorem forestParity_mul_self (ts : CompactForest X) : forestParity ts*forestParity ts=1 := by
  rw [forestParity,← pow_add,← two_mul,pow_mul]
  simp

theorem parity_branchAt (q : ClockLevel) (x : X) (T : CompactTree X) :
    (branchAt q x T).parity = -T.parity := by
  change (-1:ℝ)^(T.leafCount+(1+0)) = -(-1:ℝ)^T.leafCount
  simp [pow_succ]

theorem parity_insertFork (q : ClockLevel) (x : X) (cs : CompactForest X) :
    (CompactTree.fork q (.cons (twig x) cs)).parity = -(CompactTree.fork q cs).parity := by
  change (-1:ℝ)^(1+cs.leafCount) = -(-1:ℝ)^cs.leafCount
  simp [pow_add]

theorem forestParity_cons (T : CompactTree X) (ts : CompactForest X) :
    forestParity (.cons T ts) = T.parity * forestParity ts := by
  unfold forestParity parity
  exact pow_add (-1) _ _

mutual
  theorem choosePositive_eq (w : CompactWeights) (hw : w.left=w.right) (x : X) (a : ClockLevel)
      (T : CompactTree X) (f : CompactTree X → ℝ) :
      choosePositive w x a T f = T.parity * choose w x a T (fun U => U.parity*f U) := by
    cases T with
    | leaf A =>
      rw [choosePositive,choose]
      simp_rw [parity_branchAt,neg_mul,integral_neg]
      simp only [parity,leafCount,pow_one]
      rw [integral_const_mul]
      ring
    | fork q cs =>
      rw [choosePositive,choose,hw]
      have h := chooseForestPositive_eq w hw x q cs (fun ds => f (.fork q ds))
      change chooseForestPositive w x q cs (fun ds => f (.fork q ds)) =
        (CompactTree.fork q cs).parity * chooseChildren w x q cs (fun ds => (CompactTree.fork q ds).parity*f (.fork q ds)) at h
      have he : (∫ r in Ioo a q, (branchAt r x (.fork q cs)).parity * f (branchAt r x (.fork q cs)) ∂w.free) =
          -(CompactTree.fork q cs).parity*(∫ r in Ioo a q, f (branchAt r x (.fork q cs))∂w.free) := by
        simp_rw [parity_branchAt]
        rw [integral_const_mul]
      rw [h,he,parity_insertFork]
      have hb := parity_mul_self (.fork q cs)
      generalize (CompactTree.fork q cs).parity = b at hb ⊢
      have h₁ (F : ℝ) : b*((w.right q-(cs.length:ℝ)*w.right q)*(-b*F)) =
          ((cs.length:ℝ)-1)*w.right q*F := by
        linear_combination -(w.right q-(cs.length:ℝ)*w.right q)*F*hb
      have h₂ (F : ℝ) : b*(-b*F) = -F := by linear_combination -F*hb
      rw [mul_sub,mul_add,h₁,h₂]
      ring
  termination_by structural T

  theorem chooseForestPositive_eq (w : CompactWeights) (hw : w.left=w.right) (x : X) (a : ClockLevel)
      (ts : CompactForest X) (f : CompactForest X → ℝ) :
      chooseForestPositive w x a ts f = forestParity ts * chooseChildren w x a ts (fun us => forestParity us*f us) := by
    cases ts with
    | nil => simp only [chooseForestPositive,chooseChildren,mul_zero]
    | cons T ts =>
      rw [chooseForestPositive,chooseChildren,choosePositive_eq w hw,chooseForestPositive_eq w hw]
      simp_rw [forestParity_cons]
      have h₁ : (fun U => U.parity * forestParity ts * f (.cons U ts)) =
          (fun U => forestParity ts * (U.parity * f (.cons U ts))) := by funext U; ring
      have h₂ : (fun us => T.parity * forestParity us * f (.cons T us)) =
          (fun us => T.parity * (forestParity us * f (.cons T us))) := by funext U; ring
      rw [h₁,h₂,choose_mulConst,chooseForest_mulConst]
      have hT := parity_mul_self T
      have ht := forestParity_mul_self ts
      ring_nf
      rw [pow_two,pow_two,hT,ht]
      ring
  termination_by structural ts
end

theorem runPositive_eq (w : CompactWeights) (hw : w.left=w.right) (a : ClockLevel) (l : List X)
    (T : CompactTree X) (f : CompactTree X → ℝ) :
    runPositive w a l T f = T.parity * T.run w a l (fun U => U.parity*f U) := by
  induction l generalizing T with
  | nil => rw [runPositive,run,← mul_assoc,parity_mul_self,one_mul]
  | cons x xs ih =>
    rw [runPositive,choosePositive_eq w hw,run]
    apply congrArg (T.parity * ·)
    congr 1
    funext U
    rw [ih,← mul_assoc,parity_mul_self,one_mul]

theorem variation_eq_runPositive (w : CompactWeights) (hw : w.left=w.right) (l : List X)
    (T : CompactTree X) (f : CompactTree X → ℝ) : T.variation w l f = runPositive w 0 l T f :=
  (runPositive_eq w hw 0 l T f).symm

end
end SKSharp.Heat.CompactTree
