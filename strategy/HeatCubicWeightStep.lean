module
public import HeatCubicSparse

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open CompactTree ChoiceChart

variable {X : Type}

theorem CompactTree.choose_abs_price (w : CompactWeights) (he : w.left=w.right)
    (hw : ∀ q,w.right q∈Icc (0:ℝ) 1)
    (x : X) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
    (f : CompactTree X → ℝ) (E : Option ClockLevel → ℝ) (hE : ∀ q,0≤E q)
    (hI : Integrable (fun q => E (some q)) w.free)
    (h : ∀ q U,ChoiceResult x a T q U → |f U|≤E q) :
    |T.choose w x a f|≤(2*(T.size:ℝ)^2)*price w.free E := by
  have H := choosePositive_abs_price w hw x a T ho hL (fun U => U.parity*f U) E hE hI
    (fun q U hU => by simpa only [abs_mul,abs_parity,one_mul] using h q U hU)
  rw [choosePositive_eq w he,abs_mul,abs_parity,one_mul] at H
  simpa only [← mul_assoc,parity_mul_self,one_mul] using H

mutual

  theorem CompactTree.choose_weights_abs (w v : CompactWeights) (hν : w.free=v.free)
      (δ : ℝ) (hδ : 0≤δ) (hδL : ∀ q,|w.left q-v.left q|≤δ) (hδR : ∀ q,|w.right q-v.right q|≤δ)
      (x : X) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
      (F : CompactTree X → ℝ) (B : ℝ) (hB : 0≤B)
      (hF : ∀ U,ChoiceResult x a T none U → |F U|≤B) :
      |T.choose w x a F-T.choose v x a F|≤δ*(T.size:ℝ)^2*B := by
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose,hν,sub_self,abs_zero]
      positivity
    | fork q cs =>
      let L (w : CompactWeights) := w.left q-(cs.length:ℝ)*w.right q
      let Y := CompactTree.fork q (.cons (twig x) cs)
      let G (ds : CompactForest X) := F (.fork q ds)
      have he : (CompactTree.fork q cs).choose w x a F-(CompactTree.fork q cs).choose v x a F =
          (chooseChildren w x q cs G-chooseChildren v x q cs G)+(L w-L v)*F Y := by
        simp only [CompactTree.choose,hν,L,Y,G]
        ring
      have hChild := CompactForest.choose_weights_abs w v hν δ hδ hδL hδR x q cs ho hL.2 G B hB
        (fun ds hd hne => hF _ (hd.fork hne))
      have hLen : (cs.length:ℝ)≤cs.size := by exact_mod_cast cs.length_le_size
      have hLen₀ : (0:ℝ)≤cs.length := Nat.cast_nonneg _
      have hc : |L w-L v|≤δ*((cs.size:ℝ)+1) := by
        unfold L
        rw [show w.left q-(cs.length:ℝ)*w.right q-(v.left q-(cs.length:ℝ)*v.right q)=
          (w.left q-v.left q)-(cs.length:ℝ)*(w.right q-v.right q) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_of_nonneg hLen₀]
        have H := add_le_add (hδL q) (mul_le_mul hLen (hδR q) (abs_nonneg _) (Nat.cast_nonneg _))
        exact H.trans_eq (by ring)
      have hY : |F Y|≤B := hF _ (choiceResult_atFork x a q ho hL)
      have hCoeff : |(L w-L v)*F Y|≤δ*((cs.size:ℝ)+1)*B := by
        rw [abs_mul]
        exact mul_le_mul hc hY (abs_nonneg _) (by positivity)
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add hChild hCoeff).trans ?_)
      simp only [CompactTree.size,Nat.cast_add,Nat.cast_one]
      have hS : (0:ℝ)≤cs.size := Nat.cast_nonneg _
      have H : (cs.size:ℝ)^2+((cs.size:ℝ)+1)≤(1+(cs.size:ℝ))^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg hδ hB)]
  termination_by structural T

  theorem CompactForest.choose_weights_abs (w v : CompactWeights) (hν : w.free=v.free)
      (δ : ℝ) (hδ : 0≤δ) (hδL : ∀ q,|w.left q-v.left q|≤δ) (hδR : ∀ q,|w.right q-v.right q|≤δ)
      (x : X) (a : ClockLevel) (cs : CompactForest X) (ho : orderedForest a cs) (hL : cs.occupied)
      (F : CompactForest X → ℝ) (B : ℝ) (hB : 0≤B)
      (hF : ∀ U,ForestChoiceResult x a cs none U → U.length≠0 → |F U|≤B) :
      |chooseChildren w x a cs F-chooseChildren v x a cs F|≤δ*(cs.size:ℝ)^2*B := by
    cases cs with
    | nil => simp only [chooseChildren,sub_self,abs_zero,CompactForest.size,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,zero_mul,le_rfl]
    | cons T ts =>
      have hT := CompactTree.choose_weights_abs w v hν δ hδ hδL hδR x a T ho.2.1 hL.1
        (fun U => F (.cons U ts)) B hB (fun U hU => hF _ (hU.left ho hL.2) (by simp [CompactForest.length]))
      have hts := CompactForest.choose_weights_abs w v hν δ hδ hδL hδR x a ts ho.2.2 hL.2
        (fun U => F (.cons T U)) B hB (fun U hU _ => hF _ (hU.right ho hL.1) (by simp [CompactForest.length]))
      simp only [chooseChildren,add_sub_add_comm,CompactForest.size,Nat.cast_add]
      refine (abs_add_le _ _).trans ((add_le_add hT hts).trans ?_)
      have H : (T.size:ℝ)^2+(ts.size:ℝ)^2≤((T.size:ℝ)+(ts.size:ℝ))^2 := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.size) (Nat.cast_nonneg (α := ℝ) ts.size)]
      nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg hδ hB)]
  termination_by structural cs
end

end
end SKSharp.Heat
