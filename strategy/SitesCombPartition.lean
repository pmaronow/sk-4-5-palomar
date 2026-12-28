module
public import SitesCombTerms

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section
open CompactShape CompactRow MarkedNames Cavity Thermal

lemma combPool_congr (pool : Labels) (k : ℕ) {f g : Labels → ℝ}
    (h : ∀ A, A.card=k → f A=g A) : poolAverage pool k f = poolAverage pool k g := by
  unfold poolAverage
  congr 1
  exact Finset.sum_congr rfl (fun A hA => h A (Finset.mem_powersetCard.mp hA).2)

lemma combPool_add (pool : Labels) (k : ℕ) (f g : Labels → ℝ) :
    poolAverage pool k (fun A => f A+g A) = poolAverage pool k f+poolAverage pool k g := by
  simp only [poolAverage,Finset.sum_add_distrib,mul_add]

lemma combPool_scale (pool : Labels) (k : ℕ) (c : ℝ) (f : Labels → ℝ) :
    poolAverage pool k (fun A => c*f A) = c*poolAverage pool k f := by
  rw [poolAverage,← Finset.mul_sum,poolAverage]
  ring

variable {n : ℕ} {O : Type} [Fintype O]
  (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n) (a b : O)
  (G : (O → Configuration D.N) → ℝ) (T : CompactTree (Name O)) (p : Level) (pool : Labels)

def combBaseResponse : ℝ :=
  scalarFactor Q D.profile.val (pair a b) ∅ T *
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => G (old w))

omit [Fintype O] in
theorem combTaylor_zero :
    combTaylorTerm D ht Q a b G T pool 0 = combBaseResponse D ht Q a b G T := by
  simp only [combTaylorTerm,poolAverage,Finset.powersetCard_zero,Finset.sum_singleton,
    Nat.choose_zero_right,Nat.cast_one,inv_one,one_mul,Finset.card_empty,pow_zero,Nat.factorial_zero,div_one]
  simp only [combBaseResponse,productResponse,tags,Finset.toList_empty,List.flatMap_nil,
    CompactTree.run,productMoment,Finset.prod_empty,mul_one]

omit [Fintype O] in
theorem combTaylor_one :
    combTaylorTerm D ht Q a b G T pool 1 =
      combLinear D ht Q a b G T p pool+combLinearTie D ht Q a b G T p pool := by
  unfold combTaylorTerm combLinear combLinearTie
  rw [← mul_add,← combPool_add,← combPool_scale]
  simp only [Nat.factorial_one,Nat.cast_one,div_one]
  apply combPool_congr
  intro A hA
  have hs := combMark_single hA
  rw [hA,pow_one]
  have h : productResponse D ht Q G (pair a b) T A =
      linearResponse D ht Q G (pair a b) T (combMark A) :=
    (congrArg (productResponse D ht Q G (pair a b) T) hs).trans
      (productResponse_singleton Q D ht G (pair a b) T (combMark A))
  rw [h]
  ring

set_option maxHeartbeats 1450000 in
theorem combTaylor_two (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (ho : T.orderedForks) (hNames : T.labels=(active (O:=O) ∅).val)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    let Q := ofTrial D hn hρ clock
    combTaylorTerm D hρ.1 Q a b G T pool 2 =
      combZeroCurrent D hρ.1 Q a b G T p pool+combOneCurrent D hρ.1 Q a b G T p pool+
        combTwoCurrent D hρ.1 Q a b G T p pool := by
  intro Q
  have hL (w : O → Bool) : |pair a b w| ≤ 1 := (pair_abs a b w).le
  obtain ⟨C,hC,hG⟩ := finite_bound G
  have hG' (w : O → Configuration D.N) : ‖G w‖≤C := by simpa only [Real.norm_eq_abs] using hG w
  let B (x y : Bool) (A : Labels) :=
    combGateResponse D hρ.1 Q a b G T p (combMark A) (combMark (A.erase (combMark A))) x y
  let V (A : Labels) :=
    offResponse D hρ.1 Q a b G (combMark A) (combMark (A.erase (combMark A))) p T
  have hSplit (A : Labels) (hA : A.card=2) :
      productResponse D hρ.1 Q G (pair a b) T A =
        (V A+(B false true A+B true false A))+B true true A := by
    obtain ⟨hi,hEq⟩ := combMark_pair hA
    let i := combMark A
    let j := combMark (A.erase i)
    have hh := productResponse_partition D hρ.1 Q G hC hG' (pair a b) hL T ho p i j
    dsimp only at hh
    have he (x y : Bool) :
        gatedProductRun D hρ.1 Q G (pair a b) {i,j} p [pairClockGate i x,pairClockGate j y] T
          (tags marks {i,j}) = combGateResponse D hρ.1 Q a b G T p i j x y := by
      unfold combGateResponse
      apply gatedProductRun_perm D hn hN hρ clock hν G hC hG' (pair a b) hL _ p hp₀ hp₁ _
        (gates_pair_mem i j x y) T ho hNames rfl
      cases x <;> cases y <;>
        first | exact tags_pair_perm i j hi | exact (tags_pair_perm i j hi).trans List.perm_append_comm
    have h' : productResponse D hρ.1 Q G (pair a b) T A =
        (V A+B false true A)+(B true false A+B true true A) := by

      change productResponse D hρ.1 Q G (pair a b) T A =
        (offResponse D hρ.1 Q a b G i j p T+combGateResponse D hρ.1 Q a b G T p i j false true)+
        (combGateResponse D hρ.1 Q a b G T p i j true false+combGateResponse D hρ.1 Q a b G T p i j true true)
      refine (congrArg (productResponse D hρ.1 Q G (pair a b) T) hEq).trans (hh.trans ?_)
      rw [he false true,he true false,he true true]
      rfl
    linarith only [h']
  unfold combTaylorTerm combZeroCurrent combOneCurrent combTwoCurrent
  simp only [Nat.factorial_succ,Nat.factorial_zero,Nat.mul_one]
  change poolAverage pool 2 (fun A => (Q.alpha/2)^A.card*productResponse D hρ.1 Q G (pair a b) T A)/2 =
    Q.alpha^2/8*poolAverage pool 2 V+
      Q.alpha^2/8*poolAverage pool 2 (fun A => B false true A+B true false A)+
      Q.alpha^2/8*poolAverage pool 2 (B true true)
  rw [← mul_add,← mul_add,← combPool_add,← combPool_add]
  have h : poolAverage pool 2 (fun A => (Q.alpha/2)^A.card*productResponse D hρ.1 Q G (pair a b) T A) =
      (Q.alpha/2)^2*poolAverage pool 2 (fun A => (V A+(B false true A+B true false A))+B true true A) := by
    rw [← combPool_scale]
    exact combPool_congr pool 2 (fun A hA => by rw [hA,hSplit A hA])
  rw [h]
  ring

end
end SKSharp.Heat.Sites
