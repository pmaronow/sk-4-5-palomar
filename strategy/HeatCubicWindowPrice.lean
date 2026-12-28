module
public import HeatRankMass
public import HeatCubicWindow

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

open ChoiceChart

variable {X : Type}

set_option maxHeartbeats 1900000 in

theorem runPositive_forkPotential_product (v : CompactWeights) [IsFiniteMeasure v.free]
    (hm : v.free.real univ≤1) (hw : ∀ q,v.right q∈Icc (0:ℝ) 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (s : ℕ)
    (hs : T.size+2*l.length ≤ s) (f g : ClockLevel → ℝ) (hf : ∀ q,0≤f q) (hg : ∀ q,0≤g q)
    (hi : Integrable f v.free) (hj : Integrable g v.free) (hij : Integrable (fun q => f q*g q) v.free)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (F : CompactTree X → ℝ) (hF : ∀ U,0≤F U)
    (hP : ∀ U,F U≤forkPotential f B U*forkPotential g C U) :
    let E := ∫ q,f q ∂v.free
    let G := ∫ q,g q ∂v.free
    let M := ∫ q,f q*g q ∂v.free
    runPositive v a l T F≤(4*(s:ℝ)^2)^l.length*
      ((forkPotential f B T+l.length*E)*(forkPotential g C T+l.length*G)+l.length*M) := by
  let E := ∫ q,f q ∂v.free
  let G := ∫ q,g q ∂v.free
  let M := ∫ q,f q*g q ∂v.free
  have hE : 0≤E := integral_nonneg hf
  have hG : 0≤G := integral_nonneg hg
  have hM : 0≤M := integral_nonneg fun q => mul_nonneg (hf q) (hg q)
  let R := 4*(s:ℝ)^2
  have hR : 0≤R := by unfold R; positivity
  induction l generalizing T with
  | nil => simpa only [runPositive,List.length_nil,pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul] using hP T
  | cons x l ih =>
    let F' (U : CompactTree X) := if U.orderedForks ∧ U.occupied then runPositive v a l U F else 0
    have hF' (U : CompactTree X) : 0≤F' U := by
      unfold F'
      split
      · next h => exact runPositive_nonneg v hw a l U h.1 h.2 F hF
      · exact le_rfl
    have hEq : choosePositive v x a T (fun U => runPositive v a l U F)=choosePositive v x a T F' := by
      rw [← choiceCharts_sum,← choiceCharts_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro C hC
      obtain ⟨hd,hc⟩ := choiceCharts_supported v x a T ho hL C hC
      refine C.apply_congr v.free hd ?_
      cases C with
      | atom c U => exact (ite_eq_left ⟨hc.ordered,hc.occupied⟩).symm
      | edge d U => intro q hq; exact (ite_eq_left ⟨(hc q hq).ordered,(hc q hq).occupied⟩).symm
    let P := forkPotential f B T+l.length*E
    let Q := forkPotential g C T+l.length*G
    let K := l.length*M
    let H (q : Option ClockLevel) := R^l.length*((P+q.elim 0 f)*(Q+q.elim 0 g)+K)
    have hP₀ : 0≤P := add_nonneg (forkPotential_nonneg hf hB T) (by positivity)
    have hQ₀ : 0≤Q := add_nonneg (forkPotential_nonneg hg hC T) (by positivity)
    have hK : 0≤K := by unfold K; positivity
    have hH (q : Option ClockLevel) : 0≤H q := by
      cases q with
      | none => exact mul_nonneg (pow_nonneg hR _) (add_nonneg (mul_nonneg (add_nonneg hP₀ le_rfl) (add_nonneg hQ₀ le_rfl)) hK)
      | some q => exact mul_nonneg (pow_nonneg hR _) (add_nonneg (mul_nonneg (add_nonneg hP₀ (hf q)) (add_nonneg hQ₀ (hg q))) hK)
    have hExp (q : ClockLevel) : H (some q)=R^l.length*((P*Q+K)+P*g q+Q*f q+f q*g q) := by unfold H; simp only [Option.elim]; ring
    have hF₀ := (integrable_const (P*Q+K)).add (hj.const_mul P)
    have hF₁ := hF₀.add (hi.const_mul Q)
    have hF₂ := hF₁.add hij
    have hI : Integrable (fun q => H (some q)) v.free := (hF₂.const_mul _).congr (.of_forall fun q => (hExp q).symm)
    have hPrice := choosePositive_price v hw x a T ho hL F' hF' H hH hI ?_
    · change choosePositive v x a T (fun U => runPositive v a l U F) ≤ _
      rw [hEq]
      refine hPrice.trans ?_
      have hStep : (T.size:ℝ)≤ s := by exact_mod_cast (show T.size≤ s from le_trans (Nat.le_add_right _ _) hs)
      have he : price v.free H=R^l.length*((1+v.free.real univ)*(P*Q+K)+P*G+Q*E+M) := by
        unfold price
        simp_rw [hExp]
        have h₁ := integral_add hF₁ hij
        have h₂ := integral_add hF₀ (hi.const_mul Q)
        simp only [Pi.add_apply] at h₁ h₂
        rw [integral_const_mul,h₁,h₂,integral_add (integrable_const (P*Q+K)) (hj.const_mul P),
          integral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
        change R^l.length*((P+0)*(Q+0)+K)+ R^l.length*(v.free.real univ*(P*Q+K)+P*G+Q*E+M)=_
        ring
      have hInner : (1+v.free.real univ)*(P*Q+K)+P*G+Q*E+M≤2*((P+E)*(Q+G)+(K+M)) := by
        have h := mul_le_mul_of_nonneg_right (add_le_add_right hm 1) (by positivity : 0≤P*Q+K)
        nlinarith only [h,mul_nonneg hP₀ hG,mul_nonneg hQ₀ hE,mul_nonneg hE hG,hM]
      have hP₂ : price v.free H≤R^l.length*(2*((P+E)*(Q+G)+(K+M))) :=
        he.le.trans (mul_le_mul_of_nonneg_left hInner (pow_nonneg hR _))
      have hFac : 2*(T.size:ℝ)^2≤2*(s:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hStep _) (by norm_num)
      refine (mul_le_mul hFac hP₂ (price_nonneg v.free hH) (by positivity)).trans_eq ?_
      rw [List.length_cons,pow_succ,Nat.cast_add,Nat.cast_one]
      unfold P Q K R
      ring
    · intro q U hU
      unfold F'
      rw [ite_eq_left ⟨hU.ordered,hU.occupied⟩]
      have hUs : U.size+2*l.length ≤ s := by have := hU.size; simp only [List.length_cons] at hs; omega
      refine (ih U hU.ordered hU.occupied hUs).trans ?_
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR _)
      have hp : forkPotential f B U+l.length*E≤P+q.elim 0 f := by
        unfold P
        linarith only [hU.forkPotential_le hf B]
      have hq : forkPotential g C U+l.length*G≤Q+q.elim 0 g := by
        unfold Q
        linarith only [hU.forkPotential_le hg C]
      have hPq : 0≤P+q.elim 0 f := by cases q <;> exact add_nonneg hP₀ (by first | exact le_rfl | exact hf _)
      exact add_le_add_left (mul_le_mul hp hq (by positivity [forkPotential_nonneg hg hC U]) hPq) K

end
end SKSharp.Heat.CompactTree
