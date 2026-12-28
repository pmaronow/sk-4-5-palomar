module
public import HeatCubicWeightStep
public import KCompactRunLinearSized

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

open ChoiceChart

variable {X : Type}

theorem run_abs_forkPotential (w : CompactWeights) [IsFiniteMeasure w.free]
    (he : w.left=w.right) (hm : w.free.real univ≤1) (hw : ∀ q,w.right q∈Icc (0:ℝ) 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (s : ℕ)
    (hs : T.size+2*l.length ≤ s) (f : ClockLevel → ℝ) (hf : ∀ q,0≤f q) (hi : Integrable f w.free)
    {B : ℝ} (hB : 0≤B) (F : CompactTree X → ℝ) (hP : ∀ U,|F U|≤forkPotential f B U) :
    |T.run w a l F|≤(4*(s:ℝ)^2)^l.length*(forkPotential f B T+l.length*(∫ q,f q ∂w.free)) := by
  simpa only [mul_zero,integral_zero,zero_add,add_zero,one_mul,mul_one,Finset.sum_const_zero,forkPotential]
    using (run_abs_forkPotential_product w he hm hw a l T ho hL s hs f (fun _ => 0) hf (fun _ => le_rfl)
      hi (integrable_const (0:ℝ)) (by simpa only [mul_zero] using (integrable_const (μ := w.free) (0:ℝ)))
      hB zero_le_one F (fun U => by simpa only [forkPotential,Finset.sum_const_zero,add_zero,mul_one] using hP U))

theorem bounded_one (w : CompactWeights) (he : w.left=w.right)
    (hm : w.free.real univ≤1) (hw : ∀ q,w.right q∈Icc (0:ℝ) 1) : w.Bounded 1 1 where
  b_nonneg := zero_le_one
  m_nonneg := zero_le_one
  left q := by rw [he,Real.norm_of_nonneg (hw q).1]; exact (hw q).2
  right q := by rw [Real.norm_of_nonneg (hw q).1]; exact (hw q).2
  free := hm

set_option maxHeartbeats 1800000 in

theorem run_weights_abs (w v : CompactWeights) [IsFiniteMeasure w.free] [IsFiniteMeasure v.free]
    (hν : w.free=v.free) (he : w.left=w.right) (he' : v.left=v.right)
    (hm : w.free.real univ≤1) (hw : ∀ q,w.right q∈Icc (0:ℝ) 1)
    (hv : ∀ q,v.right q∈Icc (0:ℝ) 1) (hW : Measurable w.right) (hV : Measurable v.right)
    (δ : ℝ) (hδ : 0≤δ) (hδR : ∀ q,|w.right q-v.right q|≤δ)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (s : ℕ)
    (hs : T.size+2*l.length ≤ s) (f : ClockLevel → ℝ) (hf : ∀ q,0≤f q) (hi : Integrable f w.free)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (F : CompactTree X → ℝ)
    (hF : TreeTestMeasurable (fun _ : Unit => F))
    (hFC : ∀ U,‖F U‖≤C) (hP : ∀ U,|F U|≤forkPotential f B U) :
    |T.run w a l F-T.run v a l F| ≤ (4*(s:ℝ)^2)^l.length*(l.length*δ)*
      (forkPotential f B T+l.length*(∫ q,f q ∂w.free)) := by
  let M := ∫ q,f q ∂w.free
  have hM : 0≤M := integral_nonneg hf
  let R := 4*(s:ℝ)^2
  have hR : 0≤R := by unfold R; positivity
  have hwB := bounded_one w he hm hw
  have hvB := bounded_one v he' (hν ▸ hm) hv
  have hwL : Measurable w.left := he ▸ hW
  have hvL : Measurable v.left := he' ▸ hV
  have hδL (q : ClockLevel) : |w.left q-v.left q|≤δ := by rw [he,he']; exact hδR q
  induction l generalizing T with
  | nil => simp only [run,sub_self,abs_zero,List.length_nil,Nat.cast_zero,zero_mul,mul_zero,le_rfl]
  | cons x l ih =>
    let H (U : CompactTree X) := U.run w a l F
    let L (U : CompactTree X) := U.run v a l F
    let P := forkPotential f B T+l.length*M
    have hP₀ : 0≤P := add_nonneg (forkPotential_nonneg hf hB T) (by positivity)
    let Q (q : Option ClockLevel) := R^l.length*(l.length*δ)*(P+q.elim 0 f)
    have hQ (q : Option ClockLevel) : 0≤Q q := by
      unfold Q
      have hPos : 0≤q.elim 0 f := by cases q <;> first | exact le_rfl | exact hf _
      positivity
    have hQi : Integrable (fun q => Q (some q)) w.free := ((integrable_const P).add hi).const_mul _
    have hStep : (T.size:ℝ) ≤ s := by
      exact_mod_cast (show T.size ≤ s from le_trans (Nat.le_add_right _ _) hs)
    have hLoc := choose_abs_price w he hw x a T ho hL (fun U => H U-L U) Q hQ hQi (fun q U hU => by
      have hUs : U.size+2*l.length ≤ s := by have := hU.size; simp only [List.length_cons] at hs; omega
      have hp : forkPotential f B U+l.length*M ≤ P+q.elim 0 f := by
        unfold P
        linarith only [hU.forkPotential_le hf B]
      exact (ih U hU.ordered hU.occupied hUs).trans
        (mul_le_mul_of_nonneg_left hp (by positivity : 0≤R^l.length*(l.length*δ))))
    have hHat := T.choose_weights_abs w v hν δ hδ hδL hδR x a ho hL L (R^l.length*P) (by positivity)
      (fun U hU => by
        have hUs : U.size+2*l.length ≤ s := by have := hU.size; simp only [List.length_cons] at hs; omega
        have hp : forkPotential f B U+l.length*M ≤ P := by
          have hh := hU.forkPotential_le hf B
          simp only [Option.elim,add_zero] at hh
          unfold P
          linarith only [hh]
        have hA := run_abs_forkPotential v he' hvB.free hv a l U hU.ordered hU.occupied s hUs f hf
          (hν ▸ hi) hB F hP
        rw [←hν] at hA
        exact hA.trans (mul_le_mul_of_nonneg_left hp (pow_nonneg hR _)))
    have hLinear : T.choose w x a (fun U => H U-L U)=T.choose w x a H-T.choose w x a L := by
      let e := compactRunEnvelope (1+1+1) C l.length (T.size+2)
      have e₀ : 0≤e := compactRunEnvelope_nonneg (by norm_num) hC _ _
      have He : ∀ U : CompactTree X,U.size≤T.size+2*([x] : List X).length → ‖H U‖≤e := fun U hU =>
        run_bound w hwB hC a l U F hFC (T.size+2) (by simpa only [List.length_singleton,mul_one] using hU)
      have Le : ∀ U : CompactTree X,U.size≤T.size+2*([x] : List X).length → ‖L U‖≤e := fun U hU =>
        run_bound v hvB hC a l U F hFC (T.size+2) (by simpa only [List.length_singleton,mul_one] using hU)
      exact CompactTree.run_static_sub_size w (A := e) (B := e) hwB e₀ e₀ hwL hW a [x] T H L
        (hF.run_each w hwL hW a l) (hF.run_each v hvL hV a l) He Le
    have hPrice : price w.free Q≤R^l.length*(l.length*δ)*(2*(P+M)) := by
      unfold price Q
      simp only [Option.elim,add_zero]
      rw [integral_const_mul,integral_add (integrable_const P) hi,integral_const,smul_eq_mul,←mul_add]
      have hh : P+(w.free.real univ*P+∫ q,f q ∂w.free) ≤ 2*(P+M) := by
        change P+ (w.free.real univ*P+M) ≤ _
        linarith only [mul_le_mul_of_nonneg_right hm hP₀,hM]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hS₀ : (0:ℝ)≤T.size := Nat.cast_nonneg _
    have hSz := pow_le_pow_left₀ hS₀ hStep 2
    have hMain₁ : 2*(T.size:ℝ)^2*price w.free Q≤R^l.length*(l.length*δ)*R*(P+M) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hSz (by norm_num)) hPrice (price_nonneg w.free hQ)
        (by positivity : 0≤(2:ℝ)*(s:ℝ)^2)).trans_eq ?_
      unfold R
      ring
    have hMain₂ : δ*(T.size:ℝ)^2*(R^l.length*P)≤R^l.length*δ*R*(P+M) := by
      have hC₁ : δ*(T.size:ℝ)^2≤δ*R := by
        apply mul_le_mul_of_nonneg_left _ hδ
        exact hSz.trans (by unfold R; nlinarith only [sq_nonneg (s:ℝ)])
      have hC₂ : R^l.length*P≤R^l.length*(P+M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM) (pow_nonneg hR _)
      exact (mul_le_mul hC₁ hC₂ (by positivity) (by positivity)).trans_eq (by ring)
    change |T.choose w x a H-T.choose v x a L|≤_
    rw [show T.choose w x a H-T.choose v x a L=
      T.choose w x a (fun U => H U-L U)+(T.choose w x a L-T.choose v x a L) by rw [hLinear]; ring]
    refine (abs_add_le _ _).trans ((add_le_add (hLoc.trans hMain₁) (hHat.trans hMain₂)).trans_eq ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    unfold P R M
    ring

end
end SKSharp.Heat.CompactTree
