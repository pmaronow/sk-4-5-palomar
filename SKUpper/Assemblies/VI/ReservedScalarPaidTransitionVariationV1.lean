module
public import SKUpper.Assemblies.VI.ReservedScalarPaidValidityV1
public import SKUpper.Assemblies.VI.ReservedScalarCutMomentVariationV1
import all SKUpper.Assemblies.VI.ReservedScalarCutTransitionV1

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped ENNReal BigOperators

namespace SKUpper.Route

def ScalarConnectedBlockVariation (D : Trial) (g : Couplings 1) (C : ℝ) : Prop :=
  ∀ (s : Set Level) (a b : Level) (L : List (ℝ → ℝ)),
    (∀ q ∈ s, a ≤ q ∧ q ≤ b) →
    (∀ F ∈ L, Measurable F ∧ ∀ x, |F x| ≤ 1) →
    ∀ x, eVariationOn (fun q =>
      scalarCutTransition D g a q (fun y =>
        (L.map (fun F => scalarCutTransition D g q b F y)).prod) x) s ≤
        ENNReal.ofReal (C * (L.length : ℝ)^2)

private theorem measurable_list_product {J : Type*} (L : List J) (f : J → ℝ → ℝ)
    (hf : ∀ j ∈ L, Measurable (f j)) : Measurable (fun x => (L.map (fun j => f j x)).prod) := by
  induction L with
  | nil => exact measurable_const
  | cons j L ih =>
    exact (hf j List.mem_cons_self).mul (ih (fun k hk => hf k (List.mem_cons_of_mem _ hk)))

private theorem abs_list_product_le_one {J : Type*} (L : List J) (f : J → ℝ)
    (hf : ∀ j ∈ L, |f j| ≤ 1) : |(L.map f).prod| ≤ 1 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons,List.prod_cons,abs_mul]
    exact (mul_le_mul_of_nonneg_right (hf j List.mem_cons_self) (abs_nonneg _)).trans
      (by simpa using ih (fun k hk => hf k (List.mem_cons_of_mem _ hk)))

theorem ScalarOccupiedForkTree.measurable_evalPaidInterval
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (ref : ℕ → Level)
    (lo hi : ℕ) (q : Level) (T : ScalarOccupiedForkTree) (a : Level) :
    Measurable (T.evalPaidInterval D g ref lo hi q a) := by
  induction T generalizing a with
  | terminal _ => exact ScalarOccupiedForkTree.measurable_eval D hR g ref _ a
  | fork d U V hU hV =>
    simp only [ScalarOccupiedForkTree.evalPaidInterval]
    split_ifs
    · exact measurable_scalarCutTransition D hR g a _ _ ((hU _).mul (hV _))
    · apply measurable_scalarCutTransition D hR g a q
      apply measurable_list_product
      intro W _
      exact measurable_scalarCutTransition D hR g q _ _ (W.measurable_eval D hR g ref _)
    · exact ScalarOccupiedForkTree.measurable_eval D hR g ref _ a

theorem ScalarOccupiedForkTree.abs_evalPaidInterval
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (ref : ℕ → Level)
    (lo hi : ℕ) (q : Level) (T : ScalarOccupiedForkTree) (a : Level)
    (valid : T.PaidIntervalValid ref lo hi q a) (x : ℝ) :
    |T.evalPaidInterval D g ref lo hi q a x| ≤ 1 := by
  induction T generalizing a x with
  | terminal n => exact ScalarOccupiedForkTree.abs_eval_le_one D hR g ref (.terminal n) a trivial x
  | fork d U V hU hV =>
    simp only [ScalarOccupiedForkTree.evalPaidInterval]
    by_cases hhi : hi < d
    · simp only [hhi,ite_true,ScalarOccupiedForkTree.PaidIntervalValid] at valid ⊢
      obtain ⟨ha,hu,hv⟩ := valid
      apply scalarCutTransition_abs_le_one D hR g a _ ha
      intro y
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hU _ hu y) (abs_nonneg _)).trans
        (by simpa using hV _ hv y)
    · by_cases hlo : lo ≤ d
      · simp only [hhi,hlo,ite_false,ite_true,ScalarOccupiedForkTree.PaidIntervalValid] at valid ⊢
        obtain ⟨ha,hb,htrail⟩ := valid
        apply scalarCutTransition_abs_le_one D hR g a _ ha
        intro y
        apply abs_list_product_le_one
        intro W hW
        exact scalarCutTransition_abs_le_one D hR g q _ hb _
          (W.abs_eval_le_one D hR g ref _ (htrail W hW)) y
      · simp only [ScalarOccupiedForkTree.PaidIntervalValid,hhi,hlo,ite_false] at valid ⊢
        exact ScalarOccupiedForkTree.abs_eval_le_one D hR g ref _ a valid x

private theorem cutTransition_product_variation
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (a b : Level)
    (hab : a ≤ b) (s : Set Level) (F G : Level → ℝ → ℝ)
    (hF : ∀ q ∈ s, Measurable (F q)) (hG : ∀ q ∈ s, Measurable (G q))
    (bF : ∀ q ∈ s, ∀ x, |F q x| ≤ 1) (bG : ∀ q ∈ s, ∀ x, |G q x| ≤ 1)
    (C : ℝ) (hC : 1 ≤ C) (m n : ℕ)
    (vF : ∀ x, eVariationOn (fun q => F q x) s ≤ ENNReal.ofReal (C * (m : ℝ)^2))
    (vG : ∀ x, eVariationOn (fun q => G q x) s ≤ ENNReal.ofReal (C * (n : ℝ)^2))
    (x : ℝ) :
    eVariationOn (fun q => scalarCutTransition D g a b (fun y => F q y * G q y) x) s ≤
      ENNReal.ofReal (C * ((m+n : ℕ) : ℝ)^2) := by
  by_cases emptyCount : m+n = 0
  · have em : m = 0 := by omega
    have en : n = 0 := by omega
    have uF (y : ℝ) : eVariationOn (fun q => F q y) s = 0 :=
      le_antisymm (by simpa only [em,Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
          mul_zero,ENNReal.ofReal_zero] using vF y) zero_le
    have uG (y : ℝ) : eVariationOn (fun q => G q y) s = 0 :=
      le_antisymm (by simpa only [en,Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
          mul_zero,ENNReal.ofReal_zero] using vG y) zero_le
    refine le_trans ?_ (show (0 : ℝ≥0∞) ≤ _ from zero_le)
    apply le_of_eq ((eVariationOn.eq_zero_iff _).2 ?_)
    intro q hq r hr
    have h₁ (y : ℝ) : F q y = F r y := edist_eq_zero.mp ((eVariationOn.eq_zero_iff _).1 (uF y) q hq r hr)
    have h₂ (y : ℝ) : G q y = G r y := edist_eq_zero.mp ((eVariationOn.eq_zero_iff _).1 (uG y) q hq r hr)
    have eq : (fun y => F q y * G q y) = (fun y => F r y * G r y) :=
      funext fun y => congrArg₂ (· * ·) (h₁ y) (h₂ y)
    rw [eq,edist_self]
  · let P := edgeEndpoint (responseScalarRow D) g a b (fun _ => x)
    let _ := scalarCutEndpoint_probability D hR g a b hab (fun _ => x)
    let pay : Bool → Level → (Fin 1 → ℝ) → ℝ
      | false, q, y => F q (y 0)
      | true, q, y => G q (y 0)
    have hm (j : Bool) (_ : j ∈ (Finset.univ : Finset Bool)) (q : Level) (hq : q ∈ s) :
        Measurable (pay j q) := by
      cases j
      · exact (hF q hq).comp (measurable_pi_apply 0)
      · exact (hG q hq).comp (measurable_pi_apply 0)
    have hb (j : Bool) (_ : j ∈ (Finset.univ : Finset Bool)) (q : Level) (hq : q ∈ s) (y : Fin 1 → ℝ) :
        |pay j q y| ≤ 1 := by
      cases j
      · exact bF q hq _
      · exact bG q hq _
    let c := C * (m : ℝ)^2 + C * (n : ℝ)^2
    have hc : 1 ≤ c := by
      have hn : 1 ≤ m^2+n^2 := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · have hn : 0 < n := by omega
          nlinarith
        · nlinarith
      have hs : (1 : ℝ) ≤ (m : ℝ)^2+(n : ℝ)^2 := by exact_mod_cast hn
      dsimp [c]
      rw [← mul_add]
      exact hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hs)
    have hv (y : Fin 1 → ℝ) : (∑ j : Bool, eVariationOn (fun q => pay j q y) s) ≤ ENNReal.ofReal c := by
      rw [Fintype.sum_bool,add_comm]
      change eVariationOn (fun q => F q (y 0)) s + eVariationOn (fun q => G q (y 0)) s ≤ _
      rw [show ENNReal.ofReal c = _ from ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add (vF (y 0)) (vG (y 0))
    have h := scalarCutMoment_variationV1 s (Finset.univ : Finset Bool) P (fun _ => 1)
      measurable_const (fun _ => by norm_num) pay hm hb c hc hv
    have same (q : Level) :
        (∫ y, (1 : ℝ) * ∏ j : Bool, pay j q y ∂P) =
          scalarCutTransition D g a b (fun y => F q y * G q y) x := by
      simp only [scalarCutTransition,one_mul,Fintype.prod_bool,pay,P,mul_comm (G q _) (F q _)]
    simp_rw [same] at h
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    rw [show C * ((m : ℝ)+(n : ℝ))^2 = c + 2*C*(m : ℝ)*(n : ℝ) by dsimp [c]; ring]
    exact le_add_of_nonneg_right (by positivity)

theorem ScalarOccupiedForkTree.evalPaidInterval_variation
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1)
    (C : ℝ) (hC : 1 ≤ C) (block : ScalarConnectedBlockVariation D g C)
    (ref : ℕ → Level) (lo hi : ℕ) (s : Set Level) (T : ScalarOccupiedForkTree) (a : Level)
    (valid : ∀ q ∈ s, T.PaidIntervalValid ref lo hi q a) (x : ℝ) :
    eVariationOn (fun q => T.evalPaidInterval D g ref lo hi q a x) s ≤
      ENNReal.ofReal (C * (T.paidFactorCount lo hi : ℝ)^2) := by
  by_cases live : s.Nonempty
  swap
  · have h : s = ∅ := Set.not_nonempty_iff_eq_empty.mp live
    simp [h]
  obtain ⟨q₀,hq₀⟩ := live
  induction T generalizing a x with
  | terminal n => simp [ScalarOccupiedForkTree.evalPaidInterval,eVariationOn]
  | fork d U V hU hV =>
    by_cases hhi : hi < d
    · simp only [ScalarOccupiedForkTree.evalPaidInterval,ScalarOccupiedForkTree.PaidIntervalValid,
        ScalarOccupiedForkTree.paidFactorCount,hhi,ite_true] at valid ⊢
      let F := fun q => U.evalPaidInterval D g ref lo hi q (ref d)
      let G := fun q => V.evalPaidInterval D g ref lo hi q (ref d)
      have vh (q : Level) (hq : q ∈ s) := valid q hq
      exact cutTransition_product_variation D hR g a (ref d) (vh q₀ hq₀).1 s F G
        (fun q _ => U.measurable_evalPaidInterval D hR g ref lo hi q _)
        (fun q _ => V.measurable_evalPaidInterval D hR g ref lo hi q _)
        (fun q hq y => U.abs_evalPaidInterval D hR g ref lo hi q _ (vh q hq).2.1 y)
        (fun q hq y => V.abs_evalPaidInterval D hR g ref lo hi q _ (vh q hq).2.2 y)
        C hC _ _ (fun y => hU _ (fun q hq => (vh q hq).2.1) y)
        (fun y => hV _ (fun q hq => (vh q hq).2.2) y) x
    · by_cases hlo : lo ≤ d
      · let T := ScalarOccupiedForkTree.fork d U V
        let b := T.fixedUpperCut ref lo
        let front := T.simultaneousFactors (fun j => decide (lo ≤ j))
        let L := front.map (fun U => U.eval D g ref b)
        simp only [ScalarOccupiedForkTree.PaidIntervalValid,hhi,hlo,ite_false,ite_true] at valid
        have hf (F : ℝ → ℝ) (hF : F ∈ L) : Measurable F ∧ ∀ x, |F x| ≤ 1 := by
          obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hF
          exact ⟨W.measurable_eval D hR g ref b,W.abs_eval_le_one D hR g ref b ((valid q₀ hq₀).2.2 W hW)⟩
        have hb := block s a b L (fun q hq => ⟨(valid q hq).1,(valid q hq).2.1⟩) hf x
        simpa only [ScalarOccupiedForkTree.evalPaidInterval,ScalarOccupiedForkTree.paidFactorCount,
          hhi,hlo,ite_false,ite_true,L,List.map_map,List.length_map,Function.comp_def,front,b,T] using hb
      · simp [ScalarOccupiedForkTree.evalPaidInterval,hhi,hlo,eVariationOn]

end SKUpper.Route
