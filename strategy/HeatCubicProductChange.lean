module
public import HeatCubicMovingArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {m : MeasurableSpace Ω} {I : Type*}

theorem memLp_product_top (A : Finset I) (F : I → Ω → ℝ) (hF : ∀ i∈A,MemLp (F i) ⊤ P) :
    MemLp (fun z => ∏ i ∈ A,F i z) ⊤ P := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (memLp_const (μ := P) (p := ⊤) (1:ℝ))
  | insert i A hi ih =>
    simpa only [Finset.prod_insert hi] using
      ((hF i (Finset.mem_insert_self _ _)).fun_mul (r := ⊤) (ih fun j hj => hF j (Finset.mem_insert_of_mem hj)))

omit mΩ [IsFiniteMeasure P] in
theorem measurable_product (A : Finset I) (F : I → Ω → ℝ) (hF : ∀ i∈A,StronglyMeasurable[m] (F i)) :
    StronglyMeasurable[m] (fun z => ∏ i ∈ A,F i z) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (stronglyMeasurable_const : StronglyMeasurable[m] (fun _ : Ω => (1:ℝ)))
  | insert i A hi ih =>
    have e : (fun z => ∏ j ∈ insert i A,F j z)=F i*(fun z => ∏ j ∈ A,F j z) := by
      funext z
      simp only [Finset.prod_insert hi,Pi.mul_apply]
    rw [e]
    exact (hF i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

def incrementProduct (S A : Finset I) (F G : I → Ω → ℝ) (z : Ω) : ℝ :=
  (∏ i ∈ A,(F i z-G i z))*(∏ i ∈ S\A,G i z)

theorem incrementProduct_memLp (S A : Finset I) (F G : I → Ω → ℝ)
    (hF : ∀ i,MemLp (F i) ⊤ P) (hG : ∀ i,MemLp (G i) ⊤ P) :
    MemLp (incrementProduct S A F G) ⊤ P :=
  (memLp_product_top A (fun i z => F i z-G i z) (fun i _ => (hF i).sub (hG i))).fun_mul (r := ⊤)
    (memLp_product_top (S\A) G (fun i _ => hG i))

set_option backward.isDefEq.respectTransparency false in

theorem conditional_product_change (hm : m ≤ mΩ) (S : Finset I)
    (F G : I → Ω → ℝ) (W : Ω → ℝ) (hF : ∀ i,MemLp (F i) ⊤ P) (hG : ∀ i,MemLp (G i) ⊤ P)
    (hW : StronglyMeasurable[m] W) (hWb : MemLp W ⊤ P) (hGm : ∀ i,StronglyMeasurable[m] (G i))
    (hTower : ∀ i,P[F i|m]=ᵐ[P] G i) :
    (∫ z,W z*((∏ i ∈ S,F i z)-(∏ i ∈ S,G i z)) ∂P) =
      ∑ A ∈ S.powerset with 2≤A.card,∫ z,W z*incrementProduct S A F G z ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  let h (A : Finset I) (z : Ω) := W z*incrementProduct S A F G z
  let J (A : Finset I) := ∫ z,h A z ∂P
  have hI (A : Finset I) : Integrable (h A) P := by
    have H : MemLp (incrementProduct S A F G) ⊤ P := incrementProduct_memLp (P := P) S A F G hF hG
    exact (hWb.fun_mul (r := ⊤) H).integrable le_top
  have hprod (z : Ω) : (∏ i ∈ S,F i z)= ∑ A ∈ S.powerset,incrementProduct S A F G z := by
    simpa only [incrementProduct,sub_add_cancel] using
      (Finset.prod_add (fun i => F i z-G i z) (fun i => G i z) S)
  have h0 (z : Ω) : h ∅ z=W z*(∏ i ∈ S,G i z) := by simp only [h,incrementProduct,Finset.prod_empty,Finset.sdiff_empty,one_mul]
  have hAlg (z : Ω) : W z*((∏ i ∈ S,F i z)-(∏ i ∈ S,G i z)) = (∑ A ∈ S.powerset,h A z)-h ∅ z := by
    rw [hprod,mul_sub,Finset.mul_sum,h0]
  have hOne (i : I) : J {i}=0 := by
    have hW' : StronglyMeasurable[m] (fun z => W z*(∏ j ∈ S\{i},G j z)) :=
      hW.mul (measurable_product _ G (fun j _ => hGm j))
    have hGp : MemLp (fun z => ∏ j ∈ S\{i},G j z) ⊤ P :=
      memLp_product_top (P := P) _ G (fun j _ => hG j)
    have hWl : MemLp (fun z => W z*(∏ j ∈ S\{i},G j z)) ⊤ P :=
      hWb.fun_mul (r := ⊤) hGp
    have hZero := weighted_increment_zero (mΩ := mΩ) (m := m) (P := P) hm (hF i)
      (hG i) hW' hWl (hTower i)
    unfold J
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans hZero
    simp only [h,incrementProduct,Finset.prod_singleton]
    ring
  simp_rw [hAlg]
  have hSum : Integrable (fun z => ∑ A ∈ S.powerset,h A z) P := integrable_finsetSum _ (fun A _ => hI A)
  rw [integral_sub hSum (hI ∅),integral_finsetSum _ (fun A _ => hI A)]
  change (∑ A ∈ S.powerset,J A)-J ∅=∑ A ∈ S.powerset.filter (fun A => 2≤A.card),J A
  have hE : (∅ : Finset I)∈S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hE,add_sub_cancel_right]
  have hFilter : (S.powerset.erase ∅).filter (fun A => 2≤A.card)=S.powerset.filter (fun A => 2≤A.card) := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by intro e; simp only [e,Finset.card_empty] at h; omega,h.1⟩,h.2⟩⟩
  rw [←hFilter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hCard : 2≤A.card
  · exact (ite_eq_left hCard).symm
  · rw [ite_eq_right hCard]
    have hne := Finset.mem_erase.mp hA |>.1
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show A.card=1 by omega)
    exact hOne i

end
end SKSharp.Heat.Cubic
