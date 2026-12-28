module
public import HeatCubicHistoryRead

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree MarkedNames Spine Cavity

variable {O Z : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2150000 in
theorem productMoment_history_screen_error (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    {m : ℕ} (F : Fin m → HistoryFactor Z O) (x : Z)
    (hF : ∀ i,(F i).left≠(F i).right)
    (hS : ∀ i,¬T.shareLeaf (.inl (F i).left) (.inl (F i).right))
    (hQ : ∀ i,T.sharedLevel (.inl (F i).left) (.inl (F i).right)=(F i).clock x)
    {a b ε : ℝ} (ha : 0<a) (hb : 0≤b) (hw : ∀ i,a≤(F i).width)
    (hTail : ∀ i,(replicaLaw D ((F i).clock x)).real
      {ω | b < |centeredOverlap D ((F i).clock x) ω/(F i).width|}≤ε) :
    |productMoment D hρ.1 (ordinaryHistory D F x) A T-
      productMoment D hρ.1 (screenedHistory D F b x) A T|
      ≤ (2*(2/a)^m*2^A.card)*(m*ε) := by
  let t := (shapeOf T).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let ξ (z : Outcome (Configuration D.N) t) := old (readName t z)
  let X (z : Outcome (Configuration D.N) t) := ∏ i∈A,markedFluctuation D i T (readName t z)
  let E (i : Fin m) (z : Outcome (Configuration D.N) t) :=
    if b < |HistoryFactor.value D (F i) x (ξ z)| then (1:ℝ) else 0
  let C := 2*(2/a)^m*2^A.card
  have hE (i : Fin m) (z : Outcome (Configuration D.N) t) : 0≤E i z := by unfold E; split <;> norm_num
  have hX (z : Outcome (Configuration D.N) t) : |X z|≤2^A.card := by
    unfold X
    rw [Finset.abs_prod,←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => markedFluctuation_abs_le_two D T i _)
  have hB (z : Outcome (Configuration D.N) t) :
      |ordinaryHistory D F x (ξ z)*X z-screenedHistory D F b x (ξ z)*X z|≤C*∑ i,E i z := by
    rw [←sub_mul,abs_mul]
    by_cases h : ∃ i,b < |HistoryFactor.value D (F i) x (ξ z)|
    · obtain ⟨i,hi⟩ := h
      have he : 1≤∑ j,E j z := (show E i z=1 from ite_eq_left hi) ▸
        Finset.single_le_sum (fun j _ => hE j z) (Finset.mem_univ i)
      have hF₀ := ordinaryHistory_abs_le D F ha hw x (ξ z)
      have hF₁ := screenedHistory_abs_le_original_cap D F ha hw hb x (ξ z)
      have hF₂ := (abs_sub _ _).trans (add_le_add hF₀ hF₁)
      exact ((mul_le_mul hF₂ (hX z) (abs_nonneg _) (by positivity)).trans_eq (by unfold C; ring)).trans
        ((mul_one C).symm.trans_le (mul_le_mul_of_nonneg_left he (by unfold C; positivity)))
    · have he : ordinaryHistory D F x (ξ z)=screenedHistory D F b x (ξ z) :=
        Finset.prod_congr rfl fun i _ => (clip_eq_input (le_of_not_gt (fun e => h ⟨i,e⟩))).symm
      rw [he,sub_self,abs_zero,zero_mul]
      exact mul_nonneg (by unfold C; positivity) (Finset.sum_nonneg fun j _ => hE j z)
  change |(∫ z,ordinaryHistory D F x (ξ z)*X z ∂P)-∫ z,screenedHistory D F b x (ξ z)*X z ∂P| ≤ _
  rw [←integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) Integrable.of_finite (.of_forall hB)).trans ?_)
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
  refine (Finset.sum_le_sum (g := fun _ => ε) (fun i _ => ?_)).trans_eq (by simp)
  exact (historyTail_read D hn hN hρ clock hν T ho hT (F i) x (hF i) (hS i) (hQ i) b).trans_le (hTail i)

end
end SKSharp.Heat.Sites
