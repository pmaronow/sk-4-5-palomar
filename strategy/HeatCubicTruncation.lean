module
public import HeatCubicFluctuationLaw

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine MarkedNames Cavity

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

theorem fluctuationTail_read_le (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    {i : ℕ} (hi : i∈A) {b : ℝ} (hb : 0≤b) :
    let q := T.sharedLevel (mark i false) (mark i true)
    T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
      (fun z => if b < |markedFluctuation D i T z| then (1:ℝ) else 0) ≤
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|} := by
  intro q
  let F (x : ℝ) := if b < |x| then (1:ℝ) else 0
  have hF : F 0=0 := by unfold F; rw [abs_zero,ite_eq_right (not_lt_of_ge hb)]
  change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun z => F (markedFluctuation D i T z))≤_
  rw [fluctuationTest_read D hn hN hρ clock hν T ho hT hi F hF]
  split
  · exact measureReal_nonneg
  · let P := replicaLaw D q
    let E : Set (ForkSample D) := {ω | b < |centeredOverlap D q ω|}
    have hMeas : Measurable (centeredOverlap D q) :=
      (measurable_of_finite (fun z : PairSpin D => overlap D.N z.1 z.2-expectedSelfOverlap D q)).comp measurable_snd
    have hE : MeasurableSet E := measurableSet_lt measurable_const hMeas.abs
    change (∫ ω,F (centeredOverlap D q ω) ∂P)≤P.real E
    have hEq : (fun ω => F (centeredOverlap D q ω))=E.indicator (fun _ => 1) := rfl
    rw [hEq,integral_indicator hE,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]

set_option maxHeartbeats 1650000 in
theorem truncatedProductMoment_error (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    {b C ε : ℝ} (hb : 0≤b) (hC : 0≤C) (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (hTail : ∀ i∈A, let q := T.sharedLevel (mark i false) (mark i true)
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε) :
    |productMoment D hρ.1 G A T-truncatedProductMoment D hρ.1 b G A T| ≤
      (C*(2*(2:ℝ)^A.card))*(A.card*ε) := by
  let U := (shapeOf T).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s U (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) U
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let f (z : Outcome (Configuration D.N) U) := G (old (readName U z))*∏ i ∈ A,markedFluctuation D i T (readName U z)
  let g (z : Outcome (Configuration D.N) U) := G (old (readName U z))*∏ i ∈ A,SKUpper.clip b (markedFluctuation D i T (readName U z))
  let E (i : ℕ) (z : Outcome (Configuration D.N) U) := if b < |markedFluctuation D i T (readName U z)| then (1:ℝ) else 0
  let C₁ := C*(2*(2:ℝ)^A.card)
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hE (i : ℕ) (z : Outcome (Configuration D.N) U) : 0≤E i z := by unfold E; split <;> norm_num
  have hB (z : Outcome (Configuration D.N) U) : |f z-g z|≤C₁*∑ i ∈ A,E i z := by
    by_cases hx : ∃ i∈A,b < |markedFluctuation D i T (readName U z)|
    · obtain ⟨i,hi,hz⟩ := hx
      have hX : 1≤∑ i∈A,E i z := (show E i z=1 from ite_eq_left hz) ▸ Finset.single_le_sum (fun j _ => hE j z) hi
      have hf : |f z|≤C*(2:ℝ)^A.card := by
        unfold f
        rw [abs_mul,Finset.abs_prod,←Finset.prod_const]
        exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun _ _ => markedFluctuation_abs_le_two D T _ (readName U z))) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
      have hg : |g z|≤C*(2:ℝ)^A.card := by
        unfold g
        rw [abs_mul,Finset.abs_prod,←Finset.prod_const]
        exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => (clip_abs_le_input hb).trans (markedFluctuation_abs_le_two D T i (readName U z))))
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
      exact (abs_sub _ _).trans ((add_le_add hf hg).trans_eq (by unfold C₁; ring) |>.trans
        ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hX hC₁)))
    · have hEq : f z=g z := by
        unfold f g
        apply congrArg (G (old (readName U z))*·)
        exact Finset.prod_congr rfl fun i hi => (clip_eq_input (le_of_not_gt (fun H => hx ⟨i,hi,H⟩))).symm
      rw [hEq,sub_self,abs_zero]
      exact mul_nonneg hC₁ (Finset.sum_nonneg fun i _ => hE i z)
  change |(∫ z,f z ∂P)-∫ z,g z ∂P| ≤ _
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) Integrable.of_finite (.of_forall hB)).trans ?_)
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply mul_le_mul_of_nonneg_left _ hC₁
  refine (Finset.sum_le_sum (g := fun _ => ε) (fun i hi =>
    (fluctuationTail_read_le D hn hN hρ clock hν T ho hT hi hb).trans (hTail i hi))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

end
end SKSharp.Heat.Sites
