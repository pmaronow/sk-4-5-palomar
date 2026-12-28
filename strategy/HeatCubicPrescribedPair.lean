module
public import HeatCubicPanelActual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 1600000 in
theorem productMoment_cubic_prescribed_abs (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    (hA : A.card=3) {C b ε : ℝ} (hC : 0≤C) (hb : 0≤b)
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (j : ℕ) (hj : j∈A)
    (hTail : let q := T.sharedLevel (mark j false) (mark j true)
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε) :
    |productMoment D hρ.1 G A T| ≤
      C*(b/2*∑ i ∈ A.erase j,evenReplicaCharge D 1 (T.sharedLevel (mark i false) (mark i true))+8*ε) := by
  let U := (shapeOf T).1
  let K := spinLaw (trialCompleted D hρ.1) D.profile.val D.s U (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) U
  let _ : IsProbabilityMeasure K := spinLaw_probability _ _ _ _ _
  let X (i : ℕ) (z : Outcome (Configuration D.N) U) := markedFluctuation D i T (readName U z)
  let F (z : Outcome (Configuration D.N) U) := G (old (readName U z)) * ∏ i ∈ A,X i z
  let E (z : Outcome (Configuration D.N) U) := if b < |X j z| then (1:ℝ) else 0
  have hNij : (A.erase j).card=2 := by rw [Finset.card_erase_of_mem hj,hA]
  obtain ⟨i,k,hik,hEqual⟩ := Finset.card_eq_two.mp hNij
  have hPoint (z : Outcome (Configuration D.N) U) :
      |F z|≤C*(b/2*∑ i ∈ A.erase j,|X i z|^2+8*E z) := by
    by_cases h : b < |X j z|
    · have hB : |F z|≤C*(2:ℝ)^A.card := by
        unfold F
        rw [abs_mul,Finset.abs_prod,←Finset.prod_const]
        exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => markedFluctuation_abs_le_two D T i _)) (by positivity) hC
      have hS : 0≤b/2*∑ i ∈ A.erase j,|X i z|^2 := by positivity
      unfold E
      rw [ite_eq_left h,hA] at *
      exact hB.trans (mul_le_mul_of_nonneg_left (by linarith only [hS]) hC)
    · unfold E F
      rw [ite_eq_right h,mul_zero,add_zero,abs_mul,Finset.abs_prod,
        ←Finset.mul_prod_erase A (fun i => |X i z|) hj,hEqual,
        Finset.prod_insert (by simpa only [Finset.mem_singleton] using hik),Finset.prod_singleton,
        Finset.sum_insert (by simpa only [Finset.mem_singleton] using hik),Finset.sum_singleton]
      have hYoung : |X i z| * |X k z| ≤(|X i z|^2+|X k z|^2)/2 := by
        nlinarith only [sq_nonneg (|X i z|-|X k z|)]
      refine mul_le_mul (hG _) ?_ (by positivity) hC
      exact (mul_le_mul (le_of_not_gt h) hYoung (by positivity) hb).trans_eq (by ring)
  have hSquare (i : ℕ) (hi : i∈A.erase j) :
      (∫ z,|X i z|^2 ∂K)≤evenReplicaCharge D 1 (T.sharedLevel (mark i false) (mark i true)) := by
    let J (u : ℝ) := |u|^2
    have hJ : J 0=0 := by unfold J; norm_num
    change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
      (fun z => J (markedFluctuation D i T z))≤_
    rw [fluctuationTest_read D hn hN hρ clock hν T ho hT (Finset.mem_of_mem_erase hi) J hJ]
    split
    · exact evenReplicaCharge_nonneg D 1 _
    · refine le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))
      change |centeredOverlap D _ ω|^2=centeredOverlap D _ ω^2
      exact sq_abs _
  change |∫ z,F z ∂K| ≤ _
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) Integrable.of_finite (.of_forall hPoint)).trans ?_)
  rw [integral_const_mul,integral_add
    (f := fun z => b/2*∑ i∈A.erase j,|X i z|^2) (g := fun z => 8*E z)
    Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply mul_le_mul_of_nonneg_left _ hC
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSquare) (by positivity))
    (mul_le_mul_of_nonneg_left
      ((fluctuationTail_read_le D hn hN hρ clock hν T ho hT hj hb).trans hTail) (by norm_num))

end
end SKSharp.Heat.Sites
