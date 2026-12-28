module
public import WeakClock
public import HeatBirthIntegrated
public import HeatDummyVariation
public import HeatPhysicalPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart MarkedNames Cavity
open SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in

theorem jointThermal_birth_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (hSize : T.size≤8) (hLeaf : T.leafCount≤6)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t p : Level} (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hLevels : T.forkNodes⊆({t,p}:Finset Level))
    (hFt : t∈freeSupport D) (hFp : p∈freeSupport D)
    {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ v∈({t,p}:Finset Level), replicaMoment D v 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    let H := localOldRestPower Q t w m a b
    ∑ i ∈ Finset.range 2,
      Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) H (Finset.range 2) (singlePower i 4) T ≤
      20480000*singletonPaid D hρ.1 t p w m P J := by
  intro Q H
  let v := CompactWeights.ofFree D.s (freeMeasure D)
  let C := ∑ z : O → Configuration n, |H z|
  have hC (z : O → Configuration n) : |H z|≤C := Finset.single_le_sum (fun x _ => abs_nonneg (H x)) (Finset.mem_univ z)
  have hC₀ : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hH (z : O → Configuration n) : 0≤H z := by unfold H localOldRestPower; positivity
  have hD : 2≤D.N := by rw [hN]; omega
  have hP₀ : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  let E := singletonPaid D hρ.1 t p w m P J
  have hE : 0≤E := singletonPaid_nonneg D hD hρ.1 t p hw m hP₀ J
  have hR : 2*(T.leafCount+((tags (marks (O := O)) (Finset.range 2)).length:ℝ))≤20 := by
    rw [tags_card,Finset.card_range]
    have h : (T.leafCount:ℝ)≤6 := by exact_mod_cast hLeaf
    norm_num
    linarith only [h]
  have hp := singletonEnvelope_price_data D hD hρ.1 t p w m P J
  have hNsize : (T.size:ℝ)≤8 := by exact_mod_cast hSize
  have hTsize : 4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2≤25600 := by
    have hA := pow_le_pow_left₀ (show (0:ℝ)≤T.size by positivity) hNsize 2
    have hB := pow_le_pow_left₀ (show (0:ℝ)≤(T.size:ℝ)+2 by positivity) (add_le_add_left hNsize 2) 2
    nlinarith only [mul_le_mul hA hB (sq_nonneg _) (by positivity)]
  have hPrice (i : ℕ) (hi : i∈Finset.range 2) :
      Q.jointWeight D.profile.val v H (Finset.range 2) (singlePower i 4) T≤10240000*E := by
    have hErase : (tags (marks (O := O)) ((Finset.range 2).erase i)).length=2 := by
      rw [tags_card,Finset.card_erase_of_mem hi,Finset.card_range]
    have hOne := trialSingleton_birth_price D hn hN hρ clock hν T hT ho hLive hab hO ht hLevels hFt hFp i hw m hP hJ hp.1 hp.2.1
    rw [hp.2.2] at hOne
    have hRed := Q.jointWeight_single_retain D.profile.val D.profile.property hν H hH hC₀ hC hi 4 T hT ho hLive hR
    change Q.jointWeight D.profile.val v H (Finset.range 2) (singlePower i 4) T≤
      (20:ℝ)^(tags (marks (O := O)) ((Finset.range 2).erase i)).length*Q.jointWeight D.profile.val v H {i} (singlePower i 4) T at hRed
    rw [hErase] at hRed
    have hOne' : Q.jointWeight D.profile.val v H {i} (singlePower i 4) T≤25600*E :=
      hOne.trans (mul_le_mul_of_nonneg_right hTsize hE)
    refine hRed.trans ((mul_le_mul_of_nonneg_left hOne' (by norm_num : (0:ℝ)≤20^2)).trans_eq ?_)
    ring
  refine (Finset.sum_le_sum hPrice).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end
end SKSharp.Heat.Spine
