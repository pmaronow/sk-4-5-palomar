module
public import HeatCubicWeightGlue

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open MarkedNames Cavity Placement

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

theorem productMoment_cubicYoung_abs (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    (hA : A.card=3) {C η : ℝ} (hC : 0≤C) (hη : 0<η)
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ w,|G w|≤C) :
    |productMoment D hρ.1 G A T|≤C*∑ i ∈ A,cubicYoungCharge D η (T.sharedLevel (mark i false) (mark i true)) := by
  have hA' : A.Nonempty := Finset.card_pos.mp (by rw [hA]; decide)
  refine (productMoment_abs_le_replicaPowers D hn hN hρ clock hν G hC hG T ho hT hA').trans ?_
  rw [hA]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Finset.sum_le_sum
  intro i _
  unfold productReplicaPower
  split
  · exact cubicYoungCharge_nonneg D hη.le _
  · exact replicaMoment_three_le_young D hη _

abbrev panelTrialValue (ht : 0 < D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (R : Route (Name O)) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Labels) (σ : Times) : ℝ :=
  R.panel w (fun U => scalarFactor Q D.profile.val L A U*productMoment D ht G A U) σ

set_option maxHeartbeats 1750000 in
theorem panelTrialValue_abs (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) {c M C η : ℝ} (hw : w.Bounded c M) (hC : 0≤C) (hη : 0<η)
    {a : ClockLevel} {l : List (Name O×ClockLevel)} {T : CompactTree (Name O)} {R : Route (Name O)} (hR : R∈routes a l T)
    (σ : Times) (hOrd : StrictAt (σ a) (T.retimeClocks σ)) (G : (O → Configuration D.N) → ℝ)
    (hG : ∀ z,|G z|≤C) (L : (O → Bool) → ℝ) (hL : ∀ z,|L z|≤1)
    (A : Labels) (hA : A.card=3) (hNames : R.tree.labels=(active (O := O) A).val) (hTop : σ 1=1) :
    let W := (1+(1+((T.size+2*l.length:ℕ):ℝ))*c)^l.length
    |panelTrialValue D hρ.1 Q w R G L A σ| ≤
      (W*cumulantBound A*C)*∑ i ∈ A,cubicYoungCharge D η (σ (R.tree.sharedLevel (mark i false) (mark i true))) := by
  intro W
  have hc₀ := hw.b_nonneg
  unfold panelTrialValue
  rw [panel_eq w _ hR σ hOrd]
  split_ifs with hStrict
  · rw [abs_mul,abs_mul]
    have hW : |R.multiplier w σ|≤W := by rw [←Real.norm_eq_abs]; exact route_coeff_bound hw hR σ
    have hM := abs_scalarFactor Q D.profile.val L hL A (R.tree.retimeClocks σ)
    have hN' : (R.tree.retimeClocks σ).labels=(active (O := O) A).val := by
      rw [CompactTree.retime_labels]
      exact hNames
    have hProd := productMoment_cubicYoung_abs D hn hN hρ clock hν _ hStrict.2 hN' hA hC hη G hG
    simp only [retime_sharedLevel σ hTop] at hProd
    exact ((mul_le_mul hW (mul_le_mul hM hProd (abs_nonneg _) (by positivity)) (by positivity) (by unfold W; positivity))).trans_eq (by ring)
  · rw [abs_zero]
    exact mul_nonneg (by unfold W; positivity) (Finset.sum_nonneg fun i _ => cubicYoungCharge_nonneg D hη.le _)

end
end SKSharp.Heat.Sites
