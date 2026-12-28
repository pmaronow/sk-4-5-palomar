module
public import HeatCubicPanelAmplitude

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open MarkedNames Cavity Placement

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 1850000 in
theorem panelTrialValue_change (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) {c M C η b ε Δ : ℝ} (hw : w.Bounded c M)
    (hC : 0≤C) (hη : 0<η) (hb : 0≤b) (hε : 0≤ε) (hΔ : 0≤Δ)
    {a : ClockLevel} {l : List (Name O×ClockLevel)} {T : CompactTree (Name O)} {R : Route (Name O)}
    (hR : R∈routes a l T) (σ τ : Times)
    (hOrd : StrictAt (σ a) (T.retimeClocks σ)) (hOrd' : StrictAt (τ a) (T.retimeClocks τ))
    (hMask : StrictAt (σ a) (R.tree.retimeClocks σ) ↔ StrictAt (τ a) (R.tree.retimeClocks τ))
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (L : (O → Bool) → ℝ) (hL : ∀ z,|L z|≤1)
    (A : Labels) (hA : A.card=3) (hNames : R.tree.labels=(active (O := O) A).val) (hTop : τ 1=1)
    (hCoef : |R.multiplier w τ*scalarFactor Q D.profile.val L A (R.tree.retimeClocks τ)-
      R.multiplier w σ*scalarFactor Q D.profile.val L A (R.tree.retimeClocks σ)|≤Δ)
    (hTail : ∀ i∈A, let q := (R.tree.retimeClocks σ).sharedLevel (mark i false) (mark i true)
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε)
    (hTail' : ∀ i∈A, let q := (R.tree.retimeClocks τ).sharedLevel (mark i false) (mark i true)
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε) :
    let W := (1+(1+((T.size+2*l.length:ℕ):ℝ))*c)^l.length
    let C₁ := C*(2*(2:ℝ)^A.card)*(A.card*ε)
    |panelTrialValue D hρ.1 Q w R G L A τ-panelTrialValue D hρ.1 Q w R G L A σ| ≤
      Δ*(C*∑ i ∈ A,cubicYoungCharge D η (τ (R.tree.sharedLevel (mark i false) (mark i true))))+
      W*cumulantBound A*
        (|truncatedProductMoment D hρ.1 b G A (R.tree.retimeClocks τ)-
          truncatedProductMoment D hρ.1 b G A (R.tree.retimeClocks σ)|+C₁+C₁) := by
  intro W C₁
  let U := R.tree.retimeClocks σ
  let U' := R.tree.retimeClocks τ
  have hc₀ := hw.b_nonneg
  have hW₀ : 0≤W := by unfold W; positivity
  have hW : |R.multiplier w σ|≤W := by
    rw [←Real.norm_eq_abs]
    exact route_coeff_bound hw hR σ
  have hScalar := abs_scalarFactor Q D.profile.val L hL A U
  have hBudget : 0≤C*∑ i ∈ A,cubicYoungCharge D η (τ (R.tree.sharedLevel (mark i false) (mark i true))) :=
    mul_nonneg hC (Finset.sum_nonneg fun i _ => cubicYoungCharge_nonneg D hη.le _)
  unfold panelTrialValue
  rw [panel_eq w _ hR σ hOrd,panel_eq w _ hR τ hOrd']
  by_cases he : StrictAt (σ a) U
  · rw [ite_eq_left he,ite_eq_left (hMask.mp he)]
    rw [←mul_assoc,←mul_assoc]
    have hN' : U.labels=(active (O := O) A).val := by
      rw [CompactTree.retime_labels]
      exact hNames
    have hN'' : U'.labels=(active (O := O) A).val := by
      rw [CompactTree.retime_labels]
      exact hNames
    have hProd := productMoment_cubicYoung_abs D hn hN hρ clock hν U' (hMask.mp he).2 hN'' hA hC hη G hG
    have hProd' : |productMoment D hρ.1 G A U'|≤
        C*∑ i ∈ A,cubicYoungCharge D η (τ (R.tree.sharedLevel (mark i false) (mark i true))) := by
      simpa only [U',retime_sharedLevel τ hTop] using hProd
    have hTrunc := truncatedProductMoment_error D hn hN hρ clock hν U he.2 hN' hb hC G hG hTail
    have hTrunc' := truncatedProductMoment_error D hn hN hρ clock hν U' (hMask.mp he).2 hN'' hb hC G hG hTail'
    apply attach_moving_truncation (by positivity : 0≤W*cumulantBound A) hBudget _ hCoef hProd' hTrunc hTrunc'
    rw [abs_mul]
    exact mul_le_mul hW hScalar (abs_nonneg _) hW₀
  · rw [ite_eq_right he,ite_eq_right (fun h => he (hMask.mpr h)),sub_self,abs_zero]
    unfold C₁
    positivity

end
end SKSharp.Heat.Sites
