module
public import HeatTwoPanelResidualBound

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

theorem abs_integrateSlots_le_regular (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (l : List ClockLevel) (F G : Times→ℝ) (hG : Regular G) (h : ∀ σ,|F σ|≤G σ) (σ : Times) :
    |integrateSlots ν F l σ| ≤ integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => exact h σ
  | cons q l ih =>
    simp only [integrateSlots]
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) ((hG.integrateSlots ν l).integrable σ q)
      (.of_forall fun r => ih (Function.update σ q r)))

end
end SKSharp.Heat.Placement

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2450000 in
theorem pairMovementResidual_integral (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (a₀ b₀ : O) {i j : ℕ} (hij : i≠j)
    {C m Δ : ℝ} (hC : 0≤C) (hm₂ : 0 ≤ m) (hΔ : 0≤Δ)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    {a p : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    (hU : Unused a T L₀) {R : Route (Name O)} (hR : R∈routes a L₀ T)
    (hTop : (1:ClockLevel)∉R.freeSlots) (hNames : R.tree.labels=(active (O := O) {i,j}).val)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (hδ : 0≤δ) (χ : Measure ℝ) [IsFiniteMeasure χ] (hχ : χ≤volume)
    (B : Set ClockLevel)
    (hLocal : ∀ x∈Ioc l r,∀ q∈T.forkNodes,evenReplicaCharge D 1 (τ x q) ≤ m ∧
      evenReplicaCharge D 1 (Function.update (τ x) p (level (x+s+h)) q) ≤ m)
    (hCoef : ∀ x∈Ioc l r,∀ σ : Times,
      let u := rootPanelAt a T (τ x) σ
      let v := Function.update u p (level (x+s+h))
      StrictAt (u a) (R.tree.retimeClocks u) → StrictAt (v a) (R.tree.retimeClocks v) →
      |panelCoefficient D Q a₀ b₀ {i,j} R v-panelCoefficient D Q a₀ b₀ {i,j} R u|≤Δ)
    (σ : Times) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*(‖D.s‖+(freeMeasure D).real univ))^L₀.length
    let K := W*cumulantBound {i,j}
    let M₂ := ∫ q,evenReplicaCharge D 1 q ∂freeMeasure D
    (∫ x,|integrateSlots (freeMeasure D)
      (fun γ => pairMovementResidual D hρ.1 Q a₀ b₀ G i j a p T R τ l r s h B (x,γ)) R.freeSlots σ| ∂χ) ≤
       (2*δ*R.freeSlots.length*(2*K*C)+χ.real univ*(Δ*C))*(2*(m+M₂)) := by
  intro W K M₂
  let ν := freeMeasure D
  have : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  have hMass : ν.real univ≤1 := by
    unfold ν freeMeasure
    rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith only [D.floorRange.1]
  let U (γ : Times) := ∑ k∈({i,j}:Labels),panelSecondCharge D R m k γ
  let S := {z : ℝ×Times | z.1∈nearAnySlot R.freeSlots z.2 s δ}
  let A (z : ℝ×Times) := S.indicator (fun z => U z.2) z
  let F := pairMovementResidual D hρ.1 Q a₀ b₀ G i j a p T R τ l r s h B
  let c₁ := 2*K*C
  let c₂ := Δ*C
  have hc₁ : 0≤c₁ := by unfold c₁ K W; positivity
  have hc₂ : 0≤c₂ := mul_nonneg hΔ hC
  have hU₀ : ∀ γ,0≤U γ := fun _ => Finset.sum_nonneg
    (fun k _ => panelSecondCharge_nonneg D R hm₂ k _)
  have hUreg : Regular U := regular_finsetSum _ _
    (fun k _ => panelSecondCharge_regular D hρ.1 R m k)
  obtain ⟨P,hP,hUB⟩ := hUreg.bound
  have hA : Measurable A := (hUreg.meas.comp measurable_snd).indicator
    (nearAnySlot_joint_measurable R.freeSlots s δ)
  have hA₀ : ∀ z,0≤A z := fun z => indicator_nonneg (fun z _ => hU₀ z.2) _
  have hAB (z : ℝ×Times) : ‖A z‖≤P := by
    by_cases hz : z∈S
    · rw [show A z=U z.2 from indicator_of_mem hz _]
      exact hUB z.2
    · rw [show A z=0 from indicator_of_notMem hz _,norm_zero]
      exact hP
  have hPoint (x : ℝ) (γ : Times) : |F (x,γ)|≤c₁*A (x,γ)+c₂*U γ := by
    have hx := pairMovementResidual_point_bound D hn hN hρ clock hν Q a₀ b₀ hij hC hm₂ hΔ G hG hU hR
      hTop hNames hm B hLocal hCoef x γ
    by_cases he : x∈nearAnySlot R.freeSlots γ s δ
    · rw [show A (x,γ)=U γ from indicator_of_mem (show (x,γ)∈S from he) _]
      have hp : |F (x,γ)|≤c₁*U γ := by simpa only [ite_eq_left he] using hx
      exact hp.trans (le_add_of_nonneg_right (mul_nonneg hc₂ (hU₀ γ)))
    · rw [show A (x,γ)=0 from indicator_of_notMem (show (x,γ)∉S from he) _,mul_zero,zero_add]
      simpa only [ite_eq_right he] using hx
  have hAN : ∀ x γ,A (x,γ)≤(nearAnySlot R.freeSlots γ s δ).indicator (fun _ => U γ) x := by
    intro x γ
    by_cases h : x∈nearAnySlot R.freeSlots γ s δ
    · rw [show A (x,γ)=U γ from indicator_of_mem (show (x,γ)∈S from h) _,indicator_of_mem h]
    · rw [show A (x,γ)=0 from indicator_of_notMem (show (x,γ)∉S from h) _,indicator_of_notMem h]
  let J (x : ℝ) := integrateSlots ν (fun γ => A (x,γ)) R.freeSlots σ
  have hJ : Integrable J χ := Integrable.of_bound
    ((measurable_integrateSlots_family ν R.freeSlots A hA).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ν.real univ^R.freeSlots.length*P) (.of_forall fun x =>
      integrateSlots_norm_le ν R.freeSlots (fun γ => A (x,γ)) hP (fun _ => hAB _) σ)
  let M := integrateSlots ν U R.freeSlots σ
  have hIL (x : ℝ) : |integrateSlots ν (fun γ => F (x,γ)) R.freeSlots σ|≤c₁*J x+c₂*M := by
    have hAR : Regular (fun γ => A (x,γ)) :=
      ⟨hA.comp (measurable_const.prodMk measurable_id),P,hP,fun γ => hAB _⟩
    refine (abs_integrateSlots_le_regular ν R.freeSlots _ _
      ((regular_mul (regular_const c₁) hAR).add (regular_mul (regular_const c₂) hUreg))
      (hPoint x) σ).trans_eq ?_
    rw [integrateSlots_add ν R.freeSlots _ _ (regular_mul (regular_const c₁) hAR)
      (regular_mul (regular_const c₂) hUreg),integrateSlots_factor ν R.freeSlots (fun _ => c₁) _ (fun _ _ _ _ => rfl),
      integrateSlots_factor ν R.freeSlots (fun _ => c₂) _ (fun _ _ _ _ => rfl)]
  have hFirst := integral_mono_of_nonneg (μ := χ) (.of_forall fun _ => abs_nonneg _)
    ((hJ.const_mul c₁).add (integrable_const (c₂*M))) (.of_forall hIL)
  change (∫ x,|integrateSlots ν (fun γ => F (x,γ)) R.freeSlots σ| ∂χ)≤_
  refine hFirst.trans ?_
  change (∫ x,(fun x => c₁*J x) x+c₂*M ∂χ)≤_
  rw [integral_add (hJ.const_mul c₁) (integrable_const (c₂*M)),integral_const_mul,integral_const,smul_eq_mul]
  have hNear := integrateSlots_near_charge ν χ hχ R.freeSlots σ hδ A hA hP hAB U hUreg hU₀ hA₀ hAN
  have hM : M≤2*(m+M₂) := by
    unfold M U
    rw [integrateSlots_finsetSum ν R.freeSlots _ _
      (fun k _ => panelSecondCharge_regular D hρ.1 R m k)]
    have hS := Finset.sum_le_sum (g := fun _ => m+M₂) (s := ({i,j}:Labels))
      (fun k _ => panelSecondCharge_integrateSlots D hρ.1 ν hMass R (freeSlots_unique hU hR) hm₂ k σ)
    have hA : ({i,j}:Labels).card=2 := by simp [hij]
    simpa only [Finset.sum_const,hA,nsmul_eq_mul,Nat.cast_ofNat] using hS
  have hCost := add_le_add_left (mul_le_mul_of_nonneg_left hNear hc₁) (χ.real univ*(c₂*M))
  refine hCost.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hM
    (by positivity : 0≤2*δ*R.freeSlots.length*c₁+χ.real univ*c₂)))
  ring

end
end SKSharp.Heat.Sites
