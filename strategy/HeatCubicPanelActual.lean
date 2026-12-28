module
public import HeatCubicPanelErrors
public import HeatCubicPanelFixed

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2400000 in

theorem panelSignedShift_fresh_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) (hFree : w.free=freeMeasure D)
    {c M C η b ε Δ : ℝ} (hw : w.Bounded c M) (hMass : w.free.real univ≤1)
    (hLw : Measurable w.left) (hRw : Measurable w.right)
    (hC : 0≤C) (hη : 0<η) (hb : 0≤b) (hε : 0≤ε) (hΔ : 0≤Δ)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    (hGm : ∀ z,Measurable fun x => G x z)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) (hA : A.card=3)
    (a p : ClockLevel) (x₀ y₀ : Name O) (P : Observations (Name O)) (L₀ : List (Name O×ClockLevel))
    (hU : Unused a (combTree x₀ y₀ p P) L₀) (R : Route (Name O)) (hR : R∈routes a L₀ (combTree x₀ y₀ p P))
    (hTop : (1:ClockLevel)∉R.freeSlots) (hNames : R.tree.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,R.tree.sharedLevel (mark i false) (mark i true)∈R.freeSlots)
    (hNodup : ((↑(L₀.map Prod.fst) : Multiset (Name O))+(combTree x₀ y₀ p P).labels).Nodup)
    (hClocks : ((combTree x₀ y₀ p P).windowForks univ).Nodup)
    (E : Finset (Name O)) (hE : ∀ z∈E,z∈(combTree x₀ y₀ p P).labels ∧ z≠x₀ ∧ z≠y₀)
    (hG' : ∀ (x : ℝ) (u v : Name O → Configuration D.N),(∀ z∈E,u z=v z) → G x (old u)=G x (old v))
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p (combTree x₀ y₀ p P) l r s h δ τ)
    (hh : 0≤h) (hδ : 0≤δ) (hlr : l≤r) (χ : Measure ℝ) [IsFiniteMeasure χ] (hχ : χ≤volume.restrict (Ioc l r))
    (B : Set ClockLevel) (hB : MeasurableSet B)
    (hTail : ∀ q∈B, (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε)
    (hCoef : ∀ x∈Ioc l r,∀ σ : Times,
      let u := rootPanelAt a (combTree x₀ y₀ p P) (τ x) σ
      let v := Function.update u p (level (x+s+h))
      StrictAt (u a) (R.tree.retimeClocks u) → StrictAt (v a) (R.tree.retimeClocks v) →
      |R.multiplier w v*scalarFactor Q D.profile.val L A (R.tree.retimeClocks v)-
       R.multiplier w u*scalarFactor Q D.profile.val L A (R.tree.retimeClocks u)|≤Δ)
    (σ : Times) :
    let T := combTree x₀ y₀ p P
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*c)^L₀.length
    let K := W*cumulantBound A
    let C₁ := C*(2*(2:ℝ)^A.card)*(A.card*ε)
    let Y := ∫ q,cubicYoungCharge D η q ∂freeMeasure D
    let M₂ := ∫ q,evenReplicaCharge D 1 q ∂freeMeasure D
    let M₄ := ∫ q,evenReplicaCharge D 2 q ∂freeMeasure D
    (∫ x,integrateSlots w.free (fun γ => |panelSignedShift D hρ.1 Q w G L A
      a p T R τ l r s h B (x,γ)|) R.freeSlots σ ∂χ) ≤
      (2*δ*R.freeSlots.length*(2*(K*C))+χ.real univ*(Δ*C))*(3*Y)+
        K*(48*C*h*(b*M₂+Real.sqrt M₂*Real.sqrt M₄))+χ.real univ*(K*(C₁+C₁)) := by
  intro T W K C₁ Y M₂ M₄
  let F := panelSignedShift D hρ.1 Q w G L A a p T R τ l r s h B
  let J (z : ℝ×Times) := panelClippedShift D hρ.1 b G A a p T R τ s h δ (z.1,Function.update z.2 a 0)
  let U := symbolicCubicCharge D R.tree A η
  have hc₀ := hw.b_nonneg
  have hW₀ : 0≤W := by unfold W; positivity
  have hK₀ : 0≤K := by unfold K; positivity
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hF := panelSignedShift_measurable D hρ.1 Q w hLw hRw G hGm L hL A a p T R τ hm.measurable l r s h B hB
  have hJ : Measurable J := (panelClippedShift_measurable D hρ.1 b G hGm A a p T R τ hm.measurable s h δ).comp
    (measurable_fst.prodMk ((measurable_update' (a := a)).comp (measurable_snd.prodMk measurable_const)))
  have hBoundF := panelSignedShift_bound D hρ.1 Q w G L A a p T L₀ R hR hw hC hG hL τ l r s h B
  have hBoundJ (z : ℝ×Times) := panelClippedShift_bound D hρ.1 hb hC G hG A a p T R τ s h δ
    (z.1,Function.update z.2 a 0)
  have hVol : χ≤volume := hχ.trans Measure.restrict_le_self
  have hUreg := symbolicCubicCharge_regular D hρ.1 R.tree A hη
  have hUnon := symbolicCubicCharge_nonneg D R.tree A hη.le
  have hnNear : ∀ x γ, x∈nearAnySlot R.freeSlots γ s δ → |F (x,γ)|≤(2*(K*C))*U γ := by
    intro x γ _
    exact panelSignedShift_near D hn hN hρ clock hν Q w hw hC hη G hG L hL A hA hU hR
      hTop hNames hFresh hm B x γ
  have hnFar : ∀ x γ, x∉nearAnySlot R.freeSlots γ s δ →
      |F (x,γ)|≤(Δ*C)*U γ+K*|J (x,γ)|+K*(C₁+C₁) :=
    panelSignedShift_far D hn hN hρ clock hν Q w hw hC hη hb hε hΔ G hG L hL A hA hU hR
      hTop hNames hFresh hm B hTail hCoef
  have hνFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure w.free := hFree.symm ▸ hνFin
  have hA₁ := integrateSlots_panel_difference w.free hMass χ hVol R.freeSlots σ hδ F J hF hJ
    (by positivity : 0≤2*(W*(cumulantBound A*(C*2^A.card))))
    (by positivity : 0≤2*(C*2^A.card)) hBoundF hBoundJ U hUreg hUnon
    (by positivity : 0≤2*(K*C)) (mul_nonneg hΔ hC) hK₀ (by positivity : 0≤K*(C₁+C₁)) hnNear hnFar
  have hA₂ : integrateSlots w.free U R.freeSlots σ≤3*Y := by
    rw [hFree]
    simpa only [hA,Nat.cast_ofNat] using
      integrateSlots_symbolicCubicCharge_le D hρ.1 (freeMeasure D) (hFree ▸ hMass)
        R.freeSlots (freeSlots_unique hU hR) R.tree A hFresh σ hη
  have hJprice (γ : Times) : (∫ x,|J (x,γ)| ∂χ) ≤16*C*h*(b*frozenReplicaTotal D R.tree A γ 1+
      Real.sqrt (frozenReplicaTotal D R.tree A γ 1)*Real.sqrt (frozenReplicaTotal D R.tree A γ 2)) := by
    have hFixed := panelClippedShift_fixed D hn hN hρ clock hν a p x₀ y₀ P L₀ hU hm.top
      hNodup hClocks R hR hTop A hA hNames hFresh G E hE hG' hb hC hG hh hlr χ hχ τ hm.measurable
      hm.actual_pivot hm.old_pocket hm.new_pocket (Function.update γ a 0)
    have hEq (m : ℕ) : frozenReplicaTotal D R.tree A (Function.update γ a 0) m=frozenReplicaTotal D R.tree A γ m := by
      apply Finset.sum_congr rfl
      intro i hi
      have hq : R.tree.sharedLevel (mark i false) (mark i true)≠a := fun e =>
        freeSlots_disjoint hU hR (hFresh i hi) (e ▸ Finset.mem_insert_self ..)
      unfold frozenReplicaCharge
      rw [Function.update_of_ne hq]
    exact hFixed.trans_eq (by rw [hEq 1,hEq 2])
  have hA₃ : (∫ x,integrateSlots w.free (fun γ => |J (x,γ)|) R.freeSlots σ ∂χ) ≤
      48*C*h*(b*M₂+Real.sqrt M₂*Real.sqrt M₄) := by
    rw [hFree]
    exact integrateSlots_three_budget D hρ.1 _ (hFree ▸ hMass) R.freeSlots (freeSlots_unique hU hR)
      R.tree A hA hFresh σ hC hb hh χ J hJ (by positivity : 0≤2*(C*2^A.card)) hBoundJ hJprice
  exact hA₁.trans (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left hA₂ (by positivity)) (mul_le_mul_of_nonneg_left hA₃ hK₀)) _)

end
end SKSharp.Heat.Sites
