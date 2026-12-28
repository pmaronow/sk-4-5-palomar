module
public import HeatCubicPrescribedPanel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2100000 in
theorem panelSignedShift_prescribed_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) [IsFiniteMeasure w.free]
    {c M C b ε m : ℝ} (hw : w.Bounded c M) (hMass : w.free.real univ≤1)
    (hC : 0≤C) (hb : 0≤b) (hε : 0≤ε) (hm₂ : 0 ≤ m)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) (hA : A.card=3)
    {a p : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    (hU : Unused a T L₀) {R : Route (Name O)} (hR : R∈routes a L₀ T)
    (hTop : (1:ClockLevel)∉R.freeSlots) (hNames : R.tree.labels=(active (O := O) A).val)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (χ : Measure ℝ) [IsFiniteMeasure χ]
    (B : Set ClockLevel) (j : ℕ) (hj : j∈A) (hjOld : R.tree.sharedLevel (mark j false) (mark j true)∈T.forkNodes)
    (hLocal : ∀ x∈Ioc l r,∀ q∈T.forkNodes,evenReplicaCharge D 1 (τ x q) ≤ m ∧
      evenReplicaCharge D 1 (Function.update (τ x) p (level (x+s+h)) q) ≤ m)
    (hTail : ∀ x∈Ioc l r,
      let q := R.tree.sharedLevel (mark j false) (mark j true)
      let u := τ x q
      let v := Function.update (τ x) p (level (x+s+h)) q
      (replicaLaw D u).real {ω | b < |centeredOverlap D u ω|}≤ε ∧
      (replicaLaw D v).real {ω | b < |centeredOverlap D v ω|}≤ε)
    (σ : Times) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*c)^L₀.length
    let M₂ := ∫ q,evenReplicaCharge D 1 q ∂w.free
    (∫ x,integrateSlots w.free (fun γ => |panelSignedShift D hρ.1 Q w G L A a p T R τ l r s h B (x,γ)|)
      R.freeSlots σ ∂χ) ≤ χ.real univ*(2*(W*cumulantBound A*C)*(b*(m+M₂)+8*ε)) := by
  intro W M₂
  have hc₀ := hw.b_nonneg
  have hW₀ : 0≤W := by unfold W; positivity
  let U (σ : Times) := ∑ i∈A.erase j,panelSecondCharge D R m i σ
  let K := 2*(W*cumulantBound A*C)
  have hK : 0≤K := by unfold K; positivity
  have hU₀ (σ : Times) : 0≤U σ := Finset.sum_nonneg fun i _ => panelSecondCharge_nonneg D R hm₂ i σ
  have hUreg : Regular U := regular_finsetSum (A.erase j) _
    (fun i _ => panelSecondCharge_regular D hρ.1 R m i)
  have hP (x : ℝ) (γ : Times) :
      |panelSignedShift D hρ.1 Q w G L A a p T R τ l r s h B (x,γ)|≤K*(b/2*U γ+8*ε) := by
    by_cases hx : (x,γ)∈Ioc l r ×ˢ goodAssignments R.freeSlots B
    · let u := rootPanelAt a T (τ x) γ
      let v := Function.update u p (level (x+s+h))
      obtain ⟨hu,hv,_⟩ := hm.orders x hx.1 γ
      have ht : u 1=1 := hm.rootPanelAt_top x γ
      have ht' : v 1=1 := (Function.update_of_ne hm.pivot_ne_top.symm ..).trans ht
      have hOld (q : ClockLevel) (hq : q∈T.forkNodes) : u q=τ x q :=
        hm.rootPanelAt_old x γ (Finset.mem_insert_of_mem hq) hx.1
      have hOld' (q : ClockLevel) (hq : q∈T.forkNodes) : v q=Function.update (τ x) p (level (x+s+h)) q := by
        by_cases e : q=p
        · subst q
          simp only [v,Function.update_self]
        · rw [show v q=u q from Function.update_of_ne e _ _,Function.update_of_ne e]
          exact hOld q hq
      have he (q : ClockLevel) (hq : q∈R.freeSlots) : u q=γ q :=
        hm.rootPanelAt_free x γ (freeSlots_disjoint hU hR hq) (fun e => hTop (e ▸ hq))
      have he' (q : ClockLevel) (hq : q∈R.freeSlots) : v q=γ q :=
        (Function.update_of_ne (show q≠p from fun e => freeSlots_disjoint hU hR hq
          (e ▸ Finset.mem_insert_of_mem hm.pivot)) (level (x+s+h)) u).trans (he q hq)
      have hL₀ (q : ClockLevel) (hq : q∈T.forkNodes) : evenReplicaCharge D 1 (u q) ≤ m := by
        rw [hOld q hq]; exact (hLocal x hx.1 q hq).1
      have hL₁ (q : ClockLevel) (hq : q∈T.forkNodes) : evenReplicaCharge D 1 (v q) ≤ m := by
        rw [hOld' q hq]; exact (hLocal x hx.1 q hq).2
      have τ₀ : let q := u (R.tree.sharedLevel (mark j false) (mark j true))
          (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε := by
        dsimp only
        rw [hOld _ hjOld]
        exact (hTail x hx.1).1
      have τ₁ : let q := v (R.tree.sharedLevel (mark j false) (mark j true))
          (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε := by
        dsimp only
        rw [hOld' _ hjOld]
        exact (hTail x hx.1).2
      have h₀ := panelTrialValue_cubic_prescribed D hn hN hρ clock hν Q w hw hC hb hε hm₂
        (G x) (hG x) L hL A hA hR hNames γ u ht hu he hL₀ j hj τ₀
      have h₁ := panelTrialValue_cubic_prescribed D hn hN hρ clock hν Q w hw hC hb hε hm₂
        (G x) (hG x) L hL A hA hR hNames γ v ht' hv he' hL₁ j hj τ₁
      rw [panelSignedShift_apply D hρ.1 Q w G L A hR hm B _ hx]
      exact (abs_sub _ _).trans ((add_le_add h₁ h₀).trans_eq (by unfold K W U; ring))
    · rw [panelSignedShift,indicator_of_notMem hx,abs_zero]
      positivity [hU₀ γ]
  have hQ (x : ℝ) : integrateSlots w.free (fun γ => |panelSignedShift D hρ.1 Q w G L A a p T R τ l r s h B (x,γ)|)
      R.freeSlots σ≤K*(b*(m+M₂)+8*ε) := by
    have hReg : Regular (fun γ => K*(b/2*U γ+8*ε)) :=
      regular_mul (regular_const K) ((regular_mul (regular_const _) hUreg).add (regular_const _))
    refine (integrateSlots_mono w.free R.freeSlots _ _ (fun _ => abs_nonneg _) hReg (hP x) σ).trans ?_
    rw [integrateSlots_factor w.free R.freeSlots (fun _ => K) (fun γ => b/2*U γ+8*ε) (fun _ _ _ _ => rfl),
      integrateSlots_add w.free R.freeSlots _ _ (regular_mul (regular_const _) hUreg) (regular_const _),
      integrateSlots_factor w.free R.freeSlots (fun _ => b/2) U (fun _ _ _ _ => rfl),integrateSlots_constant]
    have hSU : integrateSlots w.free U R.freeSlots σ≤2*(m+M₂) := by
      unfold U
      rw [integrateSlots_finsetSum w.free R.freeSlots _ _
          (fun i _ => panelSecondCharge_regular D hρ.1 R m i)]
      have hU₂ : (A.erase j).card=2 := by rw [Finset.card_erase_of_mem hj,hA]
      have hSS := Finset.sum_le_sum (g := fun _ => m+M₂) (s := A.erase j)
        (fun i _ => panelSecondCharge_integrateSlots D hρ.1 w.free hMass R (freeSlots_unique hU hR) hm₂ i σ)
      simpa only [Finset.sum_const,hU₂,nsmul_eq_mul,Nat.cast_ofNat] using hSS
    apply mul_le_mul_of_nonneg_left _ hK
    refine (add_le_add (mul_le_mul_of_nonneg_left hSU (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_one₀ measureReal_nonneg hMass) (by positivity : 0≤8*ε))).trans_eq ?_
    ring
  have h := integral_mono_of_nonneg (μ := χ)
    (.of_forall fun x => integrateSlots_nonneg _ _ _ (fun _ => abs_nonneg _) σ)
    (integrable_const (K*(b*(m+M₂)+8*ε))) (.of_forall hQ)
  exact h.trans_eq (by rw [integral_const,smul_eq_mul])

end
end SKSharp.Heat.Sites
