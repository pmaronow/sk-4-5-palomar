module
public import HeatCubicPrescribedPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

omit [Fintype O] in
theorem productMoment_shareLeaf_zero (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (A : Labels) {j : ℕ} (hj : j∈A)
    (hshare : T.shareLeaf (mark j false) (mark j true)) :
    productMoment D ht G A T=0 := by
  unfold productMoment
  have h (z : Name O → Configuration D.N) :
      ∏ i∈A,markedFluctuation D i T z=0 :=
    Finset.prod_eq_zero hj (ite_eq_left hshare)
  simp only [h,mul_zero,CompactTree.namedEval,integral_zero]

omit [Fintype O] in
theorem panelTrialValue_shareLeaf_zero (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) {a : ClockLevel} {T : CompactTree (Name O)}
    {L₀ : List (Name O×ClockLevel)} {R : Route (Name O)} (hR : R∈routes a L₀ T)
    (γ : Times) (ho : StrictAt (γ a) (T.retimeClocks γ)) (A : Labels) {j : ℕ} (hj : j∈A)
    (hshare : R.tree.shareLeaf (mark j false) (mark j true)) :
    panelTrialValue D ht Q w R G L A γ=0 := by
  unfold panelTrialValue
  rw [panel_eq w _ hR γ ho]
  split
  · rw [productMoment_shareLeaf_zero D ht G _ A hj ((retime_shareLeaf γ _ _ _).mpr hshare),mul_zero,mul_zero]
  · rfl

def panelSecondCharge (R : Route (Name O)) (m : ℝ) (i : ℕ) (σ : Times) : ℝ :=
  if R.tree.sharedLevel (mark i false) (mark i true)∈R.freeSlots then
    evenReplicaCharge D 1 (σ (R.tree.sharedLevel (mark i false) (mark i true))) else m

omit [Fintype O] in
theorem panelSecondCharge_regular (ht : 0<D.ρ) (R : Route (Name O)) (m : ℝ) (i : ℕ) :
    Regular (panelSecondCharge D R m i) := by
  unfold panelSecondCharge
  split
  · exact ⟨(evenReplicaCharge_measurable D ht 1).comp (measurable_pi_apply _),
      (2:ℝ)^(2*1),by positivity,fun σ => evenReplicaCharge_bound D 1 (σ _)⟩
  · exact regular_const m

omit [Fintype O] in
theorem panelSecondCharge_nonneg (R : Route (Name O)) {m : ℝ} (hm : 0 ≤ m) (i : ℕ) (σ : Times) :
    0 ≤ panelSecondCharge D R m i σ := by
  unfold panelSecondCharge
  split
  · exact evenReplicaCharge_nonneg D 1 _
  · exact hm

omit [Fintype O] in
theorem panelSecondCharge_integrateSlots (ht : 0<D.ρ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ν.real univ≤1) (R : Route (Name O)) (hL : R.freeSlots.Nodup)
    {m : ℝ} (hm : 0 ≤ m) (i : ℕ) (σ : Times) :
    integrateSlots ν (panelSecondCharge D R m i) R.freeSlots σ ≤ m+∫ q,evenReplicaCharge D 1 q ∂ν := by
  unfold panelSecondCharge
  split_ifs with h
  · refine (integrateSlots_pay_slot ν hν R.freeSlots hL _ h _ (evenReplicaCharge_nonneg D 1)
        (Integrable.of_bound (evenReplicaCharge_measurable D ht 1).aestronglyMeasurable _
          (.of_forall (evenReplicaCharge_bound D 1))) σ).trans ?_
    exact le_add_of_nonneg_left hm
  · rw [integrateSlots_constant]
    refine ((mul_le_mul_of_nonneg_right (pow_le_one₀ measureReal_nonneg hν) hm).trans_eq (one_mul _)).trans ?_
    exact le_add_of_nonneg_right (integral_nonneg (evenReplicaCharge_nonneg D 1))

set_option maxHeartbeats 2100000 in
theorem panelTrialValue_cubic_prescribed (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) {c M C b ε m : ℝ} (hw : w.Bounded c M)
    (hC : 0≤C) (hb : 0≤b) (hε : 0≤ε) (hm : 0 ≤ m)
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) (hA : A.card=3)
    {a : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    {R : Route (Name O)} (hR : R∈routes a L₀ T) (hNames : R.tree.labels=(active (O := O) A).val)
    (σ γ : Times) (hTop : γ 1=1) (hOrd : StrictAt (γ a) (T.retimeClocks γ))
    (hAgree : ∀ q∈R.freeSlots,γ q=σ q)
    (hLocal : ∀ q∈T.forkNodes,evenReplicaCharge D 1 (γ q) ≤ m)
    (j : ℕ) (hj : j∈A)
    (hTail : let q := γ (R.tree.sharedLevel (mark j false) (mark j true))
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*c)^L₀.length
    |panelTrialValue D hρ.1 Q w R G L A γ| ≤
      (W*cumulantBound A*C)*(b/2*∑ i∈A.erase j,panelSecondCharge D R m i σ+8*ε) := by
  intro W
  have hc₀ := hw.b_nonneg
  have hW₀ : 0≤W := by unfold W; positivity
  have hP : 0 ≤ (W*cumulantBound A*C)*(b/2*∑ i∈A.erase j,panelSecondCharge D R m i σ+8*ε) := by
    have := Finset.sum_nonneg (s := A.erase j) (fun i _ => panelSecondCharge_nonneg D R hm i σ)
    positivity
  by_cases h : ∃ i∈A,R.tree.shareLeaf (mark i false) (mark i true)
  · obtain ⟨i,hi,he⟩ := h
    rwa [panelTrialValue_shareLeaf_zero D hρ.1 Q w G L hR γ hOrd A hi he,abs_zero]
  unfold panelTrialValue
  rw [panel_eq w _ hR γ hOrd]
  by_cases he : StrictAt (γ a) (R.tree.retimeClocks γ)
  · rw [ite_eq_left he,abs_mul,abs_mul]
    let U := R.tree.retimeClocks γ
    have hW : |R.multiplier w γ|≤W := by
      rw [←Real.norm_eq_abs]
      exact route_coeff_bound hw hR γ
    have hS := abs_scalarFactor Q D.profile.val L hL A U
    have hT : U.labels=(active (O := O) A).val := by simpa only [U,CompactTree.retime_labels] using hNames
    have hTail' : let q := U.sharedLevel (mark j false) (mark j true)
        (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε := by
      simpa only [U,retime_sharedLevel γ hTop] using hTail
    have hB := productMoment_cubic_prescribed_abs D hn hN hρ clock hν U he.2 hT hA hC hb G hG j hj hTail'
    have hSum : ∑ i∈A.erase j,evenReplicaCharge D 1 (U.sharedLevel (mark i false) (mark i true)) ≤
        ∑ i∈A.erase j,panelSecondCharge D R m i σ := by
      apply Finset.sum_le_sum
      intro i hi
      let q := R.tree.sharedLevel (mark i false) (mark i true)
      have hi' := Finset.mem_of_mem_erase hi
      have hFalse : ¬R.tree.shareLeaf (mark i false) (mark i true) := fun e => h ⟨i,hi',e⟩
      have hq : q∈R.tree.forkNodes := CompactTree.sharedLevel_mem
        (hNames.symm ▸ (active A).nodup)
        (hNames ▸ (active_mark A i false).mpr hi') (hNames ▸ (active_mark A i true).mpr hi') hFalse
      simp only [U,retime_sharedLevel γ hTop,panelSecondCharge,←show q=R.tree.sharedLevel (mark i false) (mark i true) from rfl]
      by_cases hq' : q∈R.freeSlots
      · rw [ite_eq_left hq',hAgree q hq']
      · rw [ite_eq_right hq']
        exact hLocal q (((route_has_slot hR q).mp hq).resolve_left hq')
    have hPay := hB.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hSum (by positivity)) _) hC)
    exact (mul_le_mul hW (mul_le_mul hS hPay (abs_nonneg _) (by positivity)) (by positivity) hW₀).trans_eq (by ring)
  · rw [ite_eq_right he,abs_zero]
    exact hP

end
end SKSharp.Heat.Sites
