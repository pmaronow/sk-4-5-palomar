module
public import WeakClock
public import HeatBirthIntegrated

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart

variable (D : Trial) {X : Type}

variable {ι : Type*}

theorem departure_choice {E : ι → Level} (i₀ : ι)
    {z s u : Option Level}
    (hu : ∀ v ∈ u, v ∈ range E ∨ v ∈ z ∨ v ∈ s) :
    ∃ i, ∀ v ∈ u, v = E i ∨ v ∈ z ∨ v ∈ s := by
  by_cases hx : ∃ i, E i ∈ u
  · obtain ⟨i,hi⟩ := hx
    refine ⟨i,fun v hv => .inl ?_⟩
    cases u with
    | none => simp at hi
    | some a => exact (Option.mem_some.mp hv).symm.trans (Option.mem_some.mp hi)
  · refine ⟨i₀,fun v hv => .inr ?_⟩
    rcases hu _ hv with ⟨j,rfl⟩|h
    · exact False.elim (hx ⟨j,hv⟩)
    · exact h

lemma fork_options {P : Finset Level} {z s : Option Level} {v : Level}
    (h : v ∈ (P ∪ addedLevels z ∪ addedLevels s)) : v ∈ P ∨ v ∈ z ∨ v ∈ s := by
  have add (r : Option Level) : v ∈ addedLevels r ↔ v ∈ r := by
    cases r <;> simp [addedLevels,eq_comm]
  simpa only [Finset.mem_union,add,or_assoc] using h

private theorem list_square (t : Level) (w : ℝ) (m : ℕ) :
    (∫ ω, (localPower D t w m ω.2)^2 ∂replicaLaw D t)=replicaMoment D t w (2*m) := by
  unfold localPower replicaMoment
  simp only [←pow_mul,Nat.mul_comm m 2]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in

theorem namedFour_choose_price {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hR : T.Reduced) (hd : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hab : a≠b) (hxy : x≠y) (hO : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, T.labels.count z=1) {t q : Level} {E : ι → Level} (i₀ : ι) (ht : T.sharedLevel a b=t) (hq : T.sharedLevel x y=q)
    (z s : Option Level) (hZ : ∀ v ∈ T.forkNodes, v ∈ range E ∨ v ∈ z ∨ v ∈ s)
    (w : ℝ) (m : ℕ) {U J : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    (he : E i₀=t) (hJ : ∀ i, replicaMoment D (E i) 1 8≤J) :
    ∃ i, namedTrialEndpoint D hρ.1 M (productPairPayoff D t q w m 4 a b x y M) T≤
      pairPrice D hρ.1 t (E i) w m U J z s := by
  have hWorld : 2≤D.N := by rw [hN]; omega
  have hLA : a∈T.labels := Multiset.count_pos.mp (by rw [hM a ha]; decide)
  have hLB : b∈T.labels := Multiset.count_pos.mp (by rw [hM b hb]; decide)
  have hLX : x∈T.labels := Multiset.count_pos.mp (by rw [hM x hx]; decide)
  have hLY : y∈T.labels := Multiset.count_pos.mp (by rw [hM y hy]; decide)
  have hz₀ (i : ι) := birthCost_nonneg D hWorld hρ.1 t (E i) w m z s
  have hs₀ (i : ι) := birthCost_nonneg D hWorld hρ.1 t (E i) w m s z
  by_cases hp : q∈range E
  · obtain ⟨i,rfl⟩ := hp
    refine ⟨i,?_⟩
    have h := namedTrialEndpoint_twoPair_holder D hn hN hρ clock hν T ho hd
      hab hxy hLA hLB hLX hLY hO hS M ha hb hx hy (localPower D t w m) (localPower D (E i) 1 4)
    rw [ht,hq,list_square D t w m,list_square D (E i) 1 4] at h
    have h' := mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt (hJ i))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg U)
    exact h.trans (h'.trans (by unfold pairPrice; linarith only [hz₀ i,hs₀ i]))
  · have hq' : q∈T.forkNodes := hq ▸ sharedLevel_mem hd hLX hLY hS
    have hqt : q≠t := fun h => hp ⟨i₀,he.trans h.symm⟩
    have hClock := Sites.forward 0 T (Deletion.from_strict ho)
    have hDistinct : T.sharedLevel a b≠T.sharedLevel x y := by rw [ht,hq]; exact Ne.symm hqt
    obtain ⟨u,hu,hV⟩ := farPair_readout D hWorld hρ.1 T hR hClock hd hl hO hS hDistinct w m 4 M ha hb hx hy hM
    rw [ht,hq,←optionalMoment_integral D hWorld hρ.1] at hV
    rw [hV]
    obtain ⟨i,hCut⟩ := departure_choice (E := E) i₀ (u := u) (z := z) (s := s)
      (fun v hv => hZ _ (hu _ hv))
    refine ⟨i,?_⟩
    let p := E i
    have hLevels (v : Level) (hv : v∈u) : v=t ∨ v=p ∨ v∈z ∨ v∈s := .inr (hCut _ hv)
    have hPay (r r' : Option Level) (hr : q∈r)
        (hC : ∀ v∈u,v=t ∨ v=p ∨ v∈r ∨ v∈r') :
        optionalMoment D hρ.1 w m 4 t q u≤birthCost D hρ.1 t p w m r r' := by
      cases r with
      | none => simp at hr
      | some q' =>
        have he : q=q' := (Option.mem_some.mp hr).symm
        subst q'
        refine optionalMoment_le_farEnvelope D hWorld hρ.1 w m 4 t p q (r'.getD q) u ?_
        intro v hv
        rcases hC v hv with h|h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ((Option.mem_some.mp h).symm)))
        · cases r' with
          | none => simp at h
          | some r' => exact .inr (.inr (.inr ((Option.mem_some.mp h).symm)))
    rcases (hZ q hq').resolve_left hp with H|H
    · exact (hPay z s H hLevels).trans (by unfold pairPrice; linarith only [hz₀ i,hs₀ i,mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg J)])
    · exact (hPay s z H (by intro v hv; have := hLevels v hv; tauto)).trans
        (by unfold pairPrice; linarith only [hz₀ i,hs₀ i,mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg J)])

end
end SKSharp.Heat.Spine
