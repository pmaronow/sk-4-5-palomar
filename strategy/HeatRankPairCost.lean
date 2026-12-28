module
public import WeakClock
public import HeatNamedPairRestoration
public import HeatRankCutoff

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart

variable (D : Trial) {X : Type}

def paidBirthCost (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (r : Level → ℝ) :
    Option Level → Option Level → ℝ
  | none, _ => 0
  | some q, s => r q*farEnvelope D hρ w m 4 t p q (s.getD q)

theorem paidBirthCost_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ)
    (r : Level → ℝ) (hr : ∀ q,0≤r q) (q s : Option Level) :
    0 ≤ paidBirthCost D hρ t p w m r q s := by
  cases q with
  | none => exact le_rfl
  | some q => exact mul_nonneg (hr q) (farEnvelope_nonneg D hD hρ w m 4 t p q (s.getD q))

def paidPairEnvelope (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (U J : ℝ)
    (r : Level → ℝ) (z s : Option Level) : ℝ :=
  Real.sqrt U*Real.sqrt J+paidBirthCost D hρ t p w m r z s+paidBirthCost D hρ t p w m r s z

theorem paidPairEnvelope_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (U J : ℝ)
    (r : Level → ℝ) (hr : ∀ q,0≤r q) (z s : Option Level) : 0 ≤ paidPairEnvelope D hρ t p w m U J r z s :=
  add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (paidBirthCost_nonneg D hD hρ t p w m r hr z s)) (paidBirthCost_nonneg D hD hρ t p w m r hr s z)

private theorem split_member_options {u t p : Level} {z s : Option Level}
    (hu : u∈({t,p} ∪ addedLevels z ∪ addedLevels s : Finset Level)) :
    u=t ∨ u=p ∨ u∈z ∨ u∈s := by
  rw [Finset.mem_union,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
  have added (v : Option Level) : u∈addedLevels v ↔ u∈v := by
    cases v with
    | none => simp [addedLevels]
    | some v => simp [addedLevels,eq_comm]
  rw [added z,added s] at hu
  tauto

def prescribedCharge (m : ℕ) (q : Level) (J : ℝ) : Prop :=
  replicaMoment D q 1 8 ≤ J ∨ m=0 ∧ replicaMoment D q 1 4 ≤ Real.sqrt J

private theorem read_square (t : Level) (w : ℝ) (m : ℕ) :
    (∫ ω, (localPower D t w m ω.2)^2 ∂replicaLaw D t)=replicaMoment D t w (2*m) := by
  unfold localPower replicaMoment
  simp only [←pow_mul,Nat.mul_comm m 2]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in

theorem namedFour_paidPairEnvelope {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hR : T.Reduced) (hd : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hab : a≠b) (hxy : x≠y) (hO : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, T.labels.count z=1) {t p q : Level} (ht : T.sharedLevel a b=t) (hq : T.sharedLevel x y=q)
    (z s : Option Level) (hZ : T.forkNodes⊆({t,p} ∪ addedLevels z ∪ addedLevels s))
    (r : Level → ℝ) (hr₀ : ∀ q, 0≤r q) (hr₁ : ∀ q, r q≤1)
    (w : ℝ) (m : ℕ) {U J : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    (hJ : ∀ v∈({t,p}:Finset Level), prescribedCharge D m v J) :
    r q*namedTrialEndpoint D hρ.1 M (productPairPayoff D t q w m 4 a b x y M) T≤
      paidPairEnvelope D hρ.1 t p w m U J r z s := by
  have hWorld : 2≤D.N := by rw [hN]; omega
  have hLA : a∈T.labels := Multiset.count_pos.mp (by rw [hM a ha]; decide)
  have hLB : b∈T.labels := Multiset.count_pos.mp (by rw [hM b hb]; decide)
  have hLX : x∈T.labels := Multiset.count_pos.mp (by rw [hM x hx]; decide)
  have hLY : y∈T.labels := Multiset.count_pos.mp (by rw [hM y hy]; decide)
  have hz₀ := paidBirthCost_nonneg D hWorld hρ.1 t p w m r hr₀ z s
  have hs₀ := paidBirthCost_nonneg D hWorld hρ.1 t p w m r hr₀ s z
  by_cases hp : q∈({t,p}:Finset Level)
  · have hBound : namedTrialEndpoint D hρ.1 M (productPairPayoff D t q w m 4 a b x y M) T ≤
        Real.sqrt U * Real.sqrt J := by
      rcases hJ q hp with hJ' | ⟨rfl,hJ'⟩
      · have h := namedTrialEndpoint_twoPair_holder D hn hN hρ clock hν T ho hd
          hab hxy hLA hLB hLX hLY hO hS M ha hb hx hy (localPower D t w m) (localPower D q 1 4)
        rw [ht,hq,read_square D t w m,read_square D q 1 4] at h
        exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hJ')
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg U))
      · let _ : IsProbabilityMeasure (replicaLaw D t) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
        simp only [replicaMoment,mul_zero,pow_zero,integral_const,probReal_univ,one_smul] at hU
        have h := namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hd hxy hLX hLY hS (localPower D q 1 4) M hx hy
        rw [hq] at h
        have he : productPairPayoff D t q w 0 4 a b x y M =
            fun v => localPower D q 1 4 (readAssignment v x, readAssignment v y) := by
          funext v
          simp only [productPairPayoff,localPower,pow_zero,one_mul]
        rw [he,h]
        exact hJ'.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hU))
    refine (mul_le_mul_of_nonneg_left hBound (hr₀ q)).trans ?_
    exact ((mul_le_mul_of_nonneg_right (hr₁ q) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
      (one_mul _)).trans (by unfold paidPairEnvelope; linarith only [hz₀,hs₀])
  · have hq' : q∈T.forkNodes := hq ▸ sharedLevel_mem hd hLX hLY hS
    have hqt : q≠t := fun h => hp (h ▸ Finset.mem_insert_self t {p})
    have hqp : q≠p := fun h => hp (by rw [h]; simp)
    have hClock := Sites.forward 0 T (Deletion.from_strict ho)
    have hDistinct : T.sharedLevel a b≠T.sharedLevel x y := by rw [ht,hq]; exact Ne.symm hqt
    obtain ⟨u,hu,hV⟩ := farPair_readout D hWorld hρ.1 T hR hClock hd hl hO hS hDistinct w m 4 M ha hb hx hy hM
    rw [ht,hq,←optionalMoment_integral D hWorld hρ.1] at hV
    rw [hV]
    have hLevels (v : Level) (hv : v∈u) := split_member_options (hZ (hu v hv))
    have hPay (r₁ r' : Option Level) (hr : q∈r₁)
        (hC : ∀ v∈u,v=t ∨ v=p ∨ v∈r₁ ∨ v∈r') :
        r q*optionalMoment D hρ.1 w m 4 t q u≤paidBirthCost D hρ.1 t p w m r r₁ r' := by
      cases r₁ with
      | none => simp at hr
      | some q' =>
        have he : q=q' := (Option.mem_some.mp hr).symm
        subst q'
        refine mul_le_mul_of_nonneg_left
          (optionalMoment_le_farEnvelope D hWorld hρ.1 w m 4 t p q (r'.getD q) u ?_) (hr₀ q)
        intro v hv
        rcases hC v hv with h|h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ((Option.mem_some.mp h).symm)))
        · cases r' with
          | none => simp at h
          | some r' => exact .inr (.inr (.inr ((Option.mem_some.mp h).symm)))
    rcases split_member_options (hZ hq') with H|H|H|H
    · exact False.elim (hqt H)
    · exact False.elim (hqp H)
    · exact (hPay z s H hLevels).trans (by unfold paidPairEnvelope; linarith only [hz₀,hs₀,mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg J)])
    · exact (hPay s z H (by intro v hv; have := hLevels v hv; tauto)).trans
        (by unfold paidPairEnvelope; linarith only [hz₀,hs₀,mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg J)])

end
end SKSharp.Heat.Spine
