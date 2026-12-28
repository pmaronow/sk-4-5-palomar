module
public import WeakClock
public import HeatFarFubini
public import HeatWorldMoment
public import HeatTrimSelected
public import SitesNative

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart

variable (D : Trial) {X : Type}

def birthCost (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) :
    Option Level → Option Level → ℝ
  | none, _ => 0
  | some q, s => farEnvelope D hρ w m 4 t p q (s.getD q)

theorem birthCost_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ)
    (q s : Option Level) : 0≤birthCost D hρ t p w m q s := by
  cases q with
  | none => exact le_rfl
  | some q => exact farEnvelope_nonneg D hD hρ w m 4 t p q (s.getD q)

theorem birthCost_bound (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ)
    (q s : Option Level) : birthCost D hρ t p w m q s≤5*((2/|w|)^m*16) := by
  cases q with
  | none => exact by unfold birthCost; positivity
  | some q =>
    simpa only [birthCost,show (2:ℝ)^4=16 by norm_num] using
      farEnvelope_bound D hD hρ w m 4 t p q (s.getD q)

def pairPrice (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (U J : ℝ) (z s : Option Level) :
    ℝ := Real.sqrt U*Real.sqrt J + birthCost D hρ t p w m z s + birthCost D hρ t p w m s z

theorem pairPrice_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (U J : ℝ)
    (z s : Option Level) : 0≤pairPrice D hρ t p w m U J z s :=
  add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (birthCost_nonneg D hD hρ t p w m z s)) (birthCost_nonneg D hD hρ t p w m s z)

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

private theorem read_square (t : Level) (w : ℝ) (m : ℕ) :
    (∫ ω, (localPower D t w m ω.2)^2 ∂replicaLaw D t)=replicaMoment D t w (2*m) := by
  unfold localPower replicaMoment
  simp only [←pow_mul,Nat.mul_comm m 2]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in

theorem namedFour_pairPrice {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hR : T.Reduced) (hd : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hab : a≠b) (hxy : x≠y) (hO : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, T.labels.count z=1) {t p q : Level} (ht : T.sharedLevel a b=t) (hq : T.sharedLevel x y=q)
    (z s : Option Level) (hZ : T.forkNodes⊆({t,p} ∪ addedLevels z ∪ addedLevels s))
    (w : ℝ) (m : ℕ) {U J : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    (hJ : ∀ v∈({t,p}:Finset Level), replicaMoment D v 1 8≤J) :
    namedTrialEndpoint D hρ.1 M (productPairPayoff D t q w m 4 a b x y M) T≤
      pairPrice D hρ.1 t p w m U J z s := by
  have hWorld : 2≤D.N := by rw [hN]; omega
  have hLA : a∈T.labels := Multiset.count_pos.mp (by rw [hM a ha]; decide)
  have hLB : b∈T.labels := Multiset.count_pos.mp (by rw [hM b hb]; decide)
  have hLX : x∈T.labels := Multiset.count_pos.mp (by rw [hM x hx]; decide)
  have hLY : y∈T.labels := Multiset.count_pos.mp (by rw [hM y hy]; decide)
  have hz₀ := birthCost_nonneg D hWorld hρ.1 t p w m z s
  have hs₀ := birthCost_nonneg D hWorld hρ.1 t p w m s z
  by_cases hp : q∈({t,p}:Finset Level)
  · have h := namedTrialEndpoint_twoPair_holder D hn hN hρ clock hν T ho hd
      hab hxy hLA hLB hLX hLY hO hS M ha hb hx hy (localPower D t w m) (localPower D q 1 4)
    rw [ht,hq,read_square D t w m,read_square D q 1 4] at h
    have h' := mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt (hJ q hp))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg U)
    exact h.trans (h'.trans (by unfold pairPrice; linarith only [hz₀,hs₀]))
  · have hq' : q∈T.forkNodes := hq ▸ sharedLevel_mem hd hLX hLY hS
    have hqt : q≠t := fun h => hp (h ▸ Finset.mem_insert_self t {p})
    have hqp : q≠p := fun h => hp (by rw [h]; simp)
    have hClock := Sites.forward 0 T (Deletion.from_strict ho)
    have hDistinct : T.sharedLevel a b≠T.sharedLevel x y := by rw [ht,hq]; exact Ne.symm hqt
    obtain ⟨u,hu,hV⟩ := farPair_readout D hWorld hρ.1 T hR hClock hd hl hO hS hDistinct w m 4 M ha hb hx hy hM
    rw [ht,hq,←optionalMoment_integral D hWorld hρ.1] at hV
    rw [hV]
    have hLevels (v : Level) (hv : v∈u) := split_member_options (hZ (hu v hv))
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
    rcases split_member_options (hZ hq') with H|H|H|H
    · exact False.elim (hqt H)
    · exact False.elim (hqp H)
    · exact (hPay z s H hLevels).trans (by unfold pairPrice; linarith only [hz₀,hs₀,mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg J)])
    · exact (hPay s z H (by intro v hv; have := hLevels v hv; tauto)).trans
        (by unfold pairPrice; linarith only [hz₀,hs₀,mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg J)])

end
end SKSharp.Heat.Spine
