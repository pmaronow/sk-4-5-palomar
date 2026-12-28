module
public import WeakClock
public import HeatNamedPairCost

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity CompactRow

variable (D : Trial) {X : Type} {n : ℕ}

def oldRestOffset (w : ℝ) (m : ℕ) : ℝ := if m=0 then 0 else (2/((D.N:ℝ)*w))^m

abbrev chargeRestOffset : ℝ := (2/(D.N:ℝ))^4

abbrev restMultiplier (m : ℕ) : ℝ := (2:ℝ)^(m+1) * (incidentVariance D)^4

def weightRestError (w : ℝ) (m : ℕ) (U : ℝ) : ℝ :=
  chargeRestOffset D*(1+U)+oldRestOffset D w m*(16+chargeRestOffset D)

theorem oldRestOffset_nonneg (w : ℝ) (hw : 0<w) (m : ℕ) : 0≤oldRestOffset D w m := by
  unfold oldRestOffset
  split <;> positivity

set_option backward.isDefEq.respectTransparency false in
theorem rest_pair_product_power_zeroSafe (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) {t q : Level} (ht : t∈freeSupport D) (hq : q∈freeSupport D)
    {w : ℝ} (hw : 0<w) (m : ℕ) (σ τ : PairSpin D) :
    let Q := ofTrial D hn hρ clock
    localRestPower D hN (Q.center t) w m σ *
      |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4 ≤
    restMultiplier D m*((localPower D t w m σ+oldRestOffset D w m)*(localPower D q 1 4 τ+chargeRestOffset D)) := by
  have h := rest_pair_product_power D hn hN hρ clock ht hq hw m σ τ
  by_cases hm : m=0
  · subst m
    have hz : oldRestOffset D w 0=0 := rfl
    rw [hz]
    simp only [localRestPower,localPower,pow_zero,one_mul] at h ⊢
    exact h.trans_eq (by ring)
  · unfold oldRestOffset
    rw [ite_eq_right hm]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (add_nonneg (localPower_nonneg D ..) (by positivity))
      (add_nonneg (localPower_nonneg D ..) (by positivity))))
    change (2:ℝ)^m * (incidentVariance D)^4≤(2:ℝ)^(m+1)*(incidentVariance D)^4
    rw [pow_succ (2:ℝ) m]
    have h₀ : 0≤(2:ℝ)^m * (incidentVariance D)^4 := by positivity
    nlinarith only [h₀]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
theorem namedFour_restored_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hR : T.Reduced) (hd : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hab : a≠b) (hxy : x≠y) (hO : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M) (hM : ∀ z∈M, T.labels.count z=1)
    {t p q : Level} (ht : T.sharedLevel a b=t) (hq : T.sharedLevel x y=q)
    (hFt : t∈freeSupport D) (hFq : q∈freeSupport D)
    (z s : Option Level) (hZ : T.forkNodes⊆({t,p} ∪ addedLevels z ∪ addedLevels s))
    {w : ℝ} (hw : 0<w) (m : ℕ) {U J : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    (hJ : ∀ v∈({t,p}:Finset Level), replicaMoment D v 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    namedTrialEndpoint D hρ.1 M (namedFour D M a b x y (fun σ τ => localRestPower D hN (Q.center t) w m σ *
      |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)) T≤
      restMultiplier D m*(pairPrice D hρ.1 t p w m U J z s+weightRestError D w m U) := by
  let Q := ofTrial D hn hρ clock
  let F := namedFour D M a b x y (fun σ τ => localRestPower D hN (Q.center t) w m σ *
    |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)
  let G := namedFour D M a b x y (fun σ τ =>
    (localPower D t w m σ+oldRestOffset D w m)*(localPower D q 1 4 τ+chargeRestOffset D))
  let a₀ := restMultiplier D m
  change namedTrialEndpoint D hρ.1 M F T≤a₀*_
  have hF (v : Assignment (Configuration D.N) M) : F v≤a₀*G v+0*G v := by
    rw [zero_mul,add_zero]
    exact rest_pair_product_power_zeroSafe D hn hN hρ clock hFt hFq hw m _ _
  have hMon := namedTrialEndpoint_mono_scale D hρ.1 T M F G G a₀ 0 hF
  simp only [zero_mul,add_zero] at hMon
  have hL (x : X) (hx : x∈M) : x∈T.labels := Multiset.count_pos.mp (by rw [hM x hx]; decide)
  refine hMon.trans (mul_le_mul_of_nonneg_left ?_ (by unfold a₀; positivity))
  refine (namedPairPower_offset D hn hN hρ clock hν T ho hd hab (hL _ ha) (hL _ hb) hO M ha hb t q ht w m hU
    (oldRestOffset_nonneg D w hw m) (by positivity : 0≤chargeRestOffset D)).trans ?_
  unfold weightRestError
  rw [←add_assoc]
  exact add_le_add_left (add_le_add_left
    (namedFour_pairPrice D hn hN hρ clock hν T ho hR hd hl hab hxy hO hS M ha hb hx hy hM ht hq z s hZ w m hU hJ) _) _

end
end SKSharp.Heat.Spine
