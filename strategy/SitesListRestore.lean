module
public import WeakClock
public import SitesListPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity SKSharp.Heat.CompactRow

variable (D : Trial) {X : Type} {n : ℕ}

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
theorem namedFour_restored_choice (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hR : T.Reduced) (hd : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hab : a≠b) (hxy : x≠y) (hO : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M) (hM : ∀ z∈M, T.labels.count z=1)
    {t q : Level} {ι : Type*} {E : ι → Level} (i₀ : ι) (ht : T.sharedLevel a b=t) (hq : T.sharedLevel x y=q)
    (hFt : t∈freeSupport D) (hFq : q∈freeSupport D)
    (z s : Option Level) (hZ : ∀ v ∈ T.forkNodes, v ∈ range E ∨ v ∈ z ∨ v ∈ s)
    {w : ℝ} (hw : 0<w) (m : ℕ) {U J : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    (he : E i₀=t) (hJ : ∀ i, replicaMoment D (E i) 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    ∃ i, namedTrialEndpoint D hρ.1 M (namedFour D M a b x y (fun σ τ => localRestPower D hN (Q.center t) w m σ *
      |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)) T≤
      restMultiplier D m*(pairPrice D hρ.1 t (E i) w m U J z s+weightRestError D w m U) := by
  let Q := ofTrial D hn hρ clock
  let F := namedFour D M a b x y (fun σ τ => localRestPower D hN (Q.center t) w m σ *
    |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)
  let G := namedFour D M a b x y (fun σ τ =>
    (localPower D t w m σ+oldRestOffset D w m)*(localPower D q 1 4 τ+chargeRestOffset D))
  let a₀ := restMultiplier D m
  obtain ⟨i,hi⟩ := namedFour_choose_price D hn hN hρ clock hν T ho hR hd hl hab hxy hO hS M ha hb
    hx hy hM i₀ ht hq z s hZ w m hU he hJ
  refine ⟨i,?_⟩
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
    hi _) _

end
end SKSharp.Heat.Spine
