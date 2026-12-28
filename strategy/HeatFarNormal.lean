module
public import HeatFarChartLevels

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

variable {X : Type} (D : Trial)

mutual
  theorem sharedLevel_ge_clock (a b : X) (u : ClockLevel) (T : CompactTree X)
      (h : clockOrdered u (shapeOf T).1 (shapeOf T).2) : u≤T.sharedLevel a b := by
    cases T with
    | leaf => exact u.property.2
    | fork q ts => exact h.1.trans (sharedLevelForest_ge_clock a b q ts h.2)
  termination_by structural T
  theorem sharedLevelForest_ge_clock (a b : X) (u : ClockLevel) (ts : CompactForest X)
      (h : forestClockOrdered u (forestShapeOf ts).1 (forestShapeOf ts).2) : u ≤ sharedLevelForest a b u ts := by
    cases ts with
    | nil => exact le_rfl
    | cons T ts =>
      rw [sharedLevelForest]
      split
      · exact sharedLevel_ge_clock a b u T h.1
      · exact sharedLevelForest_ge_clock a b u ts h.2
  termination_by structural ts
end

theorem namedTrialEndpoint_rearranged (hρ : 0<D.ρ) (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    {T U : CompactTree X} (h : Rearranged T U) (hT : T.labels.Nodup) :
    namedTrialEndpoint D hρ M F T = namedTrialEndpoint D hρ M F U :=
  Rearranged.endpoint_eq (trialCompleted D hρ) D.profile.val D.s id (fun _ z => F (fun i => z i.val)) h hT rfl

theorem productPairPayoff_swapLocal (t q : Level) (w : ℝ) (m j : ℕ) (a b x y : X) (M : Finset X) :
    productPairPayoff D t q w m j a b x y M=productPairPayoff D t q w m j b a x y M := funext fun v =>
  congrArg (· * localPower D q 1 j (readAssignment v x,readAssignment v y)) (localPower_swap D t w m _ _)

theorem productPairPayoff_swapCharged (t q : Level) (w : ℝ) (m j : ℕ) (a b x y : X) (M : Finset X) :
    productPairPayoff D t q w m j a b x y M=productPairPayoff D t q w m j a b y x M := funext fun v =>
  congrArg (localPower D t w m (readAssignment v a,readAssignment v b) * ·) (localPower_swap D q 1 j _ _)

def projectedLocal (t : Level) (w : ℝ) (m : ℕ) : Option Level → Point D → ℝ
  | none => oneLeaf D t w m
  | some u => (law D)[oneLeaf D t w m | past D u]

private theorem projectedLocal_pair (hN : 2≤D.N) (hρ : 0<D.ρ) {t u : Level} (hu : u≤t) (w : ℝ) (m : ℕ) :
    (law D)[sidePair D t w m | past D u] =ᵐ[law D] projectedLocal D t w m (some u) := by
  exact (condExp_congr_ae (sidePair_cond hN hρ t w m)).trans
    (by simpa only [projectedLocal,min_eq_right hu] using (Moving.tower (D := D) (q := t) (r := u)
      (F := oneLeaf D t w m) hN hρ))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in

theorem pureCompanion_readout (hN : 2≤D.N) (hρ : 0<D.ρ) (T : CompactTree X) (hRed : T.Reduced)
    (hClock : clockOrdered 0 (shapeOf T).1 (shapeOf T).2) (hn : T.labels.Nodup)
    {a b x y : X} (hd : FourDistinct a b x y) (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hs : ¬T.shareLeaf a b) (q : Level) (hp : PureCompanion T x y q)
    (w : ℝ) (m j : ℕ) (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, T.labels.count z=1) :
    let t := T.sharedLevel a b
    ∃ u : Option Level, (∀ p∈u, p∈T.forkNodes) ∧
      namedTrialEndpoint D hρ M (productPairPayoff D t q w m j a b x y M) T =
        ∫ ω, projectedLocal D t w m u ω*fixedPairPower D q j ω ∂law D := by
  obtain ⟨S,A,rfl,hA,hY⟩ := hp
  let T := S.plug (.leaf A)
  let t := T.sharedLevel a b
  let l := S.slots
  have hsc := (clockOrdered_plug S 0 (.leaf A)).mp hClock
  obtain ⟨hOrder,hSides⟩ := slot_geometry S (.leaf A) 0 hsc.1 hsc.2.1 hRed
  have hRe : Rearranged T ((ofSlots l).plug (.leaf A)) := rearranged_slots S (.leaf A) hRed
  have hCount {U} (h : Rearranged T U) (z : X) (hz : z∈M) : U.labels.count z=1 := by
    rw [← h.labels]
    exact hM z hz
  have hNode (v : NodeSlot X) (hv : v∈l) : v.1∈T.forkNodes := slot_time_mem hv
  have hPrice := pairRoles S A a b x y q hA hY hRed (fun v hv => (hSides v hv).2.2) hl hs
  dsimp only
  change ∃ u : Option Level, (∀ p∈u, p∈T.forkNodes) ∧
    namedTrialEndpoint D hρ M (productPairPayoff D t q w m j a b x y M) T =
      ∫ ω, projectedLocal D t w m u ω*fixedPairPower D q j ω ∂law D
  cases hPrice with
  | pivotA τ hA hp =>
    have h := hRe.trans (rearranged_ofSlots_perm ((hp.trans (List.Perm.swap ..)).trans (orderedTwo_perm (τ,twig b) (q,twig y)))
      hOrder (orderedTwo_order (τ,twig b) (q,twig y)) (.leaf A))
    rw [pivotPairSlots_ofSlots,hA] at h
    have hT : t=τ := (h.level a b hn).trans (pivotPairSlots_level hd τ q)
    refine ⟨none,by simp,?_⟩
    rw [hT,namedTrialEndpoint_rearranged D hρ M _ h hn]
    exact pivotPair_readout D hρ τ q w m j M ha hb hx hy (hCount h)
  | pivotB τ hA hp =>
    have h := hRe.trans (rearranged_ofSlots_perm ((hp.trans (List.Perm.swap ..)).trans (orderedTwo_perm (τ,twig a) (q,twig y)))
      hOrder (orderedTwo_order (τ,twig a) (q,twig y)) (.leaf A))
    rw [pivotPairSlots_ofSlots,hA] at h
    have hT : t=τ := (T.sharedLevel_comm a b).trans ((h.level b a hn).trans (pivotPairSlots_level hd.swapLocal τ q))
    refine ⟨none,by simp,?_⟩
    rw [hT,namedTrialEndpoint_rearranged D hρ M _ h hn,productPairPayoff_swapLocal D τ q w m j a b x y M]
    exact pivotPair_readout D hρ τ q w m j M hb ha hx hy (hCount h)
  | branch u U hA hp hU hUL hUS =>
    let τ := U.sharedLevel a b
    have hv : (u,U)∈l := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have hu : u≤τ := sharedLevel_ge_clock a b u U (hSides _ hv).2.1
    have h := (hRe.trans (rearranged_ofSlots_perm (hp.trans (orderedTwo_perm (q,twig y) (u,U)))
      hOrder (orderedTwo_order (q,twig y) (u,U)) (.leaf A))).trans
      (orderedTwo_rearranged (q,twig y) u (U.reduced_binary hU hd.ab hUL hUS) (.leaf A))
    rw [pairBranchSlots_ofSlots,hA] at h
    have hT : t=τ := (h.level a b hn).trans (pairBranchSlots_level hd τ u q)
    refine ⟨some u,?_,?_⟩
    · intro p hp
      have : p=u := (Option.mem_some.mp hp).symm
      exact this.symm ▸ hNode _ hv
    · rw [hT,namedTrialEndpoint_rearranged D hρ M _ h hn]
      refine (branchPair_readout D hN hρ hu q w m j hd.ab M ha hb hx hy (hCount h)).trans ?_
      exact integral_congr_ae ((projectedLocal_pair D hN hρ hu w m).mono fun ω hω => congrArg (·*fixedPairPower D q j ω) hω)
  | leaves τ u hA hp =>
    rcases le_total τ u with htu|hut
    · have hm : (u,twig b)∈l := hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h := hRe.trans (rearranged_ofSlots_perm (hp.trans (orderedThree_perm (τ,twig a) (u,twig b) (q,twig y)))
        hOrder (orderedThree_order (τ,twig a) (u,twig b) (q,twig y) htu) (.leaf A))
      rw [leafPairSlots_ofSlots,hA] at h
      have hT : t=τ := (h.level a b hn).trans (leafPairSlots_level hd τ u q)
      refine ⟨some u,?_,?_⟩
      · intro p hp
        have : p=u := (Option.mem_some.mp hp).symm
        exact this.symm ▸ hNode _ hm
      · rw [hT,namedTrialEndpoint_rearranged D hρ M _ h hn]
        exact (leafPair_readout D hρ htu q w m j M ha hb hx hy (hCount h)).trans
          (integral_congr_ae ((localRedraw_cond D hN hρ htu w m).mono fun ω hω => congrArg (·*fixedPairPower D q j ω) hω))
    · have hm : (τ,twig a)∈l := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
      have hPerm : l.Perm [(q,twig y),(u,twig b),(τ,twig a)] := hp.trans ((List.Perm.swap ..).cons _)
      have h := hRe.trans (rearranged_ofSlots_perm (hPerm.trans (orderedThree_perm (u,twig b) (τ,twig a) (q,twig y)))
        hOrder (orderedThree_order (u,twig b) (τ,twig a) (q,twig y) hut) (.leaf A))
      rw [leafPairSlots_ofSlots,hA] at h
      have hT : t=u := (T.sharedLevel_comm a b).trans ((h.level b a hn).trans (leafPairSlots_level hd.swapLocal u τ q))
      refine ⟨some τ,?_,?_⟩
      · intro p hp
        have : p=τ := (Option.mem_some.mp hp).symm
        exact this.symm ▸ hNode _ hm
      · rw [hT,namedTrialEndpoint_rearranged D hρ M _ h hn,productPairPayoff_swapLocal D u q w m j a b x y M]
        exact (leafPair_readout D hρ hut q w m j M hb ha hx hy (hCount h)).trans
          (integral_congr_ae ((localRedraw_cond D hN hρ hut w m).mono fun ω hω => congrArg (·*fixedPairPower D q j ω) hω))

theorem farPair_readout (hN : 2≤D.N) (hρ : 0<D.ρ) (T : CompactTree X) (hRed : T.Reduced)
    (hClock : clockOrdered 0 (shapeOf T).1 (shapeOf T).2) (hn : T.labels.Nodup)
    {a b x y : X} (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hs : ¬T.shareLeaf a b) (hS : ¬T.shareLeaf x y) (hd : T.sharedLevel a b≠T.sharedLevel x y)
    (w : ℝ) (m j : ℕ) (M : Finset X) (ha : a∈M) (hb : b∈M) (hx : x∈M) (hy : y∈M)
    (hM : ∀ z∈M, T.labels.count z=1) :
    let t := T.sharedLevel a b
    let q := T.sharedLevel x y
    ∃ u : Option Level, (∀ p∈u,p∈T.forkNodes) ∧
      namedTrialEndpoint D hρ M (productPairPayoff D t q w m j a b x y M) T =
        ∫ ω, projectedLocal D t w m u ω*fixedPairPower D q j ω ∂law D := by
  have h4 : FourDistinct a b x y := FourDistinct.of_nodup (hl ▸ hn)
  rcases pureCompanion_of_four T hRed hn x y a b hl hS hd with h|h
  · exact pureCompanion_readout D hN hρ T hRed hClock hn h4 hl hs _ h w m j M ha hb hx hy hM
  · have hl' : T.labels=y ::ₘ x ::ₘ a ::ₘ b ::ₘ 0 := hl.trans (cons_swap ..)
    dsimp only
    rw [productPairPayoff_swapCharged D _ _ w m j a b x y M]
    exact pureCompanion_readout D hN hρ T hRed hClock hn h4.swapCharged hl' hs _ h w m j M ha hb hy hx hM

end
end SKSharp.Heat.Spine
