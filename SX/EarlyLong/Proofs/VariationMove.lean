module
public import SX.EarlyLong.Statements.Variation
public import HeatTwoInactive
public import HeatCubicTrialFamily
public import HeatCubicSitePayoff
public import HeatMarkedNames
public import KCompactRetimingTrim
public import PlacementOrder

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL SKSharp.Heat.Sites SKSharp.Heat.Cubic SKSharp.Heat.MarkedNames SKSharp.Heat.Placement

set_option maxHeartbeats 1000000

public theorem VariationMove : SKSharp.EL.VariationMoveStatement := by
  intro s r hr σ f x hx y hy hxy
  dsimp only
  have hord : ∀ q ∈ r.cell σ, (physicalFork f.stem q f.child).orderedForks := by
    intro q hq
    have hstrict : StrictAt 0 (r.tree σ q) := hq.2
    rw [← f.plug q hq]
    exact hstrict.2
  have hlab : ∀ q ∈ r.cell σ,
      (physicalFork f.stem q f.child).labels = (active ({r.i, r.j} : Finset ℕ)).val := by
    intro q hq
    rw [← f.plug q hq]
    change (r.path.tree.retimeClocks (r.assignment σ q)).labels = _
    simpa only [SKSharp.Heat.CompactTree.retime_labels] using hr.labels
  have hnd : ∀ q ∈ r.cell σ, (physicalFork f.stem q f.child).labels.Nodup := by
    intro q hq
    rw [hlab q hq]
    exact Finset.nodup _
  have hA : ∀ q ∈ r.cell σ, ∀ m ∈ ({r.i, r.j} : Finset ℕ),
      markLeft m ∈ (physicalFork f.stem q f.child).labels ∧
        markRight m ∈ (physicalFork f.stem q f.child).labels := by
    intro q hq m hm
    rw [hlab q hq]
    exact ⟨Finset.mem_val.mpr ((active_mark _ m false).mpr hm),
      Finset.mem_val.mpr ((active_mark _ m true).mpr hm)⟩
  have hphys : ∀ q ∈ r.cell σ, r.physical s σ q =
      productMoment s.D s.time.1 (fun _ => (1 : ℝ)) ({r.i, r.j} : Finset ℕ)
        (physicalFork f.stem q f.child) := by
    intro q hq
    unfold SKSharp.EL.VRoute.physical
    rw [f.plug q hq, endpointProductMoment_ordered _ _ _ _ _ _ (hord q hq)]
    rfl
  have hpay : ∀ l ∈ ({r.i, r.j} : Finset ℕ),
      sitePairPayoff s.D (physicalFork f.stem x f.child) l =
        SKSharp.EL.VCut.payoff (r := r) (σ := σ) s l := by
    intro l hl
    obtain ⟨hshared, hseparate⟩ := hr.reads σ x l hl
    funext u v
    unfold sitePairPayoff SKSharp.EL.VCut.payoff
    rw [← f.plug x hx]
    simp only [hseparate, hshared, ↓reduceIte]
  rw [hphys y hy, hphys x hx]
  refine ⟨fun hno => ?_, fun a b hab => ?_⟩
  · exact SKSharp.Heat.Sites.productMoment_inactive s.D s.time.1 hxy (hord x hx) (hord y hy)
      (hnd x hx) (fun _ => (1 : ℝ)) (by intro u v _; rfl) (hA x hx) f.compatible
      (fun ⟨a, b, h⟩ => hno ⟨a, b, h⟩)
  · have hmove := SKSharp.Heat.Sites.productMoment_compatible s.D s.time.1 hxy
      (hord x hx) (hord y hy) (hnd x hx) (fun _ => (1 : ℝ))
      (by intro u v _; rfl) (hA x hx) f.compatible hab
    refine hmove.trans ?_
    unfold SKSharp.EL.VCut.cross SKSharp.Heat.Cubic.twoValue
    simp only [hpay r.i (by simp), hpay r.j (by simp), Function.comp_apply]

end SKSharp.EarlyLong.Proofs
