module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity Scalar
open SKSharp.Primitive

private theorem rootPanelAt_update_pivot {X : Type} (T : CompactTree X) (τ σ : Times)
    (p t : ClockLevel) (hp : p ∈ T.forkNodes) :
    rootPanelAt 0 T (Function.update τ p t) σ =
      Function.update (rootPanelAt 0 T τ σ) p t := by
  funext q
  by_cases hq : q = p
  · subst q
    simp only [rootPanelAt, panelAt_of_mem _ _ _ hp, Function.update_self]
  · rw [Function.update_of_ne hq]
    by_cases hf : q ∈ T.forkNodes
    · simp only [rootPanelAt, panelAt_of_mem _ _ _ hf, Function.update_of_ne hq]
    · simp only [rootPanelAt, panelAt_of_nmem _ _ _ hf]

private theorem free_mass_bound {β : ℝ} (r : Row β) :
    ‖r.D.s‖ + (freeMeasure r.D).real univ ≤ 2 := by
  have : IsFiniteMeasure (freeMeasure r.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite r.D.profile.val r.D.s
  have hs := r.D.floorRange
  have hmass : (freeMeasure r.D).real univ = 1 - r.D.s := by
    unfold Measure.real freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [hs.2])]
  rw [hmass, Real.norm_eq_abs, abs_of_pos hs.1]
  linarith [hs.1]

private theorem primitive_far_ordered_point {β : ℝ} {r : Row β} {o : Order r}
    {Z : Type} [MeasurableSpace Z] (T : Template o) (d : Family o Z) (R : RouteOn o)
    (hMotion : T.motion d) (hR : R ∈ T.activeRoutes) (hNames : namesOK o R)
    (hSquares : TwoSquares o) (k : ℕ) (hScale : Scale T R k)
    (z : Z) (hG : bounded o (d.G z))
    (hValid : ShiftAt 0 T.pivotStamp T.tree (T.lift (d.x z)) (d.t z) (d.lo z) (d.hi z))
    (hCoefZ : ∀ σ,
      StrictAt 0 (R.tree.retimeClocks (T.atTime (d.x z) σ)) →
      StrictAt 0 (R.tree.retimeClocks (T.atTime (d.other z) σ)) →
      |weight o R (T.atTime (d.other z) σ) - weight o R (T.atTime (d.x z) σ)| ≤
        price o k * rise d z)
    (σ : Times)
    (hRouteU0 : StrictAt 0 (R.tree.retimeClocks (T.atTime (d.x z) σ)))
    (hNear : ¬shiftNear R.freeSlots σ (d.lo z) (d.hi z)) :
    |T.moved d R z σ| ≤ price o k *
      (rise d z * amount o * total o R σ + |T.physical d R (z,σ)|) := by
  let u := T.atTime (d.x z) σ
  let v := T.atTime (d.other z) σ
  let v' := Function.update u T.pivotStamp (d.t z)
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hMotion
  have hpiv : T.pivotStamp ∈ T.tree.forkNodes := hm.pivot
  have hpne0 : T.pivotStamp ≠ 0 := hm.pivot_ne_root
  have hpne1 : T.pivotStamp ≠ 1 := hm.pivot_ne_top
  have hRc : R ∈ T.choices := (List.mem_filter.mp hR).1
  have hall : allFree o R := of_decide_eq_true (List.mem_filter.mp hR).2
  have hTop : (1 : ClockLevel) ∉ R.freeSlots := by
    intro h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp ((freeSlots_sub hRc).subset h)
    exact T.top q hq he
  have hTime : v = v' := by
    change rootPanelAt 0 T.tree (T.lift ((d.x z).1, d.t z)) σ =
      Function.update (rootPanelAt 0 T.tree (T.lift (d.x z)) σ) T.pivotStamp (d.t z)
    rw [T.update]
    exact rootPanelAt_update_pivot T.tree _ _ _ _ hpiv
  have hOrders := hm.orders z hValid σ
  change StrictAt (u 0) (T.tree.retimeClocks u) ∧
    StrictAt (v' 0) (T.tree.retimeClocks v') ∧
    SameOrder u v' (insert 0 T.tree.forkNodes) at hOrders
  have hu0 : u 0 = 0 := hm.rootPanelAt_root z σ
  have hv'0 : v' 0 = 0 := by
    dsimp [v']
    rw [Function.update_of_ne (Ne.symm hpne0)]
    exact hu0
  have hPanelU : StrictAt 0 (T.tree.retimeClocks u) := by
    simpa only [hu0] using hOrders.1
  have hPanelV : StrictAt 0 (T.tree.retimeClocks v') := by
    simpa only [hv'0] using hOrders.2.1
  have hMask := hm.orderMask z hValid σ T.unused hRc hTop hNear
  change StrictAt (u 0) (R.tree.retimeClocks u) ↔
    StrictAt (v' 0) (R.tree.retimeClocks v') at hMask
  have hRouteU : StrictAt (u 0) (R.tree.retimeClocks u) := by
    simpa only [hu0] using hRouteU0
  have hRouteU0 : StrictAt 0 (R.tree.retimeClocks u) := by
    simpa only [hu0] using hRouteU
  have hRouteV : StrictAt (v' 0) (R.tree.retimeClocks v') := hMask.mp hRouteU
  have hRouteV0 : StrictAt 0 (R.tree.retimeClocks v') := by
    simpa only [hv'0] using hRouteV
  have hAway : (z,σ) ∈ shiftAwaySet 0 T.pivotStamp T.tree R
      (T.lift ∘ d.x) d.t d.lo d.hi := ⟨hNear, hRouteU, hRouteV⟩
  have hSlot (i : ℕ) (hi : i ∈ marksA o) :
      u (R.tree.sharedLevel (mark i false) (mark i true)) =
        σ (R.tree.sharedLevel (mark i false) (mark i true)) := by
    have hfree := hall i hi
    have hnot := freeSlots_disjoint T.unused hRc hfree
    have hne1 : R.tree.sharedLevel (mark i false) (mark i true) ≠ 1 := by
      obtain ⟨q, hq, he⟩ := List.mem_map.mp ((freeSlots_sub hRc).subset hfree)
      have hq1 : q.2 ≠ 1 := T.top q hq
      rw [he] at hq1
      exact hq1
    exact rootPanelAt_free σ hnot hne1
  have htotSlot (i : ℕ) (hi : i ∈ marksA o) :
      productReplicaPower r.D 2 (R.tree.retimeClocks u) i =
        frozenReplicaCharge r.D R.tree σ 1 i := by
    have h := frozenReplicaCharge_eq r.D R.tree σ u (hm.rootPanelAt_top z σ) 1 i (hSlot i hi)
    rw [mul_one] at h
    exact h
  have hsum : ∑ i ∈ marksA o, productReplicaPower r.D 2 (R.tree.retimeClocks u) i =
      total o R σ := by
    unfold total
    exact Finset.sum_congr rfl htotSlot
  let E := endpointProductMoment r.D r.ht.1 (SKUpper.clip o.b) (d.G z)
    (marksA o) (R.tree.retimeClocks u)
  let F := endpointProductMoment r.D r.ht.1 (SKUpper.clip o.b) (d.G z)
    (marksA o) (R.tree.retimeClocks v')
  have hLabelsU : (R.tree.retimeClocks u).labels = (active (O := JointName o.h) (marksA o)).val := by
    rw [CompactTree.retime_labels]
    exact hNames
  have hLabelsV : (R.tree.retimeClocks v').labels = (active (O := JointName o.h) (marksA o)).val := by
    rw [CompactTree.retime_labels]
    exact hNames
  have hMomentEq : E = truncatedProductMoment r.D r.ht.1 o.b (d.G z)
      (marksA o) (R.tree.retimeClocks u) := by
    dsimp [E]
    rw [endpointProductMoment_ordered _ _ _ _ _ _ hRouteU.2]
    rfl
  have hMomentBound : |E| ≤ amount o * total o R σ := by
    have h := hSquares (R.tree.retimeClocks u) hRouteU.2 hLabelsU (d.G z) hG
    rw [← hMomentEq, hsum] at h
    exact h
  have hMomentEqV : F = truncatedProductMoment r.D r.ht.1 o.b (d.G z)
      (marksA o) (R.tree.retimeClocks v') := by
    dsimp [F]
    rw [endpointProductMoment_ordered _ _ _ _ _ _ hRouteV.2]
    rfl
  have hPhysical : T.physical d R (z,σ) = F - E := by
    calc
      T.physical d R (z,σ) =
          truncatedProductMoment r.D r.ht.1 o.b (d.G z) (marksA o)
            (R.tree.retimeClocks v') -
          truncatedProductMoment r.D r.ht.1 o.b (d.G z) (marksA o)
            (R.tree.retimeClocks u) := by
        change clippedShiftPanel r.D r.ht.1 o.b d.G (marksA o) 0 T.pivotStamp
          T.tree R (T.lift ∘ d.x) d.t d.lo d.hi (z,σ) = _
        exact clippedShiftPanel_apply r.D r.ht.1 o.b d.G (marksA o) 0 T.pivotStamp
          T.tree R (T.lift ∘ d.x) d.t d.lo d.hi (z,σ) hAway
      _ = F - E := by rw [← hMomentEqV, ← hMomentEq]
  have hreadU : T.read R (d.x z) (d.G z) σ = weight o R u * E := by
    change R.panel r.w
      (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) (d.G z)
        (feature o) (marksA o)) u = _
    have hPanelU' : StrictAt (u 0) (T.tree.retimeClocks u) := by
      rw [hu0]
      exact hPanelU
    rw [panel_eq r.w _ hRc u hPanelU']
    rw [ite_eq_left hRouteU]
    dsimp [SKSharp.Primitive.weight, endpointCubicTest, E]
    ring
  have hreadV : T.read R (d.other z) (d.G z) σ = weight o R v * F := by
    change R.panel r.w
      (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) (d.G z)
        (feature o) (marksA o)) v = _
    rw [hTime]
    have hPanelV' : StrictAt (v' 0) (T.tree.retimeClocks v') := by
      rw [hv'0]
      exact hPanelV
    rw [panel_eq r.w _ hRc v' hPanelV']
    rw [ite_eq_left hRouteV]
    dsimp [SKSharp.Primitive.weight, endpointCubicTest, F]
    ring
  have hMove : T.moved d R z σ = weight o R v * F - weight o R u * E := by
    change T.read R (d.other z) (d.G z) σ - T.read R (d.x z) (d.G z) σ = _
    rw [hreadV, hreadU]
  have hRouteVForCoef : StrictAt 0 (R.tree.retimeClocks v) := by
    rw [hTime]
    exact hRouteV0
  have hcoeff := hCoefZ σ hRouteU0 hRouteVForCoef
  have hcoeffNonneg : 0 ≤ price o k * rise d z := (abs_nonneg _).trans hcoeff
  have hAmt : 0 ≤ amount o := mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
  have hTot : 0 ≤ total o R σ := frozenReplicaTotal_nonneg r.D R.tree (marksA o) σ 1
  have hAmtTot : 0 ≤ amount o * total o R σ := mul_nonneg hAmt hTot
  have hPrice : 0 ≤ price o k := by unfold price; positivity
  have hMultBound : 0 ≤ multBound T := by unfold multBound sizeBound; positivity
  have hCumulantBound : 0 ≤ cumulantBound (marksA o) := by unfold cumulantBound; positivity
  have hScaleCoef : multBound T * cumulantBound (marksA o) ≤ price o k := hScale.1
  have hFreeBound := free_mass_bound r
  have : IsFiniteMeasure (freeMeasure r.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite r.D.profile.val r.D.s
  have hRouteBase := route_coeff_bound
    (CompactWeights.ofFree_bounded r.D.s (freeMeasure r.D)) hRc v
  have hRouteMono :
      (1 + (1 + ((T.tree.size + 2 * T.L.length : ℕ) : ℝ)) *
        (‖r.D.s‖ + (freeMeasure r.D).real univ)) ^ T.L.length ≤ multBound T := by
    unfold multBound sizeBound
    apply pow_le_pow_left₀ (by positivity)
    have hK : (0 : ℝ) ≤ ((T.tree.size + 2 * T.L.length : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hFreeBound (show (0 : ℝ) ≤ 1 +
      ((T.tree.size + 2 * T.L.length : ℕ) : ℝ) by positivity)
    nlinarith
  have hRoute : |R.multiplier r.w v| ≤ multBound T := by
    rw [← Real.norm_eq_abs]
    exact hRouteBase.trans hRouteMono
  have hScalar : |scalarFactor r.Q r.D.profile.val (feature o) (marksA o)
      (R.tree.retimeClocks v)| ≤ cumulantBound (marksA o) :=
    abs_scalarFactor r.Q r.D.profile.val (feature o)
      (fun x => (pair_abs _ _ x).le) (marksA o) _
  have hWeight : |weight o R v| ≤ multBound T * cumulantBound (marksA o) := by
    rw [SKSharp.Primitive.weight, abs_mul]
    exact mul_le_mul hRoute hScalar (abs_nonneg _) hMultBound
  have hWeightPrice : |weight o R v| ≤ price o k := hWeight.trans hScaleCoef
  have hPhysAbs : |F - E| = |T.physical d R (z,σ)| := by rw [← hPhysical]
  calc
    |T.moved d R z σ| = |(weight o R v - weight o R u) * E +
        weight o R v * (F - E)| := by rw [hMove]; congr 1; ring
    _ ≤ |(weight o R v - weight o R u) * E| +
        |weight o R v * (F - E)| := abs_add_le _ _
    _ = |weight o R v - weight o R u| * |E| +
        |weight o R v| * |F - E| := by rw [abs_mul, abs_mul]
    _ ≤ (price o k * rise d z) * (amount o * total o R σ) +
        price o k * |T.physical d R (z,σ)| := by
      have h₁ := mul_le_mul hcoeff hMomentBound (abs_nonneg E) hcoeffNonneg
      have h₂ := mul_le_mul hWeightPrice (le_of_eq hPhysAbs) (abs_nonneg (F - E)) hPrice
      exact add_le_add h₁ h₂
    _ = price o k * (rise d z * amount o * total o R σ +
        |T.physical d R (z,σ)|) := by ring

private theorem primitive_far_point {β : ℝ} {r : Row β} {o : Order r}
    {Z : Type} [MeasurableSpace Z] (T : Template o) (d : Family o Z) (R : RouteOn o)
    (hMotion : T.motion d) (hR : R ∈ T.activeRoutes) (hNames : namesOK o R)
    (hSquares : TwoSquares o) (k : ℕ) (hScale : Scale T R k)
    (z : Z) (hG : bounded o (d.G z))
    (hValid : ShiftAt 0 T.pivotStamp T.tree (T.lift (d.x z)) (d.t z) (d.lo z) (d.hi z))
    (hCoefZ : ∀ σ,
      StrictAt 0 (R.tree.retimeClocks (T.atTime (d.x z) σ)) →
      StrictAt 0 (R.tree.retimeClocks (T.atTime (d.other z) σ)) →
      |weight o R (T.atTime (d.other z) σ) - weight o R (T.atTime (d.x z) σ)| ≤
        price o k * rise d z)
    (σ : Times) (hNear : ¬shiftNear R.freeSlots σ (d.lo z) (d.hi z)) :
    |T.moved d R z σ| ≤ price o k *
      (rise d z * amount o * total o R σ + |T.physical d R (z,σ)|) := by
  let u := T.atTime (d.x z) σ
  let v' := Function.update u T.pivotStamp (d.t z)
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hMotion
  have hRc : R ∈ T.choices := (List.mem_filter.mp hR).1
  have hTop : (1 : ClockLevel) ∉ R.freeSlots := by
    intro h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp ((freeSlots_sub hRc).subset h)
    exact T.top q hq he
  have hu0 : u 0 = 0 := hm.rootPanelAt_root z σ
  have hpne0 : T.pivotStamp ≠ 0 := hm.pivot_ne_root
  have hv'0 : v' 0 = 0 := by
    dsimp [v']
    rw [Function.update_of_ne (Ne.symm hpne0)]
    exact hu0
  have hMask := hm.orderMask z hValid σ T.unused hRc hTop hNear
  change StrictAt (u 0) (R.tree.retimeClocks u) ↔
    StrictAt (v' 0) (R.tree.retimeClocks v') at hMask
  by_cases hRouteU0 : StrictAt 0 (R.tree.retimeClocks u)
  · exact primitive_far_ordered_point T d R hMotion hR hNames hSquares k hScale z hG
      hValid hCoefZ σ hRouteU0 hNear
  · have hRouteUNot : ¬StrictAt (u 0) (R.tree.retimeClocks u) := by
      simpa only [hu0] using hRouteU0
    have hRouteVNot : ¬StrictAt (v' 0) (R.tree.retimeClocks v') :=
      fun hv => hRouteUNot (hMask.mpr hv)
    have hOrders := hm.orders z hValid σ
    change StrictAt (u 0) (T.tree.retimeClocks u) ∧
      StrictAt (v' 0) (T.tree.retimeClocks v') ∧
      SameOrder u v' (insert 0 T.tree.forkNodes) at hOrders
    have hPanelU : StrictAt 0 (T.tree.retimeClocks u) := by
      simpa only [hu0] using hOrders.1
    have hPanelV : StrictAt 0 (T.tree.retimeClocks v') := by
      simpa only [hv'0] using hOrders.2.1
    have hztime : (d.x z).2 ≤ d.t z := by
      have h := hValid.forward
      rw [T.pivot] at h
      exact h
    obtain ⟨-, -, -, -, hφ, -⟩ := r.hc
    have hvmono : ∀ a b : Level, a ≤ b →
        ((varianceMap r.D a : Level) : ℝ) ≤ ((varianceMap r.D b : Level) : ℝ) :=
      fun a b h => Subtype.coe_le_coe.mpr (hφ.monotone h)
    have hcm : ∀ a b : Level, a ≤ b → cdf r.D a ≤ cdf r.D b :=
      fun a b h => Paper.parisiCDF_monotone r.D.profile.val (Subtype.coe_le_coe.mpr h)
    have hRiseCDF : 0 ≤ cdf r.D (d.t z) - cdf r.D (d.x z).2 :=
      sub_nonneg.mpr (hcm _ _ hztime)
    have hRiseVar : 0 ≤ (varianceMap r.D (d.t z) : ℝ) -
        (varianceMap r.D (d.x z).2 : ℝ) :=
      sub_nonneg.mpr (hvmono _ _ hztime)
    have hRise : 0 ≤ rise d z := add_nonneg hRiseCDF hRiseVar
    have hreadU : T.read R (d.x z) (d.G z) σ = 0 := by
      change R.panel r.w
        (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) (d.G z)
          (feature o) (marksA o)) u = 0
      have hPanelU' : StrictAt (u 0) (T.tree.retimeClocks u) := by
        rw [hu0]
        exact hPanelU
      rw [panel_eq r.w _ hRc u hPanelU']
      rw [ite_eq_right hRouteUNot]
    have htime : T.atTime (d.other z) σ = v' := by
      change rootPanelAt 0 T.tree (T.lift ((d.x z).1, d.t z)) σ =
        Function.update (rootPanelAt 0 T.tree (T.lift (d.x z)) σ) T.pivotStamp (d.t z)
      rw [T.update]
      exact rootPanelAt_update_pivot T.tree _ _ _ _ hm.pivot
    have hreadV : T.read R (d.other z) (d.G z) σ = 0 := by
      change R.panel r.w
        (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) (d.G z)
          (feature o) (marksA o)) (T.atTime (d.other z) σ) = 0
      rw [htime]
      have hPanelV' : StrictAt (v' 0) (T.tree.retimeClocks v') := by
        rw [hv'0]
        exact hPanelV
      rw [panel_eq r.w _ hRc v' hPanelV']
      rw [ite_eq_right hRouteVNot]
    have hMove : T.moved d R z σ = 0 := by
      change T.read R (d.other z) (d.G z) σ - T.read R (d.x z) (d.G z) σ = 0
      rw [hreadV, hreadU]
      ring
    have hAmt : 0 ≤ amount o := mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
    have hTot : 0 ≤ total o R σ := frozenReplicaTotal_nonneg r.D R.tree (marksA o) σ 1
    have hPrice : 0 ≤ price o k := by unfold price; positivity
    have hRHS : 0 ≤ price o k *
        (rise d z * amount o * total o R σ + |T.physical d R (z,σ)|) :=
      mul_nonneg hPrice (add_nonneg (mul_nonneg (mul_nonneg hRise hAmt) hTot) (abs_nonneg _))
    simpa [hMove] using hRHS

public theorem PrimitiveFar : SKSharp.Primitive.FarStatement := by
  intro β r o Z _ T d R hF hSquares k hScale hCoef
  obtain ⟨hStrict, hMotion, hR, hNames⟩ := hF
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hMotion
  unfold Far
  filter_upwards [hStrict.1, hm.valid, hCoef] with z hzStrict hzValid hzCoef
  intro σ hNear
  exact primitive_far_point T d R hMotion hR hNames hSquares k hScale z ((hStrict.2 z).2) hzValid
    (fun σ hu hv => hzCoef σ hu hv) σ hNear

end SKSharp.Short.Proofs
