module
public import SX.EarlyLong.Statements.Variation

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set
open SKSharp.EL
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Cavity

noncomputable section

private theorem oldTime_lt_one (D : SKUpper.Trial) (hρ : 0 < D.ρ) : SKUpper.oldTime D < 1 := by
  unfold SKUpper.oldTime
  linarith

private theorem singleFork_meas (D : SKUpper.Trial) (hρ : 0 < D.ρ) :
    Measurable (SKUpper.singleForkReplicaDefectV4 D) :=
  QuantitativePaper.measurable_vectorConditionalReplicaDefect D.positiveSize D.profile.val D.β
    (SKUpper.oldTime D) D.s D.positiveBeta.ne' (oldTime_lt_one D hρ)

private theorem singleFork_bounds (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.singleForkReplicaDefectV4 D q ∧ SKUpper.singleForkReplicaDefectV4 D q ≤ 4 :=
  QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize D.profile.val D.β
    (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D) q

private theorem singleFork_integrable (D : SKUpper.Trial) (hρ : 0 < D.ρ) :
    Integrable (SKUpper.singleForkReplicaDefectV4 D) (SKUpper.freeMeasure D) :=
  QuantitativePaper.integrable_vectorInterpolationDefect D.positiveSize D.profile.val D.s D.β
    (SKUpper.oldTime D) D.positiveBeta.ne' (oldTime_lt_one D hρ)

private theorem slot_regular (D : SKUpper.Trial) (hρ : 0 < D.ρ) (x : ClockLevel) :
    Regular (fun σ : Times => SKUpper.singleForkReplicaDefectV4 D (σ x)) :=
  ⟨(singleFork_meas D hρ).comp (measurable_pi_apply x), 4, by norm_num, fun σ => by
    rw [Real.norm_of_nonneg (singleFork_bounds D _).1]
    exact (singleFork_bounds D _).2⟩

private theorem half_sum_regular {F G : Times → ℝ} (hF : Regular F) (hG : Regular G) :
    Regular (fun σ => (F σ + G σ) / 2) := by
  obtain ⟨C, hC, hCb⟩ := hF.bound
  obtain ⟨E, hE, hEb⟩ := hG.bound
  refine ⟨(hF.meas.add hG.meas).div_const 2, (C + E) / 2, div_nonneg (add_nonneg hC hE) (by norm_num),
    fun σ => ?_⟩
  have h2 : ‖(2:ℝ)‖ = 2 := by norm_num
  have h1 := norm_add_le (F σ) (G σ)
  rw [norm_div, h2]
  linarith [hCb σ, hEb σ]

private theorem regular_comp {F : Times → ℝ} {g : Times → Times} (hF : Regular F)
    (hg : Measurable g) : Regular (fun σ => F (g σ)) := by
  obtain ⟨C, hC, hb⟩ := hF.bound
  exact ⟨hF.meas.comp hg, C, hC, fun σ => hb (g σ)⟩

private theorem integrateSlots_const_mul' (ν : Measure ClockLevel) (c : ℝ) (F : Times → ℝ)
    (L : List ClockLevel) (σ : Times) :
    integrateSlots ν (fun τ => c * F τ) L σ = c * integrateSlots ν F L σ := by
  induction L generalizing σ with
  | nil => rfl
  | cons u L ih => simp only [integrateSlots, ih, integral_const_mul]

private theorem integrateSlots_half (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (L : List ClockLevel) {F G : Times → ℝ} (hF : Regular F) (hG : Regular G) (σ : Times) :
    integrateSlots ν (fun τ => (F τ + G τ) / 2) L σ =
      (integrateSlots ν F L σ + integrateSlots ν G L σ) / 2 := by
  have e : (fun τ => (F τ + G τ) / 2) = fun τ => (1 / 2 : ℝ) * (F τ + G τ) := by
    funext τ
    ring
  rw [e, integrateSlots_const_mul', integrateSlots_add ν L F G hF hG σ]
  ring

private theorem freeSlots_nodup' (r : VRoute) : r.path.freeSlots.Nodup :=
  freeSlots_unique r.template.fresh r.valid

private theorem pivot_mem (r : VRoute) :
    r.pivot ∈ (historyTree vLeft vRight r.pivot []).forkNodes :=
  (comb_forks _).mpr (Or.inr rfl)

private theorem pivot_ne_zero (r : VRoute) : r.pivot ≠ 0 := by
  intro h
  apply r.template.root
  rw [← h]
  exact pivot_mem r

private theorem assign_zero (r : VRoute) (σ : Times) (q : ClockLevel) :
    r.assignment σ q 0 = 0 := by
  have h0I : (0 : ClockLevel) ∈ ({0, r.pivot, 1} : Finset ClockLevel) := by simp
  have hne : (0 : ClockLevel) ≠ r.pivot := (pivot_ne_zero r).symm
  unfold VRoute.assignment
  rw [patchTimes_of_mem _ _ _ h0I]
  exact (Function.update_of_ne hne q id).trans rfl

private theorem assign_pivot (r : VRoute) (σ : Times) (q : ClockLevel) :
    r.assignment σ q r.pivot = q := by
  have hI : r.pivot ∈ ({0, r.pivot, 1} : Finset ClockLevel) := by simp
  unfold VRoute.assignment
  rw [patchTimes_of_mem _ _ _ hI]
  exact Function.update_self r.pivot q id

private theorem interior_pos (q : ClockLevel) (hq : q ∈ SKUpper.physicalInterior) :
    (0 : ClockLevel) < q :=
  hq.1

private theorem base_strict {X : Type} (x y : X) (p a : ClockLevel) (σ : Times)
    (h : a < σ p) : StrictAt a ((combTree x y p []).retimeClocks σ) := by
  rw [comb_empty]
  simp [SKSharp.Scalar.scalarPairTree, strict_fork, CompactTree.orderedForest,
    CompactTree.orderedForks, CompactTree.twig, CompactTree.retimeClocks,
    CompactForest.retimeClocks, h]

private noncomputable def sliceTest (s : SKSharp.EL.Site) (A : Labels) : CompactTree VName → ℝ :=
  fun V => endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1) (pair vLeft vRight) A V

private theorem panel_interior (s : SKSharp.EL.Site) (r : VRoute) (q : ClockLevel)
    (hq : q ∈ SKUpper.physicalInterior) (σ : Times) :
    r.panel s σ q = Route.panel (CompactWeights.ofFree s.D.s (SKUpper.freeMeasure s.D))
      (sliceTest s {r.i, r.j}) r.path (r.assignment σ q) := by
  have : IsFiniteMeasure (SKUpper.freeMeasure s.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have : IsFiniteMeasure (CompactWeights.ofFree s.D.s (SKUpper.freeMeasure s.D)).free :=
    inferInstanceAs (IsFiniteMeasure (SKUpper.freeMeasure s.D))
  have hz := assign_zero r σ q
  have hs : StrictAt 0 ((historyTree vLeft vRight r.pivot []).retimeClocks (r.assignment σ q)) := by
    apply base_strict
    rw [assign_pivot r σ q]
    exact interior_pos q hq
  have hpe := panel_eq (CompactWeights.ofFree s.D.s (SKUpper.freeMeasure s.D))
    (sliceTest s {r.i, r.j}) r.valid (r.assignment σ q) (by rw [hz]; exact hs)
  rw [hz] at hpe
  unfold VRoute.panel
  rw [hpe]
  by_cases hS : StrictAt 0 (r.path.tree.retimeClocks (r.assignment σ q))
  · have hmem : q ∈ r.cell σ := ⟨hq, hS⟩
    rw [ite_eq_left hS]
    exact Set.indicator_of_mem hmem _
  · have hmem : q ∉ r.cell σ := fun h => hS h.2
    rw [ite_eq_right hS]
    exact Set.indicator_of_notMem hmem _

private theorem panel_regular (s : SKSharp.EL.Site) (r : VRoute) (q : ClockLevel) :
    Regular (fun σ => r.panel s σ q) := by
  by_cases hq : q ∈ SKUpper.physicalInterior
  · have : IsFiniteMeasure (SKUpper.freeMeasure s.D) := by
      unfold SKUpper.freeMeasure
      infer_instance
    have hf : TreeTestMeasurable (fun _ : Unit => sliceTest s {r.i, r.j}) :=
      endpointCubicTest_measurable s.D s.time.1 s.Q id measurable_id (fun _ _ => (1:ℝ))
        (fun _ => measurable_const) (SKSharp.Heat.Sites.pair vLeft vRight)
        (fun z => (SKSharp.Heat.Sites.pair_abs _ _ z).le) {r.i, r.j}
    have hC0 : (0:ℝ) ≤ SKSharp.Heat.Sites.cumulantBound {r.i, r.j} *
        (1 * 2 ^ ({r.i, r.j} : Labels).card) := by
      unfold SKSharp.Heat.Sites.cumulantBound
      positivity
    have hb : ∀ V : CompactTree VName, ‖sliceTest s {r.i, r.j} V‖ ≤
        SKSharp.Heat.Sites.cumulantBound {r.i, r.j} * (1 * 2 ^ ({r.i, r.j} : Labels).card) :=
      fun V => endpointCubicTest_bound s.D s.time.1 s.Q id (B := 2) (C := 1) (by norm_num)
        zero_le_one (fun x hx => by simpa using hx) (fun _ => (1:ℝ)) (fun _ => by norm_num)
        (SKSharp.Heat.Sites.pair vLeft vRight)
        (fun z => (SKSharp.Heat.Sites.pair_abs _ _ z).le) {r.i, r.j} V
    have hw := CompactWeights.ofFree_bounded s.D.s (SKUpper.freeMeasure s.D)
    have hL := CompactWeights.ofFree_left_measurable s.D.s (SKUpper.freeMeasure s.D)
    have hR := CompactWeights.ofFree_right_measurable s.D.s (SKUpper.freeMeasure s.D)
    have hreg : Regular (Route.panel (CompactWeights.ofFree s.D.s (SKUpper.freeMeasure s.D))
        (sliceTest s {r.i, r.j}) r.path) :=
      Route.regular_panel hw hL hR hf hC0 hb r.valid
    have hg : Measurable (fun σ : Times => r.assignment σ q) := by
      unfold VRoute.assignment
      exact (measurable_patchTimes _).comp (measurable_id.prodMk measurable_const)
    have e : (fun σ => r.panel s σ q) = fun σ =>
        Route.panel (CompactWeights.ofFree s.D.s (SKUpper.freeMeasure s.D))
          (sliceTest s {r.i, r.j}) r.path (r.assignment σ q) :=
      funext fun σ => panel_interior s r q hq σ
    rw [e]
    exact regular_comp hreg hg
  · have e : (fun σ => r.panel s σ q) = fun _ => (0:ℝ) := by
      funext σ
      have hmem : q ∉ r.cell σ := fun h => hq h.1
      unfold VRoute.panel
      exact Set.indicator_of_notMem hmem _
    rw [e]
    exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩

private theorem charge_regular (s : SKSharp.EL.Site) (r : VRoute) : Regular (r.charge s) :=
  half_sum_regular (slot_regular s.D s.time.1 (r.slot r.i))
    (slot_regular s.D s.time.1 (r.slot r.j))

private theorem charge_nonneg (s : SKSharp.EL.Site) (r : VRoute) (σ : Times) :
    0 ≤ r.charge s σ := by
  have h1 := singleFork_bounds s.D (σ (r.slot r.i))
  have h2 := singleFork_bounds s.D (σ (r.slot r.j))
  unfold VRoute.charge
  linarith [h1.1, h2.1]

private theorem charge_bound (s : SKSharp.EL.Site) (r : VRoute) (hr : r.Ready) :
    integrateSlots (SKUpper.freeMeasure s.D) (r.charge s) r.path.freeSlots id ≤
      SKUpper.defect s.D := by
  have hρ : 0 < s.D.ρ := s.time.1
  have : IsFiniteMeasure (SKUpper.freeMeasure s.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have hm : (SKUpper.freeMeasure s.D).real univ ≤ 1 := by
    rw [SKUpper.freeMeasure_real_univ_reserve]
    linarith [s.D.floorRange.1]
  have hnd := freeSlots_nodup' r
  have hI : ∀ x : ℕ, x ∈ ({r.i, r.j} : Labels) →
      integrateSlots (SKUpper.freeMeasure s.D)
        (fun τ => SKUpper.singleForkReplicaDefectV4 s.D (τ (r.slot x))) r.path.freeSlots id
        ≤ SKUpper.defect s.D := fun x hx =>
    integrateSlots_pay_slot (SKUpper.freeMeasure s.D) hm r.path.freeSlots hnd (r.slot x)
      (hr.free x hx) (SKUpper.singleForkReplicaDefectV4 s.D)
      (fun u => (singleFork_bounds s.D u).1) (singleFork_integrable s.D hρ) id
  have e : integrateSlots (SKUpper.freeMeasure s.D) (r.charge s) r.path.freeSlots id =
      (integrateSlots (SKUpper.freeMeasure s.D)
          (fun τ => SKUpper.singleForkReplicaDefectV4 s.D (τ (r.slot r.i))) r.path.freeSlots id +
        integrateSlots (SKUpper.freeMeasure s.D)
          (fun τ => SKUpper.singleForkReplicaDefectV4 s.D (τ (r.slot r.j))) r.path.freeSlots id) / 2 :=
    integrateSlots_half _ _ (slot_regular s.D hρ (r.slot r.i))
      (slot_regular s.D hρ (r.slot r.j)) id
  rw [e]
  have hi := hI r.i (by simp)
  have hj := hI r.j (by simp)
  linarith

public theorem VariationSlots : SKSharp.EL.VariationSlotsStatement := by
  unfold SKSharp.EL.VariationSlotsStatement
  intro s r hr
  exact ⟨fun q => panel_regular s r q, charge_regular s r, charge_nonneg s r,
    charge_bound s r hr⟩

end

end SKSharp.EarlyLong.Proofs
