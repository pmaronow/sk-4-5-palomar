module
public import ShortMixedSlotStamp
public import ShortMixedAnchorRetime

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape
variable {X : Type}

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

theorem SlotsAE.integrateSlots_congr {ν : Measure ClockLevel}
    (s : List ClockLevel) (σ : Times) {F G : Times → ℝ}
    (h : SlotsAE ν (fun τ => F τ=G τ) s σ) : integrateSlots ν F s σ=integrateSlots ν G s σ := by
  induction s generalizing σ with
  | nil => exact h
  | cons u s ih =>
    rw [integrateSlots,integrateSlots]
    apply integral_congr_ae
    change ∀ᵐ r ∂ν, SlotsAE ν _ s (Function.update σ u r) at h
    exact h.mono (fun r hr => ih (Function.update σ u r) hr)

def stampedRun (w : CompactWeights) (a : ClockLevel) (xs : List (X × ClockLevel)) (T : CompactTree X)
    (σ : Times) (u : ClockLevel) (gs : List (ClockGate X)) (F : CompactTree X → ℝ) : ℝ :=
  ((routes a xs T).map fun R =>
    clockGateProduct (hardClockGate u) gs R.tree*
      integrateSlots w.free (R.panel w F) R.freeSlots σ).sum

theorem run_eq_stamped (w : CompactWeights) [IsFiniteMeasure w.free]
    (hν : ∀ p,w.free {p}=0) {b m : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (a : ClockLevel) (xs : List (X × ClockLevel)) (T : CompactTree X) (hu : Unused a T xs)
    (σ : Times) (hTop : σ 1=1) (u : ClockLevel) (huT : u∈T.forkNodes) (ht : 1∉xs.map Prod.snd)
    (hUnique : ∀ q∈insert 1 T.forkNodes, q≠u → σ q≠σ u) (gs : List (ClockGate X))
    (F : CompactTree X → ℝ) (hF : TreeTestMeasurable (fun _ : Unit => F)) (C : ℝ) (hC : 0≤C)
    (hB : ∀ V,‖F V‖≤C) :
    (T.retimeClocks σ).run w (σ a) (xs.map Prod.fst)
      (fun U => clockGateProduct (hardClockGate (σ u)) gs U*F U) =
    stampedRun w a xs T σ u gs F := by
  let G (U : CompactTree X) := clockGateProduct (hardClockGate (σ u)) gs U*F U
  have hG : TreeTestMeasurable (fun _ : Unit => G) := fun P =>
    ((measurable_clockGateProduct (measurable_hardClockGate (σ u)) gs P).comp measurable_snd).mul (hF P)
  have hGB (U : CompactTree X) : ‖G U‖≤C := by
    rw [show G U=clockGateProduct (hardClockGate (σ u)) gs U*F U from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one (hardClockGate_range (σ u)) gs U)).trans (hB U)
  change (T.retimeClocks σ).run w (σ a) (xs.map Prod.fst) G=_
  rw [run_panels hw hL hR hG hC hGB hu σ]
  unfold stampedRun
  congr 1
  apply List.map_congr_left
  intro R hRt
  have he := R.slotGate_agrees_ae hν hRt σ hTop u hu huT ht hUnique gs
  have hI : integrateSlots w.free (R.panel w G) R.freeSlots σ =
      integrateSlots w.free (fun τ => clockGateProduct (hardClockGate u) gs R.tree*R.panel w F τ) R.freeSlots σ := by
    apply SlotsAE.integrateSlots_congr
    apply SlotsAE.mono _ _ he
    intro τ H
    simp only [Route.panel,G,H]
    ring
  rw [hI,integrateSlots_factor _ _ _ _ (fun _ _ _ _ => rfl)]

theorem continuous_stampedRun_update (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ∀ p,ν {p}=0) (a : ClockLevel) (xs : List (X×ClockLevel)) (T : CompactTree X)
    (hu : Unused a T xs) (σ : Times) (u : ClockLevel) (huT : u∈T.forkNodes) (gs : List (ClockGate X))
    (F : CompactTree X → ℝ) (hF : ∀ P : CompactShape X, Continuous (fun p : clocks P => F (CompactShape.realize P p)))
    (C : ℝ) (hC : 0≤C) (hB : ∀ V,‖F V‖≤C) :
    Continuous (fun q : ClockLevel => stampedRun (.ofFree s ν) a xs T (Function.update σ u q) u gs F) := by
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hMw := ofFree_continuous s hν
  have hmL : Continuous w.left := hMw.1
  have hmR : Continuous w.right := hMw.2
  have hW := CompactWeights.ofFree_bounded s ν
  have hMeas : TreeTestMeasurable (fun _ : Unit => F) := fun P => by
    let _ := clockBorel P
    exact (hF P).measurable.comp measurable_snd
  have hTerm (R : Route X) (hRt : R∈routes a xs T) :
      Continuous (fun q : ClockLevel =>
        clockGateProduct (hardClockGate u) gs R.tree*
          integrateSlots w.free (R.panel w F) R.freeSlots (Function.update σ u q)) := by
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro q
    have hNo : u∉R.freeSlots := by
      intro he
      obtain ⟨z,hz,hEq⟩ := List.mem_map.mp ((freeSlots_sub hRt).subset he)
      exact (hu.2 z hz).2 (hEq.symm ▸ huT)
    let S := (shapeOf R.tree).1
    let p := (shapeOf R.tree).2
    let G (τ : Times) := F (R.tree.retimeClocks τ)
    have hG (τ : Times) : Tendsto (fun r : ClockLevel => G (Function.update τ u r)) (𝓝 q)
        (𝓝 (G (Function.update τ u q))) := by
      have hMap (r : ClockLevel) : G (Function.update τ u r)=
          F (CompactShape.realize S (mapClocks (Function.update τ u r) S p)) := by
        rw [realize_mapClocks_retime,show CompactShape.realize S p=R.tree from realize_shapeOf R.tree]
      simp_rw [hMap]
      apply (hF S).continuousAt.tendsto.comp
      have hu' (v : ClockLevel) : Tendsto (fun r : ClockLevel => Function.update τ u r v) (𝓝 q)
          (𝓝 (Function.update τ u q v)) := by
        by_cases hv : v=u
        · rw [hv]
          simp only [Function.update_self]
          exact (tendsto_id : Tendsto (id : ClockLevel → ClockLevel) (𝓝 q) (𝓝 q)).congr'
            (.of_forall fun _ => rfl)
        · simp only [Function.update_of_ne hv]
          exact tendsto_const_nhds
      exact (clockTendsto_iff S _ _).mp (treeClockTendsto_retime S p hu')
    obtain ⟨B,_,hR⟩ := (R.regular_panel hW hmL.measurable hmR.measurable hMeas hC hB hRt).bound
    exact R.integrateSlots_moving_tendsto hν (R.clean_draws hu hRt) u hNo id q tendsto_id hmL hmR σ G
      (times_eval F hMeas R.tree) B hR hG
  have hSum (rs : List (Route X)) (hs : ∀ R∈rs,R∈routes a xs T) :
      Continuous (fun q : ClockLevel => (rs.map fun R => clockGateProduct (hardClockGate u) gs R.tree*
        integrateSlots w.free (R.panel w F) R.freeSlots (Function.update σ u q)).sum) := by
    induction rs with
    | nil => exact continuous_const
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hTerm r (hs _ List.mem_cons_self)).add (ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)))
  exact hSum (routes a xs T) (fun _ => id)

end
end SKSharp.Heat.Placement
