module
public import SX.Long.Statements.ExteriorMotion
public import HeatTwoZeroPrice
public import HeatCubicPanelClock
public import PlacementFlatten
public import PlacementProduct
public import PlacementRoutes

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter
open SKSharp.Long.Exterior
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig

private theorem slotsZero (ν : Measure SKSharp.Heat.ClockLevel)
    (F : SKSharp.Heat.Placement.Times → ℝ) (L : List SKSharp.Heat.ClockLevel) :
    ∀ σ : SKSharp.Heat.Placement.Times, (∀ u ∈ L, u ≠ 0) → σ 0 = 0 →
      (∀ τ : SKSharp.Heat.Placement.Times, τ 0 = 0 → F τ = 0) →
      SKSharp.Heat.Placement.integrateSlots ν F L σ = 0 := by
  induction L with
  | nil =>
    intro σ _ hσ hF
    exact hF σ hσ
  | cons u us ih =>
    intro σ hL hσ hF
    have hu : u ≠ 0 := hL u (List.mem_cons.mpr (Or.inl rfl))
    have key : ∀ r : SKSharp.Heat.ClockLevel,
        SKSharp.Heat.Placement.integrateSlots ν F us (Function.update σ u r) = 0 := by
      intro r
      refine ih _ (fun v hv => hL v (List.mem_cons_of_mem _ hv)) ?_ hF
      rw [Function.update_of_ne (Ne.symm hu)]
      exact hσ
    simp only [SKSharp.Heat.Placement.integrateSlots, key, integral_zero]

public theorem ExteriorIdle : SKSharp.Long.Exterior.IdleStatement := by
  unfold SKSharp.Long.Exterior.IdleStatement SKSharp.Long.Exterior.ClassPrice
  intro d t hd hP w hI hint
  have hcost : 0 ≤ cost d := hd.scale.rate.1
  have ht4 : 0 ≤ t ^ 4 * cost d := mul_nonneg (by positivity) hcost
  unfold Charge Paid
  refine ⟨hint, ?_⟩
  unfold Idle at hI
  rcases hI with h1 | ⟨S, k, T, hfr, hno⟩
  ·
    have hfree : ∀ u ∈ w.r.freeSlots, u ≠ 0 := by
      intro u hu
      have hr : w.r ∈ SKSharp.Heat.Placement.routes 0 w.f.slots w.f.base :=
        (List.mem_filter.mp w.mem).1
      obtain ⟨z, hz, hzu⟩ := List.mem_map.mp ((SKSharp.Heat.Placement.freeSlots_sub hr).subset hu)
      intro h0
      exact (w.f.comb.fresh.2 z hz).1 (hzu.trans h0)
    have hbase : ∀ z', w.f.atPair z' 0 = 0 := by
      intro z'
      unfold Panel.atPair SKSharp.Heat.Placement.rootPanelAt
      rw [SKSharp.Heat.Placement.panelAt_at_free w.f.base _ _ (q := 0)
        w.f.comb.root w.f.comb.root_top, Function.update_self]
    have hzero : ∀ z, w.shift d z = 0 := by
      intro z
      unfold Job.shift movement
      refine slotsZero _ _ _ _ hfree (hbase _) ?_
      intro τ hτ
      have hnot : ¬ SKSharp.Heat.Placement.StrictAt 0 (w.r.tree.retimeClocks τ) := by
        intro hg
        apply h1
        exact ⟨τ, by rw [hτ]; exact hg⟩
      simp [SKSharp.Heat.Sites.pairMovement, hnot]
    simp only [hzero, abs_zero, integral_zero]
    exact ht4
  ·
    have := hd.support.finite
    have hoff : w.f.off w.r := by
      have h := (List.mem_filter.mp w.mem).2
      simp only [decide_eq_true_eq] at h
      exact h.1
    have hmain : ∫ z, |w.shift d z| ∂d.π ≤ 0 := by
      refine SKSharp.Heat.Sites.pairMovement_zero_price (χ := d.π) (g := oldClip d)
        (t := fun z => z.1) (Ξ := fun z => w.f.clocks (bottom w.l z)) (C := 2 * d.H)
        (U := {side false, side true})
        d.D d.ht.1 d.Q w.f.comb (List.mem_filter.mp w.mem).1 hfr hoff hno ?_ ?_ ?_ ?_ ?_ ?_ id
      · filter_upwards [hd.support.good] with z hz
        refine ⟨?_, (hP z).1⟩
        show Function.update (Function.update id w.f.old z.2) w.f.pivot (w.l z) w.f.pivot ≤ z.1
        rw [Function.update_self]
        exact (w.lower.2 z hz.1).2
      · have := hd.scale.pos.2.2.1
        positivity
      · intro x y
        exact (hP x).2.1 y
      · intro y
        exact (hP 0).2.2 y
      · exact measurable_fst
      · have hX : Measurable (fun z : LongList => Function.update (id : SKSharp.Heat.Placement.Times)
            w.f.old z.2) :=
          (measurable_update' (a := w.f.old)).comp (measurable_const.prodMk measurable_snd)
        exact (measurable_update' (a := w.f.pivot)).comp (hX.prodMk w.lower.1)
    exact le_trans hmain ht4
