module
public import SX.Short.Statements.PrimitiveArms

namespace SKSharp.Short.Proofs

open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Heat.Spine Cavity
open SKSharp.Primitive
open MeasureTheory Set Filter
open scoped Classical

private theorem away_split {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o)
    (hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e)
    (hR : R ∈ routes 0 T.L T.tree) (σ : Times) (z₀ : Z)
    (hz₀ : ShiftAt 0 T.pivotStamp T.tree (T.lift (d.x z₀)) (d.t z₀) (d.lo z₀) (d.hi z₀))
    (hS : z₀ ∈ away T d R σ) : Nonempty (Split T d R σ) := by
  obtain ⟨hh₀, ho₀, -⟩ :=
    show (z₀, σ) ∈ shiftAwaySet 0 T.pivotStamp T.tree R (T.lift ∘ d.x) d.t d.lo d.hi from hS
  obtain ⟨W, n, B, hF⟩ := comb_frame (σ := rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ)
    T.unused hR T.names T.clocks ho₀
  have hOld : ∀ s ∈ insert 0 T.tree.forkNodes,
      rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ s = T.lift (d.x z₀) s :=
    fun s hs => ShiftMotion.rootPanelAt_old hm z₀ σ hs hz₀
  have hrI : ∀ s ∈ T.tree.forkNodes,
      rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ s ∈ Icc (d.lo z₀) (d.hi z₀) := by
    intro s hs
    rw [hOld s (Finset.mem_insert_of_mem hs)]
    exact hz₀.old_pocket s hs
  have hpI : rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ T.pivotStamp ∈ Icc (d.lo z₀) (d.hi z₀) :=
    hrI _ hm.pivot
  have hgap : ∀ q ∈ R.freeSlots,
      rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ q < rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ T.pivotStamp →
      ∀ r ∈ T.tree.forkNodes,
        rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ q < rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ r := by
    intro q hq hqp r hr
    have hq1 : q ≠ 1 := by
      intro e
      have h1 : (1 : ClockLevel) ∈ R.freeSlots := e ▸ hq
      obtain ⟨z, hz, hzq⟩ := List.mem_map.mp ((freeSlots_sub hR).subset h1)
      exact T.top z hz hzq
    have hfree : rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ q = σ q :=
      rootPanelAt_free σ (freeSlots_disjoint T.unused hR hq) hq1
    have hSmall : rootPanelAt 0 T.tree (T.lift (d.x z₀)) σ q < d.lo z₀ := by
      by_contra e'
      exact hh₀ ⟨q, hq, by
        change σ q ∈ Icc (d.lo z₀) (d.hi z₀)
        rw [← hfree]
        exact ⟨le_of_not_gt e', hqp.le.trans hpI.2⟩⟩
    exact hSmall.trans_le (hrI r hr).1
  obtain ⟨U, V, rfl, hUav, hVt⟩ := Frame.split hF hR ho₀ hgap
  exact ⟨⟨z₀, hz₀, hS, U, V, n, B, hF, hUav, hVt⟩⟩

public theorem PrimitiveSplit : SKSharp.Primitive.SplitStatement := by
  unfold SKSharp.Primitive.SplitStatement SKSharp.Primitive.EmptyOrSplit
  intro β r o Z _ T d R hF σ
  obtain ⟨_, hMot, hAct, _⟩ := hF
  by_cases h0 : d.χ (away T d R σ) = 0
  · exact Or.inl h0
  right
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hMot
  have hR : R ∈ routes 0 T.L T.tree := (List.mem_filter.mp hAct).1
  have hS : MeasurableSet (away T d R σ) :=
    (shiftAwaySet_measurable 0 T.pivotStamp T.tree R (T.lift ∘ d.x) (T.mlift.comp d.mx)
      d.t d.lo d.hi d.mt d.ml d.mh).preimage (measurable_id.prodMk measurable_const)
  have hne : d.χ.restrict (away T d R σ) ≠ 0 := fun h => h0 (Measure.restrict_eq_zero.mp h)
  have : (ae (d.χ.restrict (away T d R σ))).NeBot := ae_neBot.mpr hne
  have hboth := (ae_restrict_mem hS).and (hm.valid.filter_mono (ae_mono Measure.restrict_le_self))
  obtain ⟨z₀, hz₀S, hz₀⟩ := hboth.exists
  exact away_split T d R hm hR σ z₀ hz₀ hz₀S

end SKSharp.Short.Proofs
