module
public import SX.EarlyLong.Statements.Variation
public import HeatTwoClassify
public import HeatCombPanel
public import PlacementPairFrame
public import HeatCubicTemplateGeometry

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL SKSharp.Heat.Placement
open scoped Classical

private theorem vcut_assign_off (r : VRoute) (σ : Times) (q q' : SKUpper.Level)
    {x : SKUpper.Level} (hx : x ≠ r.pivot) :
    r.assignment σ q x = r.assignment σ q' x := by
  change patchTimes {0, r.pivot, 1} σ (Function.update id r.pivot q) x =
    patchTimes {0, r.pivot, 1} σ (Function.update id r.pivot q') x
  by_cases hm : x ∈ ({0, r.pivot, 1} : Finset SKUpper.Level)
  · rw [patchTimes_of_mem _ _ _ hm, patchTimes_of_mem _ _ _ hm]
    rw [Function.update_of_ne hx, Function.update_of_ne hx]
  · rw [patchTimes_of_nmem _ _ _ hm, patchTimes_of_nmem _ _ _ hm]

private theorem vcut_assign_pivot (r : VRoute) (σ : Times) (q : SKUpper.Level) :
    r.assignment σ q r.pivot = q := by
  change patchTimes {0, r.pivot, 1} σ (Function.update id r.pivot q) r.pivot = q
  rw [patchTimes_of_mem _ _ _ (by simp), Function.update_self]

private theorem vcut_zero_ne_pivot (r : VRoute) : (0 : SKUpper.Level) ≠ r.pivot := by
  intro h
  apply r.template.root
  rw [h]
  exact SKSharp.Heat.Sites.history_pivot

private theorem vcut_assign_zero (r : VRoute) (σ : Times) (q : SKUpper.Level) :
    r.assignment σ q 0 = 0 := by
  change patchTimes {0, r.pivot, 1} σ (Function.update id r.pivot q) 0 = 0
  rw [patchTimes_of_mem _ _ _ (by simp)]
  rw [Function.update_of_ne (vcut_zero_ne_pivot r)]
  rfl

private theorem vcutBase_update (r : VRoute) (σ : Times) (q₀ q : SKUpper.Level) :
    Function.update (Function.update (r.assignment σ q₀) r.pivot q₀) r.pivot q =
      r.assignment σ q := by
  funext x
  by_cases hx : x = r.pivot
  · subst x
    rw [Function.update_self, vcut_assign_pivot]
  ·
    rw [Function.update_of_ne hx, Function.update_of_ne hx]
    exact vcut_assign_off r σ q₀ q hx

public theorem VariationCut : SKSharp.EL.VariationCutStatement := by
  intro r hr σ hcell
  obtain ⟨q₀, hq₀⟩ := hcell
  obtain ⟨S, k, T, hf⟩ := SKSharp.Heat.Sites.CombPanel.frame (σ := r.assignment σ q₀)
    r.template r.valid (by rw [vcut_assign_zero r σ q₀]; exact hq₀.2)
  have hc := SKSharp.Heat.Sites.OffPair.compatible r.off hf
  refine ⟨⟨k, S.retimeClocks (Function.update (r.assignment σ q₀) r.pivot q₀),
    fun i => (T i).retimeClocks (Function.update (r.assignment σ q₀) r.pivot q₀), ?_, ?_⟩⟩
  · intro q hq
    have hm := hf.single_move SKSharp.Heat.Sites.history_pivot
      (Function.update (r.assignment σ q₀) r.pivot q₀) q
    rw [vcutBase_update r σ q₀ q] at hm
    exact hm
  · intro m hm i hi
    rw [pairChild_retime T (Function.update (r.assignment σ q₀) r.pivot q₀)] at hi
    simp only [activeChild_retime]
    exact hc m hm i hi

end SKSharp.EarlyLong.Proofs
