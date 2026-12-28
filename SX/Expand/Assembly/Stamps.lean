module
public import SX.Expand.Statements.Stamps

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites

theorem expPanelLimit (merge : ExpMergeStatement) (bound : ExpPanelBoundStatement) :
    ExpPanelLimitStatement := by
  intro X s ν hfin hν a T xs hu R hR σ τ hσ F G C hC hF hG hb hb' hlim w
  let I := R.freeSlots
  let P (n : ℕ) (z : Times) := R.panel w (F n) (expMerge I (σ n) z)
  let Q (z : Times) := R.panel w G (expMerge I τ z)
  have hf n := bound X s ν hν a T xs R hR (F n) (hF n) C hC (hb n)
  have hg := bound X s ν hν a T xs R hR G hG C hC hb'
  have hseq (n : ℕ) : integrateSlots ν (R.panel w (F n)) I (σ n) =
      integrateSlots ν (P n) I id := (merge ν I (σ n)).1 _ (hf n).1
  change Tendsto (fun n => integrateSlots ν (R.panel w (F n)) I (σ n)) atTop
    (𝓝 (integrateSlots ν (R.panel w G) I τ))
  have hlimEq : integrateSlots ν (R.panel w G) I τ = integrateSlots ν Q I id :=
    (merge ν I τ).1 _ hg.1
  simp_rw [hseq,hlimEq]
  refine tendsto_integrateSlots I id P Q (expRouteBound s ν T xs C)
    (fun n => ((hf n).2 (σ n)).1) (fun n => ((hf n).2 (σ n)).2) ?_
  have hsep := (merge ν I τ).2 _ (R.slotsAE_separated hν (R.clean_draws hu hR) τ)
  refine SlotsAE.mono I id hsep ?_
  intro z hz
  have he (p : Level) : Tendsto (fun n => expMerge I (σ n) z p) atTop (𝓝 (expMerge I τ z p)) := by
    by_cases h : p ∈ I
    · simp only [expMerge,h,ite_true]
      exact tendsto_const_nhds
    · simpa only [expMerge,h,ite_false] using hσ p
  have hw := ofFree_continuous s hν
  exact (R.factor_tendsto hw.1 hw.2 _ _ he hz).mul (hlim R.tree _ _ he)

theorem expStampedLimit (panels : ExpPanelLimitStatement) : ExpStampedLimitStatement := by
  intro X s ν hfin hν a u T xs hu _huT gs σ τ hσ F G C hC hF hG hb hb' hlim
  let w := CompactWeights.ofFree s ν
  let term (z : Times) (f : CompactTree X → ℝ) (R : Route X) :=
    clockGateProduct (hardClockGate u) gs R.tree * integrateSlots ν (R.panel w f) R.freeSlots z
  have hsum (rs : List (Route X)) (hs : ∀ R ∈ rs, R ∈ routes a xs T) :
      Tendsto (fun n => (rs.map (term (σ n) (F n))).sum) atTop (𝓝 (rs.map (term τ G)).sum) := by
    induction rs with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact tendsto_const_nhds
    | cons R rs ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := panels X s ν hν a T xs hu R (hs _ List.mem_cons_self) σ τ hσ F G C hC hF hG hb hb' hlim
      exact (h.const_mul _).add (ih fun r hr => hs r (List.mem_cons_of_mem _ hr))
  exact hsum _ (fun _ => id)

end
end SKSharp
