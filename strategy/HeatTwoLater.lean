module
public import HeatTwoTrim
public import HeatPairMarginal
public import KScalarPairMarginal
public import ShortThermalPrefixGates
public import HeatSlotPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

open SKSharp.Path

theorem compactArm_pair (hN : 2≤D.N) (ht : 0<D.ρ) (p : Level)
    (T : CompactTree X) (hT : T.forward p) (ho : T.orderedForks) (hd : T.labels.Nodup)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hS : ¬T.shareLeaf x y) (F : PairSpin D → ℝ) :
    compactArm D p T (fun v => F (readName (shapeOf T).1 v x,readName (shapeOf T).1 v y))
      =ᵐ[physicalLaw D] (law D)[pathPairRead D (T.sharedLevel x y) F | past D p] := by
  let M : Finset X := {x,y}
  have hM : M.Nonempty := Finset.insert_nonempty _ _
  have hm (z : X) (hz : z ∈ M) : z ∈ T.labels := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy
  obtain ⟨U,hU,hUl,_,hUr,_⟩ := T.trim_selected ho hd M hM hm
  have hUx : U.labels = x ::ₘ y ::ₘ 0 := by
    simp [hUl,M,hxy]
  have hg := T.trim_pair_geometry (fun z => z ∈ M) U ho (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (count_eq_one_of_mem hd hx)
    (count_eq_one_of_mem hd hy) hU
  have hS' : ¬U.shareLeaf x y := fun h => hS (hg.1.mpr h)
  have he := U.reduced_binary hUr hxy hUx hS'
  rw [← hg.2] at he
  have hp := forward_sharedLevel_le T p hT x y
  let G (v : Assignment (Configuration D.N) M) :=
    F (v ⟨x,Finset.mem_insert_self ..⟩, v ⟨y,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have heq := compactArm_trim D ht p T U _ hT (pairSlot_ordered hp x y) M G hU
    (fun z hz => count_eq_one_of_mem hd (hm z hz)) hUl he
  have hf := trialSlot_pair_projection D hN ht hp x y F
  refine heq.trans ?_
  refine EventuallyEq.trans (.of_forall fun ω => ?_)
    (show _ =ᵐ[physicalLaw D] _ from hf)
  rw [trialSlotKernel_apply]
  apply integral_congr_ae (.of_forall fun v => ?_)
  change F (readName (namedPairShape x y) v x,readName (namedPairShape x y) v y) = F (v.1,v.2.1)
  rw [namedPair_read_left hxy,namedPair_read_right hxy]

end
end SKSharp.Heat.Cubic
