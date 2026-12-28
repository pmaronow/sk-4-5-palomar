module
public import SpineAuxCases

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

open Multiset
variable {r u v l : X} {U₀ : Option ClockLevel}

open Sites

lemma branchAt_names (T : CompactTree X) (k : X) (z : ClockLevel) :
    (branchAt z k T).labels = k ::ₘ T.labels := by
  simp only [branchAt,CompactTree.labels,forestLabels,twig,add_zero,add_comm T.labels,cons_add,zero_add]

lemma sideFrame_forward (K : CompactForest X) (ho : orderedForest t K)
    (ht : T.forward t) (ha : a ≤ t) : ((sideFrame t K).plug T).forward a := by
  refine (clockOrdered_plug (sideFrame t K) a T).mpr ⟨⟨ha,trivial⟩,⟨?_,trivial,trivial⟩,ht⟩
  exact forwardForest _ _ (from_strict (T := CompactTree.fork t K) ho).2

theorem before_support {z : ClockLevel} (hz : z < min p q)
    (ho : T.forward p) (hn : (k ::ₘ x ::ₘ y ::ₘ T.labels).Nodup) :
    let U := ((frame x y p q).lb k z).plug T
    U.forward 0 ∧ U.labels.Nodup := by
  obtain ⟨hR,hl,_⟩ := aux_initial x y p q
  dsimp only
  rw [lb_plug]
  refine ⟨⟨bot_le,sideFrame_forward _ hR (CompactTree.forward_mono (min_le_left _ _) ho)
    hz.le,trivial,trivial⟩,?_⟩
  rw [branchAt_names,frame,frame_labels,hl,cons_add,cons_add,zero_add]
  exact hn

theorem between_support {z : ClockLevel} (hz : z ∈ Ioo (min p q) p)
    (ho : T.forward p) (hn : (k ::ₘ x ::ₘ y ::ₘ T.labels).Nodup) :
    let U := ((frame x y p q).onEdge k z).plug T
    U.forward 0 ∧ U.labels.Nodup := by
  obtain ⟨hR,hl,_⟩ := aux_initial x y p q
  dsimp only
  rw [onEdge_plug]
  refine ⟨frame_order _ hR _ ⟨hz.1.le,CompactTree.forward_mono hz.2.le ho,trivial,trivial⟩,?_⟩
  rw [frame,frame_labels,hl,branchAt_names,add_cons,cons_add,cons_add,zero_add]
  exact hn

end Spine

end
end SKSharp.Heat
