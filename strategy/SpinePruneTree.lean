module
public import SpinePruneStep

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

namespace Deletion

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {keep : X → Prop} {g : CompactForest X → ℝ}

variable {F : CompactTree X → ℝ} {G : CompactForest X → ℝ}

lemma leaf_law (hw : Normal w) (hk : keep x) (a : ClockLevel) (M : Multiset X) :
    TreeLaw w x keep a (.leaf M) := by
  intro F f hf e
  have h₀ : (leaf (x ::ₘ M)).trimKeep keep = some (.leaf (x ::ₘ M.filter keep)) := by
    rw [trimKeep,filter_cons_of_pos _ hk]
    simp only [cons_ne_zero,ite_false]
  rw [CompactTree.choose,e _ _ h₀]
  simp_rw [e.edge hk]
  by_cases h : M.filter keep = 0
  · simp only [trimKeep,h,ite_true,lift,setIntegral_const,smul_eq_mul]
    change f (twig x) - _ = _
    rw [← hw.terminal a]
    ring
  simp only [trimKeep,ite_eq_right h,lift,CompactTree.choose]

lemma fork_law [IsFiniteMeasure w.free] (hw : Normal w) (hk : keep x)
    (h : Ordered a (.fork p l)) (hl : ForestLaw w x keep p l) :
    TreeLaw w x keep a (.fork p l) := by
  intro F f hf e
  have he := compress hw h.1 (trimForestOrder keep p l h.2) x hf
  change (fork p l).choose w x a F = result w x a f (trimKeep keep (fork p l))
  rw [CompactTree.choose,hl .nil hf (e.fork p),e.vertex hk]
  simp_rw [e.edge hk,trim_fork]
  refine Eq.trans ?_ he
  simp only [CompactForest.append]
  ring

mutual
  theorem tree_law [IsFiniteMeasure w.free] (hw : Normal w) (hk : keep x)
      (a : ClockLevel) (T : CompactTree X) (h : Ordered a T) : TreeLaw w x keep a T := by
    cases T with
    | leaf M => exact leaf_law hw hk a M
    | fork p l => exact fork_law hw hk h (forest_law hw hk p l h.2)
  termination_by structural T

  theorem forest_law [IsFiniteMeasure w.free] (hw : Normal w) (hk : keep x)
      (a : ClockLevel) (l : CompactForest X) (h : OrderedForest a l) : ForestLaw w x keep a l := by
    cases l with
    | nil => exact nil_law w x keep a
    | cons t ts => exact cons_law (tree_law hw hk a t h.1) (forest_law hw hk a ts h.2)
  termination_by structural l
end

end Deletion

end
end SKSharp.Heat
