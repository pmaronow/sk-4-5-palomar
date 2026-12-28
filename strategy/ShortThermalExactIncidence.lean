module
public import ShortThermalIncidence
public import ShortThermalForkAlgebra

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

def armAttachment (old x : X) : Option ClockLevel → CompactTree X
  | none => .leaf (x ::ₘ old ::ₘ 0)
  | some u => CompactTree.branchAt u x (CompactTree.twig old)

theorem choose_leaf_option (w : CompactWeights) (x old : X) (p : ClockLevel)
    (f : CompactTree X → ℝ) :
    CompactTree.choose w x p (CompactTree.twig old) f =
      signedArm (w.free.restrict (Ioc p 1)) (fun U => f (armAttachment old x U)) := rfl

theorem choose_afterArm (w : CompactWeights) (y : X) (r p : ClockLevel) {k : ℕ}
    (T : Fin k → CompactTree X) (i : Fin k) (t : CompactTree X) (f : CompactTree X → ℝ) :
    CompactTree.choose w y r (indexedFork p (Function.update T i t)) f =
      (CompactTree.choose w y p t
        (fun u => f (indexedFork p (Function.update T i u))) +
        ∑ j ∈ Finset.univ.erase i, CompactTree.choose w y p (T j)
          (fun u => f (indexedFork p (Function.update (Function.update T i t) j u)))) +
      (w.left p-(k:ℝ)*w.right p)*f (atFork p (Function.update T i t) y) -
      ∫ z in Ioo r p, f (CompactTree.branchAt z y (indexedFork p (Function.update T i t))) ∂w.free := by
  rw [choose_indexedFork]
  congr 2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp only [Function.update_self, Function.update_idem]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem runTwo_fork_incidence (w : CompactWeights) (x y : X) (r p : ClockLevel)
    {k : ℕ} (T : Fin k → CompactTree X) (f : CompactTree X → ℝ) :
    CompactTree.run w r [x,y] (indexedFork p T) f =
      (∑ i, CompactTree.choose w x p (T i) fun t =>
        (CompactTree.choose w y p t
          (fun u => f (indexedFork p (Function.update T i u))) +
          ∑ j ∈ Finset.univ.erase i, CompactTree.choose w y p (T j)
            (fun u => f (indexedFork p (Function.update (Function.update T i t) j u)))) +
        (w.left p-(k:ℝ)*w.right p)*f (atFork p (Function.update T i t) y) -
        ∫ z in Ioo r p, f (CompactTree.branchAt z y (indexedFork p (Function.update T i t))) ∂w.free) +
      (w.left p-(k:ℝ)*w.right p) * (
        CompactTree.choose w y p (CompactTree.twig x) (fun u => f (.fork p (.cons u (indexedForest T)))) +
        (∑ i, CompactTree.choose w y p (T i) (fun u => f (atFork p (Function.update T i u) x))) +
        (w.left p-((k:ℝ)+1)*w.right p)*f (.fork p (.cons (CompactTree.twig y)
          (.cons (CompactTree.twig x) (indexedForest T)))) -
        ∫ z in Ioo r p, f (CompactTree.branchAt z y (atFork p T x)) ∂w.free) -
      ∫ z in Ioo r p, (
        CompactTree.choose w y z (indexedFork p T) (fun u => f (CompactTree.branchAt z x u)) +
        CompactTree.choose w y z (CompactTree.twig x)
          (fun u => f (.fork z (.cons (indexedFork p T) (.cons u .nil)))) +
        (w.left z-2*w.right z)*f (.fork z (.cons (CompactTree.twig y)
          (.cons (indexedFork p T) (.cons (CompactTree.twig x) .nil)))) -
        ∫ u in Ioo r z, f (CompactTree.branchAt u y (CompactTree.branchAt z x (indexedFork p T))) ∂w.free)
      ∂w.free := by
  simp only [CompactTree.run]
  rw [choose_indexedFork, choose_afterAtFork]
  simp_rw [choose_afterArm, choose_onStem]

theorem update_attachments_comm {k : ℕ} (T : Fin k → CompactTree X) {i j : Fin k} (hij : i ≠ j)
    (t u : CompactTree X) :
    Function.update (Function.update T i t) j u = Function.update (Function.update T j u) i t := by
  exact Function.update_comm hij t u T

end
end SKSharp.Thermal
