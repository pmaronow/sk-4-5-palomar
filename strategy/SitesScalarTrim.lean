module
public import SpineTrim
public import SpineWarp
public import SitesGuard

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

lemma m_named (l : Bool) (A : Labels) :
    Q.m μ L l A T = (Rearranged.restore Q.levelClock 0 T).namedEval Q.scalarModel
      (μ.map Q.levelClock) Q.floor (fun z => lastPart L l A (fun x => z x 0)) := by
  have h := Rearranged.restore_realize Q.levelClock 0 (shapeOf T).1 (shapeOf T).2
  rw [realize_shapeOf] at h
  rw [h,CompactTree.namedEval_realize]
  rfl

lemma m_trim (l : Bool) (A : Labels) {M : Finset (Name O)}
    (ht : T.forward 0) (hn : T.labels.Nodup)
    (hM : ∀ x ∈ M, x ∈ T.labels) (hu : T.trimKeep (fun x => x ∈ M) = some U)
    (hL : ∀ z z', (∀ x ∈ M, z x = z' x) → lastPart L l A z = lastPart L l A z') :
    Q.m μ L l A T = Q.m μ L l A U := by
  have ho := CompactTree.trimKeep_forward _ _ _ ht hu
  rw [m_named,m_named,Rearranged.restore_ordered _ _ _ ht,Rearranged.restore_ordered _ _ _ ho]
  refine CompactTree.eval_trim _ _ _ ?_ ?_ (M := M) ?_ ?_ _ ?_
  · exact CompactTree.forward_mono bot_le (T.forward_retime _ Q.levelClock_mono 0 ht)
  · rwa [CompactTree.retime_labels]
  · rwa [CompactTree.retime_labels]
  · rw [CompactTree.retime_trim,hu]; rfl
  · exact fun z z' h => hL _ _ (fun x hx => congrFun (h x hx) 0)

theorem scalar_trim {M : Finset (Name O)} (a d : O)
    (ht : T.forward 0) (hn : T.labels.Nodup) (hM : ∀ x ∈ M, x ∈ T.labels)
    (hu : T.trimKeep (fun x => x ∈ M) = some U)
    (ha : .inl a ∈ M) (hd : .inl d ∈ M) (hm : ∀ j, mark i j ∈ M) :
    scalarFactor Q μ (pair a d) {i} T = scalarFactor Q μ (pair a d) {i} U := by
  apply cumulant_congr
  intro l A hA
  refine m_trim Q μ _ T U l A ht hn hM hu ?_
  intro z w e
  simp only [lastPart,pair,e _ ha,e _ hd]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_singleton.mp (hA hj),lastPair,lastPair,e _ (hm false),e _ (hm true)]

end
end SKSharp.Heat.Sites
