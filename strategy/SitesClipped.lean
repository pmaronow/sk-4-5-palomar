module
public import SitesPaid
public import SpinePair
public import ShortThermalWarpNames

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

def pairObservable : EndpointObservable D.N (Name O) :=
  fun t q z =>
    (atPair i (readName t z) - expectedSelfOverlap D
      ((CompactShape.realize t q).sharedLevel (mark i false) (mark i true))) * G (old (readName t z))

def clipped := endpointValue (trialCompleted D ht) D.profile.val D.s id (pairObservable D G i) T

lemma clipped_admissible [Fintype O] : Admissible (clipped D ht G i) := by
  obtain ⟨C,hC,hG⟩ := finite_bound G
  apply Admissible.endpoint _ _ _ _ monotone_id rfl continuous_id _ _
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hC)
  · intro t q σ
    unfold pairObservable
    rw [abs_mul]
    refine mul_le_mul ?_ (hG _) (abs_nonneg _) (by norm_num)
    have hu : |atPair i (readName t σ)| ≤ 1 := abs_overlap_le_one D.positiveSize _ _
    have hg : ∀ q, |expectedSelfOverlap D q| ≤ 1 := fun r =>
      (abs_of_nonneg (Path.mean01 D r).1).trans_le (Path.mean01 D r).2
    exact (abs_sub _ _).trans ((add_le_add hu (hg _)).trans_eq (by norm_num))
  · intro t σ
    have h : Continuous (expectedSelfOverlap D) :=
      continuous_vectorMeanOverlap D.profile.val D.β (SKUpper.oldTime D) D.s (oldTimeBound D)
    exact (continuous_const.sub (h.comp (continuous_sharedLevel (mark i false)
      (mark i true) t))).mul continuous_const

lemma clipped_value :
    clipped D ht G i T = (Rearranged.restore id 0 T).namedEval (trialCompleted D ht)
      D.profile.val D.s (fun z => (atPair i z -
        expectedSelfOverlap D (T.sharedLevel (mark i false) (mark i true))) * G (old z)) := by
  have h := Rearranged.restore_realize id 0 (shapeOf T).1 (shapeOf T).2
  rw [realize_shapeOf] at h
  rw [h,CompactTree.namedEval_realize]
  simp only [clipped,endpointValue,pairObservable,realize_shapeOf]

lemma clipped_ordered (ho : Deletion.Ordered 0 T) :
    clipped D ht G i T = response D ht G i T := by
  unfold clipped endpointValue
  dsimp only
  rw [mapClocks_id,CompactShape.clip_eq _ _ _ (forward _ T ho)]
  simp only [pairObservable,realize_shapeOf]
  rfl

lemma clipped_rearranged (e : Rearranged T U) (hn : T.labels.Nodup) :
    clipped D ht G i T = clipped D ht G i U := by
  refine Rearranged.endpoint_eq (trialCompleted D ht) D.profile.val D.s id
    (fun t z => (atPair i z - expectedSelfOverlap D (t.sharedLevel (mark i false) (mark i true))) *
      G (old z)) e hn ?_
  rw [e.level _ _ hn]

end
end SKSharp.Heat.Sites
