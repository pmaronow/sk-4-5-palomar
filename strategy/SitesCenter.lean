module
public import WeakClock
public import SitesNative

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

theorem restored_named (G : (O → Configuration (n+1)) → ℝ)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (A : Labels) :
    restored Q μ G A T = T.namedEval Q.physicalModel μ Q.floor
      (compactRestPart Q.alpha Q.center G A T) := by
  refine Eq.trans ?_ (as_named Q μ T ho _)
  unfold restored endpointValue
  dsimp only
  rw [realize_shapeOf]

lemma zero_shift (D : AnisotropicSpinModel n) (a : ℝ) (T : CompactTree X)
    (F G : (X → Configuration n) → ℝ) (b c : ℝ) (hg : T.namedEval D μ a G = 0) :
    T.namedEval D μ a (fun z => (F z - b)*G z) =
    T.namedEval D μ a (fun z => (F z - c)*G z) := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration n) t
  let _ := spinLaw_probability D μ a t q
  unfold CompactTree.namedEval at hg ⊢
  dsimp only at hg ⊢
  simp only [sub_mul,integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,hg,mul_zero]

def atPair (i : ℕ) (w : Name O → Configuration n) :=
  overlap n (w (mark i false)) (w (mark i true))

def response (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (i : ℕ) (T : CompactTree (Name O)) :=
  T.namedEval (trialCompleted D ht) D.profile.val D.s
    (fun z => (atPair i z - expectedSelfOverlap D (T.sharedLevel (mark i false) (mark i true))) * G (old z))

theorem restored_one (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1)
    (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (hG : Casts D hN G G') (T : CompactTree (Name O)) (ho : T.orderedForks)
    (hz : original (ofTrial D hn hρ clock) D.profile.val G T = 0) (i : ℕ) :
    let Q := ofTrial D hn hρ clock
    restored Q D.profile.val G {i} T =
      if T.shareLeaf (mark i false) (mark i true) then 0 else Q.alpha/2 * response D hρ.1 G' i T := by
  intro Q
  rw [original_named D hn hρ clock hN G G' hG T ho] at hz
  rw [restored_named Q D.profile.val G T ho]
  refine (named_cast D hρ.1 hN T (compactRestPart Q.alpha Q.center G {i} T)).trans ?_
  by_cases hs : T.shareLeaf (mark i false) (mark i true)
  · simp [compactRestPart,compactRestPair,hs,CompactTree.namedEval]
  rw [ite_eq_right hs]
  unfold response
  let q := T.sharedLevel (mark i false) (mark i true)
  rw [← zero_shift D.profile.val (trialCompleted D hρ.1) D.s T (atPair i)
    (fun w => G' (old w)) (Q.center q) (expectedSelfOverlap D q) hz,← CompactTree.namedEval_const_mul]
  congr 1
  funext w
  simp only [compactRestPart,Finset.prod_singleton,compactRestPair,hs,ite_false,Function.comp_apply,
    overlap_cast,atPair,q]
  rw [show (fun o => castConfiguration hN (w (Sum.inl o))) = castConfiguration hN ∘ old w from rfl,hG]
  ring

end
end SKSharp.Heat.Sites
