module
public import SX.Short.Statements.GrowthTransfer
import SitesOriginal
import SitesCenter
import SitesMarginal
import SitesNative
import ScorePath
import HeatPairTrialMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp.Short.Proofs
noncomputable section

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity
open CompactShape Thermal

private instance instDecNameShort {O : Type} : DecidableEq (Name O) := Classical.decEq _

private theorem centered_abs_le {O : Type} (D : Trial) (i : ℕ) (q : Level)
    (w : Name O → Configuration D.N) (g : ℝ) :
    |(SKSharp.Heat.Sites.atPair i w - expectedSelfOverlap D q) * g| ≤ 2 * |g| := by
  have h1 := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize (w (mark i false)) (w (mark i true)))
  have h2 := SKSharp.Path.mean01 D q
  have hb : |SKSharp.Heat.Sites.atPair i w - expectedSelfOverlap D q| ≤ 2 := by
    rw [abs_le]
    unfold SKSharp.Heat.Sites.atPair
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg g)

private theorem response_abs_le {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (U : CompactTree (Name O)) :
    |SKSharp.Heat.Sites.response D ht G i U| ≤
      2 * U.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => |G (old w)|) := by
  unfold SKSharp.Heat.Sites.response CompactTree.namedEval
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf U).1
  let _ := spinLaw_probability (trialCompleted D ht) D.profile.val D.s (shapeOf U).1 (shapeOf U).2
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z => ?_
  exact centered_abs_le D i _ _ _

private theorem namedEval_abs_nonneg {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (U : CompactTree (Name O)) :
    0 ≤ U.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => |G (old w)|) := by
  unfold CompactTree.namedEval
  exact integral_nonneg fun _ => abs_nonneg _

private theorem transport_abs {O : Type} [Fintype O] [Nonempty O] (D : Trial) (n : ℕ)
    (hn : 0 < n) (hN : D.N = n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ q, freeMeasure D {q} = 0) (G : (O → Configuration D.N) → ℝ)
    {T U : CompactTree (Name O)} (ho : T.orderedForks) (hu : U.orderedForks)
    (hT : T.labels = (emptyNames O).val)
    (hU : ∀ x ∈ emptyNames O, U.labels.count x = 1)
    (he : U.trimKeep (fun x => x ∈ emptyNames O) = T.trimKeep (fun x => x ∈ emptyNames O)) :
    U.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|) =
      T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|) := by
  let Gc : (O → Configuration (n+1)) → ℝ := fun z => |G (fun o => castConfiguration hN.symm (z o))|
  have hG : Casts D hN Gc (fun w => |G w|) := by
    intro w
    simp only [Gc, Function.comp_apply, castConfiguration_symm]
  have hTe := original_named D hn ht clock hN Gc (fun w => |G w|) hG T ho
  have hUe := original_named D hn ht clock hN Gc (fun w => |G w|) hG U hu
  have hTc : ∀ x ∈ emptyNames O, T.labels.count x = 1 := old_once hT
  have key : original (ofTrial D hn ht clock) D.profile.val Gc U =
      original (ofTrial D hn ht clock) D.profile.val Gc T :=
    common_marginal (ofTrial D hn ht clock) D.profile.val D.profile.property hν
      (emptyNames O) ⟨_, active_original ∅ (Classical.arbitrary O)⟩
      (fun z => Gc (fun o => z (oldName o))) hu ho hU hTc he
  calc U.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|)
      = original (ofTrial D hn ht clock) D.profile.val Gc U := hUe.symm
    _ = original (ofTrial D hn ht clock) D.profile.val Gc T := key
    _ = T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => |G (old w)|) := hTe

public theorem GrowthPruneCharge : SKSharp.GrowthPruneChargeStatement := by
  intro hSE p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N R hR => ?_
  unfold SKSharp.growthBase SKSharp.growthBoth at hR
  obtain ⟨⟨hS, -⟩, -⟩ := hR
  unfold SKSharp.growthScales at hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVC, hfree, -, -⟩ := hS
  unfold SKSharp.growthPruneCharge
  intro w y hy G T keep tags U hU he hl
  obtain ⟨hTo, -, hTl, -⟩ := hSE R.D w.n w.hn w.hN w.ht w.hc hVC w.h 3 (Finset.range 4) le_rfl
    (by simp) y hy (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl)
  have hTl' : T.labels = (emptyNames (JointName w.h)).val := hTl
  have hTo' : T.orderedForks := hTo
  have hcT : ∀ x ∈ emptyNames (JointName w.h), T.labels.count x = 1 := old_once hTl'
  have hcU : ∀ x ∈ emptyNames (JointName w.h), U.labels.count x = 1 := by
    intro x hx
    have hnot : x ∉ tags := by
      intro hm
      rcases x with o | ⟨i, b⟩
      · have hm' : (Sum.inl o : Name (JointName w.h)) ∈ marks 0 ++ marks 1 := hm
        simp [marks, mark] at hm'
      · have h' : i ∈ (∅ : Labels) := (active_mark (O := JointName w.h) ∅ i b).mp hx
        simp at h'
    rw [hl, Multiset.count_add, Multiset.count_eq_zero.mpr (fun h => hnot (Multiset.mem_coe.mp h)),
      hcT x hx, zero_add]
  have htr := transport_abs (O := JointName w.h) R.D w.n w.hn w.hN w.ht w.hc hfree G
    hTo' hU hTl' hcU he
  have hRHS : w.law y (fun t => |G t|) =
      T.namedEval (trialCompleted R.D w.ht.1) R.D.profile.val R.D.s (fun z => |G (old z)|) := rfl
  unfold SKSharp.Heat.Sites.observedCharge
  rw [hRHS]
  split_ifs
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (namedEval_abs_nonneg R.D w.ht.1 G T)
  · refine (response_abs_le R.D w.ht.1 G 0 U).trans (le_of_eq ?_)
    rw [htr]

end
end SKSharp.Short.Proofs
