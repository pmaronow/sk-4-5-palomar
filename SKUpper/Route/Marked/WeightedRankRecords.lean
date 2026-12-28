module
public import SKUpper.Route.Marked.NativeFeatureRecords

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical
open SKUpper.Marked SKUpper.Marked.IncidentSpatial
namespace SKUpper.Route.MarkedHeat

def rankMul {v k : ℕ} (F G : RankedSourceTests v k) : RankedSourceTests v k where
  oldPair i j := F.oldPair i j * G.oldPair i j
  oldFresh i b := F.oldFresh i b * G.oldFresh i b
  separate a b := F.separate a b * G.separate a b
  same a := F.same a * G.same a
  branch a w := F.branch a w * G.branch a w
  independent w := F.independent w * G.independent w

theorem scale_rankMul {v k : ℕ} (W : ℝ) (F G : RankedSourceTests v k) :
    scaleRankedV5 W (rankMul F G) = rankMul (scaleRankedV5 W F) G := by
  simp only [scaleRankedV5,rankMul,mul_assoc]

theorem expect_rankMul {v k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → RankedSourceTests v k) (G : RankedSourceTests v k) :
    expectRankedV5 μ (fun z => rankMul (F z) G) = rankMul (expectRankedV5 μ F) G := by
  simp only [expectRankedV5,rankMul,integral_mul_const]

structure RankWeightsBounded {v k : ℕ} (G : RankedSourceTests v k) : Prop where
  oldFresh : ∀ i, Measurable (G.oldFresh i) ∧ ∀ b, ‖G.oldFresh i b‖ ≤ 1
  separate : Measurable (Function.uncurry G.separate) ∧ ∀ a b, ‖G.separate a b‖ ≤ 1
  same : Measurable G.same ∧ ∀ b, ‖G.same b‖ ≤ 1
  branch : Measurable (Function.uncurry G.branch) ∧ ∀ a w, ‖G.branch a w‖ ≤ 1
  independent : Measurable G.independent ∧ ∀ w, ‖G.independent w‖ ≤ 1

theorem jointRankIntegrable_mul {v k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : Trial) (T : MarkedSkeleton v k) (F : Ω → RankedSourceTests v k) (G : RankedSourceTests v k)
    (hf : JointRankIntegrableV5 μ D T F) (hg : RankWeightsBounded G) :
    JointRankIntegrableV5 μ D T (fun z => rankMul (F z) G) := by
  constructor
  · exact fun i j => (hf.oldPair i j).mul_const _
  · exact fun i => (hf.oldFresh i).mul_bdd ((hg.oldFresh i).1.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => (hg.oldFresh i).2 p.2)
  · exact hf.separate.mul_bdd (hg.separate.1.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => hg.separate.2 p.2.1 p.2.2)
  · have h := hf.same.mul_bdd (hg.same.1.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => hg.same.2 p.2)
    exact h.congr (.of_forall fun p => mul_assoc _ _ _)
  · have h := hf.branch.mul_bdd (hg.branch.1.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => hg.branch.2 p.2.1 p.2.2)
    apply h.congr
    filter_upwards with p
    by_cases e : (choiceAddress D T p.2.1).2 < freeQuantile D p.2.2 <;> simp [e,rankMul,Function.uncurry]
  · exact hf.independent.mul_bdd (hg.independent.1.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => hg.independent.2 p.2)

end SKUpper.Route.MarkedHeat
