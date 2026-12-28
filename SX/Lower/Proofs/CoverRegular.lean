module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open SKUpper
open scoped Classical

private lemma rep_measurable {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) :
    Measurable (fun q : Level => SKSharp.Path.replicaMoment X.D q 1 2) := by
  have e : (fun q : Level => SKSharp.Path.replicaMoment X.D q 1 2) =
      fun q : Level => ∫ z, centeredOverlap X.D q z ^ 2 ∂replicaLaw X.D q := by
    funext q
    simp only [SKSharp.Path.replicaMoment, centeredOverlap, div_one, sq_abs]
  rw [e]
  exact SKSharp.centered_replicaMoment_measurable X.D X.ht.1 2

private lemma rep_bounds {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) (q : Level) :
    0 ≤ SKSharp.Path.replicaMoment X.D q 1 2 ∧ SKSharp.Path.replicaMoment X.D q 1 2 ≤ 4 := by
  have : IsProbabilityMeasure (replicaLaw X.D q) := by
    unfold replicaLaw
    infer_instance
  constructor
  · unfold SKSharp.Path.replicaMoment
    exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  · unfold SKSharp.Path.replicaMoment
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      (integrable_const (4:ℝ)) (Eventually.of_forall fun z => ?_)).trans_eq (by simp)
    show |centeredOverlap X.D q z / 1| ^ 2 ≤ 4
    rw [div_one]
    have h2 : |centeredOverlap X.D q z| ≤ 2 := centeredOverlap_bound X.D q z
    nlinarith [abs_nonneg (centeredOverlap X.D q z)]

private lemma oldLevel_measurable {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (i : SKSharp.Low.Index s) :
    Measurable (fun x : ℝ => X.oldLevel s e x i) := by
  cases i with
  | none =>
    show Measurable (SKSharp.LowerFork.translatedMark (X.offset s e))
    exact SKSharp.LowerFork.translatedMark_measurable _
  | some i =>
    show Measurable (SKSharp.LowerFork.translatedMark (X.offsets s i))
    exact SKSharp.LowerFork.translatedMark_measurable _

private lemma cover_measurable {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) :
    Measurable (fun t : ℝ × Level × Level => X.cover s e t.1 t.2.1 t.2.2) := by
  unfold SKSharp.Low.Sample.cover
  apply Measurable.add
  · exact (rep_measurable X).comp (measurable_fst.comp measurable_snd)
  · apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro k _
    exact SKSharp.Heat.Spine.farEnvelope_measurable X.D X.ht.1 (X.oldWidth s i)
      (2*(s.length+1)) 2 (fun t : ℝ × Level × Level => X.oldLevel s e t.1 i)
      (fun t : ℝ × Level × Level => X.oldLevel s e t.1 k)
      (fun t : ℝ × Level × Level => t.2.1) (fun t : ℝ × Level × Level => t.2.2)
      ((oldLevel_measurable X s e i).comp measurable_fst)
      ((oldLevel_measurable X s e k).comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

private lemma cover_bounded {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) :
    ∃ B : ℝ, ∀ x q z, X.cover s e x q z ∈ Icc 0 B := by
  have hN : 2 ≤ X.D.N := by
    rw [X.hN]
    exact X.hn
  refine ⟨4 + ∑ i : SKSharp.Low.Index s, ∑ k : SKSharp.Low.Index s,
    5 * ((2 / |X.oldWidth s i|) ^ (2 * (s.length + 1)) * (2:ℝ) ^ 2), ?_⟩
  intro x q z
  unfold SKSharp.Low.Sample.cover
  rw [Set.mem_Icc]
  constructor
  · exact add_nonneg (rep_bounds X q).1
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        SKSharp.Heat.Spine.farEnvelope_nonneg X.D hN X.ht.1 (X.oldWidth s i)
          (2 * (s.length + 1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k) q z)
  · exact add_le_add (rep_bounds X q).2
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        SKSharp.Heat.Spine.farEnvelope_bound X.D hN X.ht.1 (X.oldWidth s i)
          (2 * (s.length + 1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k) q z)

public theorem CoverRegular : SKSharp.Low.CoverRegularStatement := by
  intro P X s e
  exact ⟨cover_measurable X s e, cover_bounded X s e⟩

end SKSharp.Lower.Proofs
