module
public import SX.EarlyLong.Statements.Variation
public import SKUpper.Route.Marked.ThirdNativeSingleton

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set
open scoped Classical
open SKUpper QuantitativePaper
open SKSharp.Thermal SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree
open SKSharp.Heat.MarkedNames SKSharp.Heat.Sites

private theorem integral_mul_abs_le {α β : Type} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (φ : α → β)
    (f g : β → ℝ) :
    |∫ x, f (φ x) * g (φ x) ∂P| ≤ ((∫ x, f (φ x) ^ 2 ∂P) + ∫ x, g (φ x) ^ 2 ∂P) / 2 := by
  have hf : Integrable (fun x => f (φ x) ^ 2) P := Integrable.of_finite
  have hg : Integrable (fun x => g (φ x) ^ 2) P := Integrable.of_finite
  have hfg : Integrable (fun x => f (φ x) * g (φ x)) P := Integrable.of_finite
  calc |∫ x, f (φ x) * g (φ x) ∂P| ≤ ∫ x, |f (φ x) * g (φ x)| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (f (φ x) ^ 2 + g (φ x) ^ 2) / 2 ∂P := by
        refine integral_mono hfg.abs ((hf.add hg).div_const 2) (fun x => ?_)
        rw [abs_mul]
        nlinarith [sq_abs (f (φ x)), sq_abs (g (φ x)), sq_nonneg (|f (φ x)| - |g (φ x)|)]
    _ = ((∫ x, f (φ x) ^ 2 ∂P) + ∫ x, g (φ x) ^ 2 ∂P) / 2 := by
        rw [integral_div, integral_add hf hg]

private theorem free_atomless (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, strict, _⟩ := clock
  have hm : Measurable (varianceMap D) := by
    have h : (varianceMap D) = e := (funext he).symm
    rw [h]
    exact e.continuous.measurable
  have ha := mass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, strict.injective.eq_iff]
  rwa [hs] at ha

private theorem replicaMoment_two_le (D : Trial) (hρ : 0 < D.ρ) (a : Level) :
    SKSharp.Path.replicaMoment D a 1 2 ≤ singleForkReplicaDefectV4 D a := by
  have : IsProbabilityMeasure (replicaLaw D a) := by
    unfold replicaLaw
    infer_instance
  have : IsProbabilityMeasure ((replicaLaw D a).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hmean : ∫ p : Configuration D.N × Configuration D.N, overlap D.N p.1 p.2
      ∂((replicaLaw D a).map Prod.snd) = expectedSelfOverlap D a :=
    SKUpper.Route.MarkedHeat.ThirdNative.replica_overlap_mean D hρ a
  have hV : ∫ p : Configuration D.N × Configuration D.N, (overlap D.N p.1 p.2 - (a : ℝ)) ^ 2
      ∂((replicaLaw D a).map Prod.snd) = singleForkReplicaDefectV4 D a := by
    rw [integral_map measurable_snd.aemeasurable
      (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
        (overlap D.N p.1 p.2 - (a : ℝ)) ^ 2)).aestronglyMeasurable]
    rfl
  have hzero : ∫ p : Configuration D.N × Configuration D.N,
      (overlap D.N p.1 p.2 - expectedSelfOverlap D a) ∂((replicaLaw D a).map Prod.snd) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), hmean]
    simp
  have hdiff : ∫ p : Configuration D.N × Configuration D.N, (overlap D.N p.1 p.2 - (a : ℝ)) ^ 2
      ∂((replicaLaw D a).map Prod.snd) =
      (∫ p : Configuration D.N × Configuration D.N,
        (overlap D.N p.1 p.2 - expectedSelfOverlap D a) ^ 2 ∂((replicaLaw D a).map Prod.snd))
        + (expectedSelfOverlap D a - (a : ℝ)) ^ 2 := by
    have he : (fun p : Configuration D.N × Configuration D.N => (overlap D.N p.1 p.2 - (a : ℝ)) ^ 2)
        = fun p => ((overlap D.N p.1 p.2 - expectedSelfOverlap D a) ^ 2
            + (2 * (expectedSelfOverlap D a - (a : ℝ))) * (overlap D.N p.1 p.2 - expectedSelfOverlap D a))
          + (expectedSelfOverlap D a - (a : ℝ)) ^ 2 :=
      funext fun _ => by ring
    rw [he, integral_add Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hzero]
    simp
  have hgoal : SKSharp.Path.replicaMoment D a 1 2 =
      ∫ p : Configuration D.N × Configuration D.N,
        (overlap D.N p.1 p.2 - expectedSelfOverlap D a) ^ 2 ∂((replicaLaw D a).map Prod.snd) := by
    unfold SKSharp.Path.replicaMoment
    rw [integral_map measurable_snd.aemeasurable
      (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
        (overlap D.N p.1 p.2 - expectedSelfOverlap D a) ^ 2)).aestronglyMeasurable]
    congr 1
    funext z
    simp [sq_abs]
  rw [hgoal]
  have hsq := sq_nonneg (expectedSelfOverlap D a - (a : ℝ))
  linarith [hV, hdiff, hsq]

public theorem VariationAmplitude : SKSharp.EL.VariationAmplitudeStatement := by
  intro s r hr σ q hq
  have hρ : 0 < s.D.ρ := s.time.1
  have hν : ∀ q' : Level, freeMeasure s.D {q'} = 0 :=
    fun q' => free_atomless s.D s.clock s.transport q'
  have ho : (r.tree σ q).orderedForks := hq.2.2
  have hT : (r.tree σ q).labels = r.path.tree.labels := by
    unfold SKSharp.EL.VRoute.tree
    rw [CompactTree.retime_labels]
  have hL := hT.trans hr.labels
  have hphys : r.physical s σ q = (r.tree σ q).namedEval (trialCompleted s.D hρ)
      s.D.profile.val s.D.s
      (fun z => markedFluctuation s.D r.i (r.tree σ q) z * markedFluctuation s.D r.j (r.tree σ q) z) := by
    unfold SKSharp.EL.VRoute.physical
    rw [endpointProductMoment_ordered _ _ _ _ _ _ ho]
    congr 1
    funext z
    simp [Finset.prod_pair r.diff]

  have hsplit : ∀ l : ℕ, l ∈ ({r.i, r.j} : Finset ℕ) →
      (r.tree σ q).namedEval (trialCompleted s.D hρ) s.D.profile.val s.D.s
        (fun z => markedFluctuation s.D l (r.tree σ q) z ^ 2)
        ≤ singleForkReplicaDefectV4 s.D (σ (r.slot l)) := by
    intro l hl
    have h1 := hr.reads σ q l hl
    have hFP := fluctuationPower_read s.D s.hm s.size s.time (SKSharp.WeakClock.of_upper s.clock)
      hν (r.tree σ q) ho hL hl (by norm_num : (2 : ℕ) ≠ 0)
    have hsq : (fun z => markedFluctuation s.D l (r.tree σ q) z ^ 2)
        = (fun z => |markedFluctuation s.D l (r.tree σ q) z| ^ 2) :=
      funext fun z => (sq_abs _).symm
    have hne : ¬ (r.tree σ q).shareLeaf (mark l false) (mark l true) := h1.2
    have hsl : (r.tree σ q).sharedLevel (mark l false) (mark l true) = σ (r.slot l) := h1.1
    have e2 : productReplicaPower s.D 2 (r.tree σ q) l
        = SKSharp.Path.replicaMoment s.D (σ (r.slot l)) 1 2 := by
      unfold productReplicaPower
      rw [ite_eq_right hne, hsl]
    rw [hsq, hFP, e2]
    exact replicaMoment_two_le s.D hρ _

  have hprod : |(r.tree σ q).namedEval (trialCompleted s.D hρ) s.D.profile.val s.D.s
      (fun z => markedFluctuation s.D r.i (r.tree σ q) z * markedFluctuation s.D r.j (r.tree σ q) z)|
      ≤ ((r.tree σ q).namedEval (trialCompleted s.D hρ) s.D.profile.val s.D.s
            (fun z => markedFluctuation s.D r.i (r.tree σ q) z ^ 2)
          + (r.tree σ q).namedEval (trialCompleted s.D hρ) s.D.profile.val s.D.s
            (fun z => markedFluctuation s.D r.j (r.tree σ q) z ^ 2)) / 2 := by
    unfold CompactTree.namedEval
    dsimp only
    have : MeasurableSingletonClass (Outcome (Configuration s.D.N) (shapeOf (r.tree σ q)).1) :=
      outcomeSingleton (S := Configuration s.D.N) (shapeOf (r.tree σ q)).1
    have : IsProbabilityMeasure (spinLaw (trialCompleted s.D hρ) s.D.profile.val s.D.s
        (shapeOf (r.tree σ q)).1 (shapeOf (r.tree σ q)).2) :=
      spinLaw_probability (trialCompleted s.D hρ) s.D.profile.val s.D.s
        (shapeOf (r.tree σ q)).1 (shapeOf (r.tree σ q)).2
    exact integral_mul_abs_le _ (readName (shapeOf (r.tree σ q)).1)
      (fun z => markedFluctuation s.D r.i (r.tree σ q) z)
      (fun z => markedFluctuation s.D r.j (r.tree σ q) z)
  rw [hphys]
  refine hprod.trans ?_
  have hi := hsplit r.i (by simp)
  have hj := hsplit r.j (by simp)
  unfold SKSharp.EL.VRoute.charge
  linarith

end SKSharp.EarlyLong.Proofs
