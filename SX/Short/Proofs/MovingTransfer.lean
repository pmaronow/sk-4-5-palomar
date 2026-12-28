module
public import SX.Short.Statements.MovingExterior
import ShortMixedAnchorRead
import ShortMixedAnchorForkRead
import ShortMixedAnchorPriceRead
import ShortMixedProjectionReadout
import ShortMixedForkThermal
import ShortThermalIntegrate
import EnergyDrawThermalLaw
import EnergySpinePhysical
import HeatSharedChild
import SpineTrim
import ShortMixedRetainedSupport
import KSitesMovingGeometry
import PlacementComb
import PlacementStem
import ShortMixedJointFork

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites Heat.Placement
open scoped Classical

noncomputable section

private def Mold (h : ℕ) : Finset (MovingPlacement.N h) :=
  (Finset.univ : Finset (Fin h × Bool)).image (fun p => (Sum.inl (some p.1, p.2) : MovingPlacement.N h))

private theorem mem_Mold {h : ℕ} (z : MovingPlacement.N h) : z ∈ Mold h ↔ MovingPlacement.old z := by
  rcases z with ⟨o, b⟩ | m
  · cases o with
    | none => simp [Mold, MovingPlacement.old]
    | some i => simp [Mold, MovingPlacement.old]
  · simp [Mold, MovingPlacement.old]

private theorem ignores_dep {D : Trial} {h : ℕ} (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (z z' : MovingPlacement.N h → Configuration D.N) (hz : ∀ x ∈ Mold h, z x = z' x) :
    G (old z) = G (old z') := by
  apply hG
  intro o h1 h2
  rcases o with ⟨o, b⟩
  cases o with
  | none => cases b <;> simp at h1 h2
  | some i => exact hz _ ((mem_Mold _).mpr trivial)

private theorem comb_ordered {X : Type} (x y : X) (p : Level) :
    ∀ (B : Observations X) (a : Level), List.Pairwise (· ≤ ·) (a :: (B.map Prod.fst ++ [p])) →
      Deletion.Ordered a (combTree x y p B)
  | [], a, h => by
    simp only [List.map_nil, List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil] at h
    simp [comb_empty, SKSharp.Scalar.scalarPairTree, Deletion.Ordered, Deletion.OrderedForest, twig, h.1]
  | (q, c, e) :: B, a, h => by
    rw [comb_cons]
    have h' := List.pairwise_cons.mp h
    have hq : a ≤ q := h'.1 q (by simp)
    have hB : List.Pairwise (· ≤ ·) (q :: (B.map Prod.fst ++ [p])) := by
      simpa using h'.2
    simp [Deletion.Ordered, Deletion.OrderedForest, twig, hq, comb_ordered x y p B q hB]

private abbrev PastName (h : ℕ) := MovingPlacement.N h

private def pastLabels {h : ℕ} (v : Fin h → Level) : List (PastName h) :=
  (jointPast v).flatMap fun z => [z.2.1, z.2.2]

private theorem mem_pastLabels {h : ℕ} (v : Fin h → Level) (a : PastName h) :
    a ∈ pastLabels v ↔ ∃ i : Fin h, a = Sum.inl (some i, false) ∨ a = Sum.inl (some i, true) := by
  unfold pastLabels jointPast
  simp [List.mem_flatMap, List.mem_ofFn]

private theorem nodup_pastLabels {h : ℕ} (v : Fin h → Level) : (pastLabels v).Nodup := by
  unfold pastLabels jointPast
  refine List.nodup_flatMap.mpr ⟨fun z hz => ?_, ?_⟩
  · rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    simp
  · rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp at h <;>
      exact absurd h (ne_of_lt hik)

private theorem joint_labels {h : ℕ} (y : JointTimes h) :
    (jointTree y).labels =
      ((↑(pastLabels y.1 ++ [(Sum.inl (none, false) : PastName h), Sum.inl (none, true)])) :
        Multiset (PastName h)) := by
  unfold jointTree
  rw [comb_labels, ← Multiset.coe_add]
  rfl

private theorem joint_nodup {h : ℕ} (y : JointTimes h) : (jointTree y).labels.Nodup := by
  rw [joint_labels]
  refine Multiset.coe_nodup.mpr (List.nodup_append.mpr ⟨nodup_pastLabels y.1, by simp, ?_⟩)
  intro a ha b hb
  obtain ⟨i, hi⟩ := (mem_pastLabels y.1 a).mp ha
  simp at hb
  rintro rfl
  rcases hi with rfl | rfl <;> rcases hb with h | h <;> simp at h

private theorem joint_old_mem {h : ℕ} (y : JointTimes h) (z : PastName h) (hz : z ∈ Mold h) :
    z ∈ (jointTree y).labels := by
  rw [joint_labels]
  simp only [Multiset.mem_coe, List.mem_append]
  left
  rw [mem_pastLabels]
  have := (mem_Mold z).mp hz
  rcases z with ⟨o, b⟩ | m
  · cases o with
    | none => exact this.elim
    | some i => exact ⟨i, by cases b <;> simp⟩
  · exact this.elim

private theorem joint_forward {D : Trial} {h : ℕ} (y : JointTimes h)
    (hy : y ∈ jointDomain D h (· ≤ ·)) : (jointTree y).forward 0 := by
  apply Sites.forward
  simp only [jointDomain, Set.mem_ofPred_eq] at hy
  obtain ⟨hpw, -⟩ := hy
  have hlist : (jointPast y.1).map Prod.fst ++ [y.2] = List.ofFn y.1 ++ [y.2] := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  unfold jointTree
  apply comb_ordered
  rw [hlist]
  exact List.pairwise_cons.mpr ⟨fun q _ => zero_le, hpw⟩

section Size
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem size_sq (d : MovingProbe f h) :
    d.size ^ 2 = (jointTree (d.v, d.t)).namedEval (Thermal.trialCompleted x.D f.ht.1)
      x.D.profile.val x.D.s (fun w => (d.G (old w)) ^ 2) := by
  unfold MovingProbe.size jointExpect
  rw [Real.sq_sqrt]
  unfold CompactTree.namedEval
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem old_ne {h : ℕ} (d : MovingProbe f h) : (Mold h).Nonempty := by
  obtain ⟨i, -⟩ := d.last
  exact ⟨Sum.inl (some i, false), (mem_Mold _).mpr trivial⟩

private theorem trim_old_some (d : MovingProbe f h) (T : MovingPlacement.Tree h)
    (hT : ∀ z ∈ Mold h, z ∈ T.labels) :
    ∃ W, T.trimKeep (fun z => z ∈ Mold h) = some W := by
  cases hc : T.trimKeep (fun z => z ∈ Mold h) with
  | some W => exact ⟨W, rfl⟩
  | none =>
    exfalso
    have h0 := trimKeep_none_label_filter _ T hc
    obtain ⟨z, hz⟩ := old_ne d
    rw [Multiset.eq_zero_iff_forall_notMem] at h0
    exact h0 z (by convert Multiset.mem_filter.mpr ⟨hT z hz, hz⟩)

private theorem named_size (d : MovingProbe f h) (U : MovingPlacement.Tree h)
    (hU : MovingPlacement.Regular d U) :
    U.namedEval (Thermal.trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun w => (d.G (old w)) ^ 2) = d.size ^ 2 := by
  rw [size_sq]
  have hfun : (fun z => z ∈ Mold h) = MovingPlacement.old := funext fun z => propext (mem_Mold z)
  have hUM : ∀ z ∈ Mold h, z ∈ U.labels := fun z hz =>
    (hU.exactNames z).mpr (Or.inl ((mem_Mold z).mp hz))
  have hJM : ∀ z ∈ Mold h, z ∈ (jointTree (d.v, d.t)).labels := fun z hz => joint_old_mem _ z hz
  obtain ⟨W, hW⟩ := trim_old_some d U hUM
  have hW' : (jointTree (d.v, d.t)).trimKeep (fun z => z ∈ Mold h) = some W := by
    rw [hfun] at hW ⊢
    rw [← hU.oldChart]
    exact hW
  have hF : ∀ z z' : MovingPlacement.N h → Configuration x.D.N, (∀ y ∈ Mold h, z y = z' y) →
      (d.G (old z)) ^ 2 = (d.G (old z')) ^ 2 := fun z z' hz => by
    rw [ignores_dep d.G d.ignores z z' hz]
  rw [CompactTree.eval_trim _ _ _ (Sites.forward 0 U (Deletion.from_strict hU.ordered)) hU.names hUM hW _ hF,
    CompactTree.eval_trim _ _ _ (joint_forward _ d.chart) (joint_nodup _) hJM hW' _ hF]

end Size

section Anchor
variable {D : Trial} (ht : 0 < D.ρ) {h : ℕ}

private def FG (G : JointTest h D.N) (a : Assignment (Configuration D.N) (Mold h)) : ℝ :=
  G (old (readAssignment a))

private theorem FG_read (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (t : CompactShape (MovingPlacement.N h)) (σ : Outcome (Configuration D.N) t) :
    FG G (readNames (Mold h) t σ) = G (old (readName t σ)) :=
  ignores_dep G hG _ _ fun _ hz => read_mem _ hz

private theorem G_bound (G : JointTest h D.N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖G w‖ ≤ C :=
  ⟨∑ w, ‖G w‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun w => Finset.single_le_sum (f := fun w => ‖G w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)⟩

private def resid (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h)) (q : Level)
    (z : AnchoredOutcome D S) : ℝ :=
  centeredDrawOverlap D q (anchoredSpins D S A z (mark 0 false), anchoredSpins D S A z (mark 0 true)) -
    anchorPredictor D ht q z.1.1

private theorem resid_measurable (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h))
    (q : Level) : Measurable (resid ht S A q) :=
  (anchoredSpins_function_measurable D S A
    (fun w => centeredDrawOverlap D q (w (mark 0 false), w (mark 0 true)))).sub
    ((anchorPredictor_measurable D ht q).comp measurable_fst.fst)

private theorem resid_bound (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h))
    (q : Level) (z : AnchoredOutcome D S) : ‖resid ht S A q z‖ ≤ 4 :=
  (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D q _)
    (anchorPredictor_bound D ht q _)).trans_eq (by norm_num))

private theorem charge_split (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h)) (hS : S.ordered 0)
    (hn : (S.plug (.leaf A)).labels.Nodup)
    (hM : ∀ z ∈ Mold h, z ∈ (S.plug (.leaf A)).labels)
    (hlive : ¬ (S.plug (.leaf A)).shareLeaf (mark 0 false) (mark 0 true)) :
    observedCharge D ht G 0 (S.plug (.leaf A)) =
      (∫ z, G (old (anchoredSpins D S A z)) *
        resid ht S A ((S.plug (.leaf A)).sharedLevel (mark 0 false) (mark 0 true)) z ∂anchoredLaw D ht S) +
      S.anchoredNamed (Thermal.trialCompleted D ht) D.profile.val D.s A (Mold h) (FG G)
        (anchorPredictor D ht ((S.plug (.leaf A)).sharedLevel (mark 0 false) (mark 0 true))) := by
  set q := (S.plug (.leaf A)).sharedLevel (mark 0 false) (mark 0 true) with hq
  have hc : ∀ z ∈ Mold h, @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) z
      (S.plug (.leaf A)).labels = 1 := fun z hz => by
    convert Multiset.count_eq_one_of_mem hn (hM z hz)
  rw [observedCharge_anchored D ht G 0 S hS A hn,
    S.anchoredNamed_sideLaw _ _ _ A (Mold h) (FG G) _ (anchorPredictor_measurable D ht q)
      (anchorPredictor_bound D ht q) hc]
  let _ := anchoredLaw_probability D ht S
  obtain ⟨C, hC0, hC⟩ := G_bound G
  have hGm := anchoredSpins_function_measurable D S A (fun w => G (old w))
  have h1 : Integrable (fun z => G (old (anchoredSpins D S A z)) * resid ht S A q z) (anchoredLaw D ht S) :=
    Integrable.of_bound (hGm.mul (resid_measurable ht S A q)).aestronglyMeasurable (C * 4)
      (.of_forall fun z => (norm_mul _ _).trans_le
        (mul_le_mul (hC _) (resid_bound ht S A q z) (norm_nonneg _) hC0))
  have h2 : Integrable (fun z => anchorPredictor D ht q z.1.1 * G (old (anchoredSpins D S A z)))
      (anchoredLaw D ht S) :=
    Integrable.of_bound (((anchorPredictor_measurable D ht q).comp measurable_fst.fst).mul
      hGm).aestronglyMeasurable (2 * C)
      (.of_forall fun z => (norm_mul _ _).trans_le
        (mul_le_mul (anchorPredictor_bound D ht q _) (hC _) (norm_nonneg _) (by norm_num)))
  have e : ∀ z : AnchoredOutcome D S, FG G (readNames (Mold h) (S.sideSpinShape A) (S.readSideSpin A z)) =
      G (old (anchoredSpins D S A z)) := fun z => FG_read G hG _ _
  simp_rw [e]
  change _ = (∫ z, G (old (anchoredSpins D S A z)) * resid ht S A q z ∂anchoredLaw D ht S) +
    ∫ z, anchorPredictor D ht q z.1.1 * G (old (anchoredSpins D S A z)) ∂anchoredLaw D ht S
  rw [← integral_add h1 h2]
  apply integral_congr_ae (.of_forall fun z => ?_)
  simp only [markedFluctuation, hlive, ite_false, resid, centeredDrawOverlap, atPair, ← hq]
  ring

end Anchor

private theorem abs_cauchy {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B) :
    |∫ ω, f ω * g ω ∂μ| ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hfa : MemLp (fun ω => |f ω|) 2 μ :=
    MemLp.of_bound hf.abs.aestronglyMeasurable A (.of_forall fun ω => by simpa using hA ω)
  have hga : MemLp (fun ω => |g ω|) 2 μ :=
    MemLp.of_bound hg.abs.aestronglyMeasurable B (.of_forall fun ω => by simpa using hB ω)
  have hc := Thermal.nonnegative_Cauchy hfa hga (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ => abs_nonneg _)
  simp only [sq_abs] at hc
  refine (abs_integral_le_integral_abs).trans ?_
  simpa only [abs_mul] using hc

private theorem sq_integral_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {A : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have h := abs_cauchy μ hf measurable_const hA (fun _ => (norm_one (α := ℝ)).le)
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at h
  calc (∫ ω, f ω ∂μ) ^ 2 = |∫ ω, f ω ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ ω, f ω ^ 2 ∂μ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

section Projection
variable {D : Trial} (ht : 0 < D.ρ) {h : ℕ}

private def gfun (G : JointTest h D.N) (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h))
    (ω : Sample D) : ℝ :=
  ∫ v, FG G (readNames (Mold h) (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω, v))) ∂S.trialSideKernel D ω

private theorem readFG_measurable (G : JointTest h D.N) (S : Spine (MovingPlacement.N h))
    (A : Multiset (MovingPlacement.N h)) :
    Measurable (fun y : Sample D × Spine.SideOutcome D.N S =>
      FG G (readNames (Mold h) (S.sideSpinShape A) (S.readPhysicalLeaf D A y))) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  exact (measurable_of_finite (fun v : Outcome (Configuration D.N) (S.sideSpinShape A) =>
    FG G (readNames (Mold h) _ v))).comp (S.readPhysicalLeaf_measurable D A)

private theorem readFG_bound (G : JointTest h D.N) (S : Spine (MovingPlacement.N h))
    (A : Multiset (MovingPlacement.N h)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Sample D × Spine.SideOutcome D.N S,
      ‖FG G (readNames (Mold h) (S.sideSpinShape A) (S.readPhysicalLeaf D A y))‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := G_bound G
  exact ⟨C, hC0, fun _ => hC _⟩

private theorem physical_prob' (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ _

private theorem anchored_to_physical (S : Spine (MovingPlacement.N h)) (hSide : S.sideOrdered)
    (Φ : Sample D × Spine.SideOutcome D.N S → ℝ) (hΦ : Measurable Φ) :
    (∫ z, Φ (Prod.map standardSKMarkedCompression id z) ∂anchoredLaw D ht S) =
      ∫ y, Φ y ∂(physicalLaw D ⊗ₘ S.trialSideKernel D) := by
  let _ := S.trialSideKernel_markov D
  have hp := S.trialSideSpinLaw_compression D ht (S.trialSideKernel D)
    (.of_forall (S.trialSideKernel_completed D ht hSide))
  have hmap : Measurable (Prod.map (standardSKMarkedCompression (n := D.N))
      (id : Spine.SideOutcome D.N S → Spine.SideOutcome D.N S)) :=
    measurable_standardSKMarkedCompression.prodMap measurable_id
  rw [← hp, integral_map hmap.aemeasurable hΦ.aestronglyMeasurable]
  rfl

private theorem projection_eq (G : JointTest h D.N) (S : Spine (MovingPlacement.N h))
    (A : Multiset (MovingPlacement.N h)) (hSide : S.sideOrdered)
    (hc : ∀ z ∈ Mold h, @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) z
      (S.plug (.leaf A)).labels = 1) (q : Level) :
    S.anchoredNamed (Thermal.trialCompleted D ht) D.profile.val D.s A (Mold h) (FG G) (anchorPredictor D ht q) =
      ∫ ω, gfun G S A ω * centeredSelf D q ω ∂physicalLaw D := by
  rw [anchoredNamed_conditionalOverlap D ht q S A (Mold h) (FG G) hc]
  let _ := S.trialSideKernel_markov D
  let _ := physical_prob' D
  obtain ⟨B, hB0, hB⟩ := readFG_bound G S A
  have hcm : Measurable (centeredSelf D q) :=
    (measurable_vectorSelfOverlap _ _ _ _ q).sub_const _
  let Φ (y : Sample D × Spine.SideOutcome D.N S) :=
    FG G (readNames (Mold h) (S.sideSpinShape A) (S.readPhysicalLeaf D A y)) * centeredSelf D q y.1
  have hΦ : Measurable Φ := (readFG_measurable G S A).mul (hcm.comp measurable_fst)
  have hi : Integrable Φ (physicalLaw D ⊗ₘ S.trialSideKernel D) := by
    refine Integrable.of_bound hΦ.aestronglyMeasurable (B * 2) (.of_forall fun y => ?_)
    have hm : ‖centeredSelf D q y.1‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      exact (actualCenteredSelf_abs_le D q y.1).trans (by norm_num)
    exact (norm_mul _ _).trans_le (mul_le_mul (hB y) hm (norm_nonneg _) hB0)
  calc _ = ∫ z, Φ (Prod.map standardSKMarkedCompression id z) ∂anchoredLaw D ht S := rfl
    _ = ∫ y, Φ y ∂(physicalLaw D ⊗ₘ S.trialSideKernel D) := anchored_to_physical ht S hSide Φ hΦ
    _ = _ := by
      rw [Measure.integral_compProd hi]
      simp only [Φ, integral_mul_const]
      rfl

private theorem gfun_measurable (G : JointTest h D.N) (S : Spine (MovingPlacement.N h))
    (A : Multiset (MovingPlacement.N h)) : Measurable (gfun G S A) := by
  let _ := S.trialSideKernel_markov D
  exact (readFG_measurable G S A).stronglyMeasurable.integral_kernel_prod_right'
    (κ := S.trialSideKernel D) |>.measurable

private theorem gfun_bound (G : JointTest h D.N) (S : Spine (MovingPlacement.N h))
    (A : Multiset (MovingPlacement.N h)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ω : Sample D, ‖gfun G S A ω‖ ≤ B := by
  let _ := S.trialSideKernel_markov D
  obtain ⟨B, hB0, hB⟩ := readFG_bound G S A
  refine ⟨B, hB0, fun ω => ?_⟩
  unfold gfun
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := S.trialSideKernel D ω) (.of_forall fun v => hB (ω, v))

private theorem gfun_sq (G : JointTest h D.N) (hG : shortTieIgnores D G) (S : Spine (MovingPlacement.N h))
    (A : Multiset (MovingPlacement.N h)) (hSide : S.sideOrdered) :
    (∫ ω, gfun G S A ω ^ 2 ∂physicalLaw D) ≤
      ∫ z, G (old (anchoredSpins D S A z)) ^ 2 ∂anchoredLaw D ht S := by
  let _ := S.trialSideKernel_markov D
  let _ := physical_prob' D
  let K := S.trialSideKernel D
  obtain ⟨B, hB0, hB⟩ := readFG_bound G S A
  obtain ⟨B', hB'0, hB'⟩ := gfun_bound G S A
  let f (y : Sample D × Spine.SideOutcome D.N S) :=
    FG G (readNames (Mold h) (S.sideSpinShape A) (S.readPhysicalLeaf D A y))
  have hf : Measurable f := readFG_measurable G S A
  have hf2 : Measurable (fun y => f y ^ 2) := hf.pow_const 2
  have hi2 : Integrable (fun y => f y ^ 2) (physicalLaw D ⊗ₘ K) :=
    Integrable.of_bound hf2.aestronglyMeasurable (B ^ 2) (.of_forall fun y => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)
  have hin : Measurable (fun ω => ∫ v, f (ω, v) ^ 2 ∂K ω) :=
    hf2.stronglyMeasurable.integral_kernel_prod_right' (κ := K) |>.measurable
  have hle : ∀ ω, gfun G S A ω ^ 2 ≤ ∫ v, f (ω, v) ^ 2 ∂K ω := fun ω =>
    sq_integral_le (K ω) (hf.comp measurable_prodMk_left) (fun v => hB (ω, v))
  calc (∫ ω, gfun G S A ω ^ 2 ∂physicalLaw D)
      ≤ ∫ ω, (∫ v, f (ω, v) ^ 2 ∂K ω) ∂physicalLaw D := by
        apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) _ (.of_forall hle)
        exact Integrable.of_bound hin.aestronglyMeasurable (B ^ 2) (.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          simpa only [probReal_univ, mul_one, Real.norm_eq_abs, abs_pow] using
            (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := K ω)
              (.of_forall fun v => (show ‖f (ω, v) ^ 2‖ ≤ B ^ 2 by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB (ω, v)) 2))))
    _ = ∫ y, f y ^ 2 ∂(physicalLaw D ⊗ₘ K) := (Measure.integral_compProd hi2).symm
    _ = ∫ z, f (Prod.map standardSKMarkedCompression id z) ^ 2 ∂anchoredLaw D ht S :=
        (anchored_to_physical ht S hSide _ hf2).symm
    _ = _ := by
        apply integral_congr_ae (.of_forall fun z => ?_)
        exact congrArg (· ^ 2) (FG_read G hG _ _)

end Projection

section Residual
variable {D : Trial} (ht : 0 < D.ρ) {h : ℕ}

private def readInd {V : Type} (a v : V) : ℝ :=
  if v = a then 1 else 0

private theorem integrate_finite_read {Ω E V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → E) (read : Ω → V) (hm : Measurable read) (H : E → V → ℝ)
    (hH : ∀ a, Measurable (fun z => H (path z) a)) {K : ℝ} (hK : ∀ z a, ‖H (path z) a‖ ≤ K) :
    (∫ z, H (path z) (read z) ∂μ) =
      ∑ a, ∫ z, H (path z) a * readInd a (read z) ∂μ := by
  classical
  let f (a : V) (z : Ω) := H (path z) a * readInd a (read z)
  have hi (a : V) : Integrable (f a) μ := by
    refine Integrable.of_bound ((hH a).mul (show Measurable (fun z => readInd a (read z)) from Measurable.ite
      (hm (measurableSet_singleton a)) measurable_const measurable_const)).aestronglyMeasurable
      K (.of_forall (fun z => ?_))
    by_cases he : read z = a
    · simpa [f, readInd, he] using hK z a
    · simpa [f, readInd, he] using (norm_nonneg (H (path z) a)).trans (hK z a)
  have he (z : Ω) : H (path z) (read z) = ∑ a, f a z := by
    rw [Finset.sum_eq_single (read z)]
    · simp [f, readInd]
    · intro a _ ha
      simp [f, readInd, ha.symm]
    · simp
  simp_rw [he]
  exact integral_finsetSum _ (fun a _ => hi a)

private theorem forest_labels' (P : CompactForest (MovingPlacement.N h)) :
    forestShapeLabels (forestShapeOf P).1 = forestLabels P := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]

private theorem anchoredNamed_count {T : CompactTree (MovingPlacement.N h)} (hn : T.labels.Nodup)
    (M : Finset (MovingPlacement.N h)) (hM : ∀ x ∈ M, x ∈ T.labels) :
    ∀ z ∈ M, @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) z T.labels = 1 :=
  fun z hz => by convert Multiset.count_eq_one_of_mem hn (hM z hz)

private theorem fork_read_integral (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h))
    (S' : Spine (MovingPlacement.N h)) (q : Level) (P : CompactForest (MovingPlacement.N h))
    (o : MovingPlacement.N h)
    (hA : S.plug (.leaf A) = S'.plug (.fork q P)) (ho : o ∈ A) (hoP : o ∈ forestLabels P)
    (hT : (S.plug (.leaf A)).forward 0) (hn : (S.plug (.leaf A)).labels.Nodup)
    (M : Finset (MovingPlacement.N h)) (hM : ∀ x ∈ M, x ∈ (S.plug (.leaf A)).labels)
    (H : AnisotropicDisorderBrownianSample D.N → Assignment (Configuration D.N) M → ℝ)
    (hH : ∀ a, Measurable[anisotropicBrownianFiltration D.N (q : ℝ).toNNReal] (fun ω => H ω a))
    {K : ℝ} (hK : ∀ ω a, ‖H ω a‖ ≤ K) :
    (∫ v, H v.1.1 (readNames M (S.sideSpinShape A) (S.readSideSpin A v)) ∂anchoredLaw D ht S) =
      ∫ v, H v.1 (readNames M (S'.continuationShape (.fork q P)) (S'.readFork q P v))
        ∂S'.forkLaw (Thermal.trialCompleted D ht) D.profile.val D.s q P := by
  let _ := anchoredLaw_probability D ht S
  let _ := S'.forkLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s q P
  have hHm (a : Assignment (Configuration D.N) M) : Measurable (fun ω => H ω a) :=
    (hH a).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  have hmA : Measurable (fun v : AnchoredOutcome D S => v.1.1) := measurable_fst.fst
  have hmF : Measurable (fun v : Heat.Spine.ForkSample D.N S' P => v.1) := measurable_fst
  have hrA : Measurable (fun v : AnchoredOutcome D S =>
      readNames M (S.sideSpinShape A) (S.readSideSpin A v)) := by
    let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
    exact (measurable_of_finite (readNames M (S.sideSpinShape A) :
      Outcome (Configuration D.N) _ → _)).comp (S.readSideSpin_measurable A)
  have hrF : Measurable (fun v : Heat.Spine.ForkSample D.N S' P =>
      readNames M (S'.continuationShape (.fork q P)) (S'.readFork q P v)) := by
    let _ := outcomeSingleton (S := Configuration D.N) (S'.continuationShape (.fork q P))
    exact (measurable_of_finite (readNames M (S'.continuationShape (.fork q P)) :
      Outcome (Configuration D.N) _ → _)).comp (S'.readFork_measurable q P)
  rw [integrate_finite_read (anchoredLaw D ht S) _ _ hrA H
      (fun a => (hHm a).comp hmA) (fun v a => hK v.1.1 a),
    integrate_finite_read (S'.forkLaw (Thermal.trialCompleted D ht) D.profile.val D.s q P)
      _ _ hrF H (fun a => (hHm a).comp hmF) (fun v a => hK v.1 a)]
  apply Finset.sum_congr rfl
  intro a _
  have hc := anchoredNamed_count hn M hM
  have hc' : ∀ z ∈ M, @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) z
      (S'.plug (.fork q P)).labels = 1 := hA ▸ hc
  have hS : S.omitsOutside o := S.omitsOutside_of_plug_nodup (.leaf A) hn ho
  have e1 := S.anchoredNamed_sideLaw (Thermal.trialCompleted D ht) D.profile.val D.s A M (readInd a)
    (fun ω => H ω a) (hHm a) (fun ω => hK ω a) hc
  have e2 := CompactTree.anchoredNamed_at_fork (Thermal.trialCompleted D ht) D.profile.val D.s
    S' q P o hoP (hA ▸ hT) (hA ▸ hn) M (readInd a) hc' (fun ω => H ω a) (hH a) (fun ω => hK ω a)
  have e3 : (S.plug (.leaf A)).anchoredNamed (Thermal.trialCompleted D ht) D.profile.val D.s o M
      (readInd a) (fun ω => H ω a) =
      S.anchoredNamed (Thermal.trialCompleted D ht) D.profile.val D.s A M (readInd a) (fun ω => H ω a) := by
    rw [CompactTree.anchoredNamed, S.focus_plug o A ho hS, Option.elim_some]
  rw [hA] at e3
  exact e1.symm.trans (e3.symm.trans e2)

private theorem anchorPredictor_adapted' {q p : Level} (hqp : q ≤ p) :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (anchorPredictor D ht q) :=
  ((nativePairRead_measurable D ht q _).comp
    (adapted_anisotropicNativeObservation (Thermal.trialCompleted D ht) D.profile.val q)).mono
    ((anisotropicBrownianFiltration D.N).mono (Real.toNNReal_mono hqp)) le_rfl

private theorem resid_sq (S : Spine (MovingPlacement.N h)) (A : Multiset (MovingPlacement.N h))
    (S' : Spine (MovingPlacement.N h)) (q : Level) (P : CompactForest (MovingPlacement.N h))
    (o : MovingPlacement.N h)
    (hA : S.plug (.leaf A) = S'.plug (.fork q P)) (ho : o ∈ A) (hoP : o ∈ forestLabels P)
    (hT : (S.plug (.leaf A)).forward 0) (hn : (S.plug (.leaf A)).labels.Nodup)
    (hpair : ∀ e, mark 0 e ∈ forestLabels P)
    (hsep : Scalar.separatedAtFork (mark 0 false) (mark 0 true) P) :
    (∫ v, resid ht S A q v ^ 2 ∂anchoredLaw D ht S) = physicalThermalSquare D q := by
  let M : Finset (MovingPlacement.N h) := {mark 0 false, mark 0 true}
  have h0 : mark 0 false ∈ M := by simp [M]
  have h1 : mark 0 true ∈ M := by simp [M]
  have hlab (e : Bool) : mark 0 e ∈ (S.plug (.leaf A)).labels := by
    rw [hA]
    exact S'.mem_plug (.fork q P) (hpair e)
  have hM (x : MovingPlacement.N h) (hx : x ∈ M) : x ∈ (S.plug (.leaf A)).labels := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hlab false
    · exact hlab true
  let H (ω : AnisotropicDisorderBrownianSample D.N) (a : Assignment (Configuration D.N) M) :=
    (centeredDrawOverlap D q (readAssignment a (mark 0 false), readAssignment a (mark 0 true)) -
      anchorPredictor D ht q ω) ^ 2
  have hm (a : Assignment (Configuration D.N) M) :
      Measurable[anisotropicBrownianFiltration D.N (q : ℝ).toNNReal] (fun ω => H ω a) :=
    (measurable_const.sub (anchorPredictor_adapted' ht le_rfl)).pow_const 2
  have hb (ω : AnisotropicDisorderBrownianSample D.N) (a : Assignment (Configuration D.N) M) :
      ‖H ω a‖ ≤ 16 := by
    dsimp only [H]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      ((add_le_add (centeredDrawOverlap_bound D q _) (anchorPredictor_bound D ht q ω)).trans_eq
        (show (2 : ℝ) + 2 = 4 by norm_num))) 2).trans_eq (by norm_num)
  have eq := fork_read_integral ht S A S' q P o hA ho hoP hT hn M hM H hm hb
  have hTF : (S'.plug (.fork q P)).forward 0 := hA ▸ hT
  have hcl := (S'.clockOrdered_plug 0 (.fork q P)).mp hTF
  have hside : S'.sideOrdered := hcl.2.1
  have hchild : P.forward q := hcl.2.2.2
  have hPn : (forestLabels P).Nodup := by
    have h' := hA ▸ hn
    rw [Spine.plug_labels] at h'
    exact (Multiset.nodup_add.mp h').2.1
  have hcount (e : Bool) : @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) (mark 0 e)
      (forestShapeLabels (forestShapeOf P).1) = 1 := by
    rw [forest_labels']
    convert Multiset.count_eq_one_of_mem hPn (hpair e)
  let _ := S'.trialSideKernel_markov D
  have hSquare := S'.forkResidual_square_path D ht hside q P hchild
    (mark 0 false) (mark 0 true) hsep (hcount false) (hcount true) (fun _ => (1 : ℝ))
  have hOne (ω : Path.Point D) : (S'.trialSideKernel D ω).real univ = 1 := by
    have : IsProbabilityMeasure (S'.trialSideKernel D ω) :=
      (S'.trialSideKernel_markov D).isProbabilityMeasure (ω : Sample D)
    exact probReal_univ
  dsimp only at hSquare
  simp only [integral_const, smul_eq_mul, hOne, mul_one, one_mul, Energy.drawThermal_integral_eq] at hSquare
  have hnF : (S'.plug (.fork q P)).labels.Nodup := hA ▸ hn
  have hra (v : AnchoredOutcome D S) {x : MovingPlacement.N h} (hx : x ∈ M) :
      readAssignment (readNames M (S.sideSpinShape A) (S.readSideSpin A v)) x =
        anchoredSpins D S A v x := read_mem _ hx
  have hrf (v : Heat.Spine.ForkSample D.N S' P) {x : MovingPlacement.N h} (hx : x ∈ M)
      (hF : x ∈ forestLabels P) :
      readAssignment (readNames M (S'.continuationShape (.fork q P)) (S'.readFork q P v)) x =
        forestReadName (Configuration D.N) (forestShapeOf P).1 x v.2.2 := by
    rw [read_mem _ hx]
    exact S'.readPhysicalFork_activeName D q P x (by rwa [forest_labels'])
      (by convert Multiset.nodup_iff_count_le_one.mp hnF x)
      (standardSKMarkedCompression (v.1, default), v.2)
  apply Eq.trans ?_ hSquare
  simpa only [H, hra _ h0, hra _ h1, hrf _ h0 (hpair false), hrf _ h1 (hpair true), resid,
    forkResidual, forkPairTest] using eq

end Residual

private theorem stemBefore_of {X : Type} (S : Spine X) (p : Level) (h : ∀ q ∈ stem S, q < p) :
    S.stemBefore p := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    exact ⟨h q (Set.mem_insert _ _), ih fun r hr => h r (Set.mem_insert_of_mem _ hr)⟩

private theorem sep_of_trees {X : Type} (x y : X) (P : CompactForest X)
    (h : ∀ T ∈ P.trees, ¬(x ∈ T.labels ∧ y ∈ T.labels)) : Scalar.separatedAtFork x y P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T ts _ ih =>
    exact ⟨h T (by simp [CompactForest.trees]),
      ih fun T' hT' => h T' (by simp [CompactForest.trees, hT'])⟩

section Fork
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem marker_fork (d : MovingProbe f h) (o : MovingPlacement.N h) (V U : MovingPlacement.Tree h)
    (hG : MovingPlacement.Good d o V U) :
    ∃ (S' : Spine (MovingPlacement.N h)) (P : CompactForest (MovingPlacement.N h)),
      U = S'.plug (.fork (MovingPlacement.level U) P) ∧ o ∈ forestLabels P ∧
      (∀ e, mark 0 e ∈ forestLabels P) ∧ Scalar.separatedAtFork (mark 0 false) (mark 0 true) P := by
  have hR := hG.1
  have hn := hR.names
  have hx : mark 0 false ∈ U.labels := (hR.exactNames _).mpr (Or.inr (Or.inl rfl))
  have hy : mark 0 true ∈ U.labels := (hR.exactNames _).mpr (Or.inr (Or.inr rfl))
  obtain ⟨S', p, P, U', V', hU, hU', hV', hne, hxU, hyV, hlev⟩ :=
    CompactTree.splitPair_fork U hn hx hy hR.live
  have hlevel : MovingPlacement.level U = p := hlev
  have hPn : (forestLabels P).Nodup := by
    have h' := hU ▸ hn
    rw [Spine.plug_labels] at h'
    exact (Multiset.nodup_add.mp h').2.1
  have hmx : mark 0 false ∈ forestLabels P := (CompactForest.label_mem_trees P _).mpr ⟨U', hU', hxU⟩
  have hmy : mark 0 true ∈ forestLabels P := (CompactForest.label_mem_trees P _).mpr ⟨V', hV', hyV⟩
  refine ⟨S', P, hlevel ▸ hU, ?_, fun e => by cases e; exacts [hmx, hmy], ?_⟩
  · by_contra hoP
    have hstrict : Placement.StrictAt 0 U := by
      refine ⟨fun p' cs he => ?_, hR.ordered⟩
      have hm : p' ∈ MovingPlacement.forks U := by
        rw [he]
        simp [MovingPlacement.forks]
      exact (hR.interior p' hm).1
    rw [hU] at hstrict
    obtain ⟨-, hb⟩ := stem_bounds S' hstrict
    have hstem : S'.stemBefore p := stemBefore_of S' p fun q hq => (hb q hq).2
    have hlt := Spine.sharedLevel_cross_lt S' (.fork p P) p hstem (hU ▸ hn) (x := mark 0 false)
      (y := o) hmx hoP (hU ▸ hG.2.1)
    have hle := hG.2.2.1
    rw [hlevel] at hle
    rw [← hU] at hlt
    exact absurd hle (not_le.mpr hlt)
  · apply sep_of_trees
    intro T hT ⟨h1, h2⟩
    exact hne ((CompactForest.unique_label_child hPn hT hU' h1 hxU).symm.trans
      (CompactForest.unique_label_child hPn hT hV' h2 hyV))

end Fork

section Core
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem anchored_focus {D : Trial} (ht : 0 < D.ρ) (T : MovingPlacement.Tree h)
    (o : MovingPlacement.N h) (F : LeafFocus (MovingPlacement.N h)) (hF : T.focus o = some F)
    (M : Finset (MovingPlacement.N h)) (Φ : Assignment (Configuration D.N) M → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) :
    T.anchoredNamed (Thermal.trialCompleted D ht) D.profile.val D.s o M Φ W =
      F.stem.anchoredNamed (Thermal.trialCompleted D ht) D.profile.val D.s F.terminal M Φ W := by
  rw [CompactTree.anchoredNamed, hF, Option.elim_some]

private theorem good_forward (d : MovingProbe f h) {o : MovingPlacement.N h} {V U : MovingPlacement.Tree h}
    (hG : MovingPlacement.Good d o V U) : U.forward 0 :=
  Sites.forward 0 U (Deletion.from_strict hG.1.ordered)

private theorem good_old (d : MovingProbe f h) {o : MovingPlacement.N h} {V U : MovingPlacement.Tree h}
    (hG : MovingPlacement.Good d o V U) : ∀ z ∈ Mold h, z ∈ U.labels := fun z hz =>
  (hG.1.exactNames z).mpr (Or.inl ((mem_Mold z).mp hz))

private theorem anchored_size (d : MovingProbe f h) (U : MovingPlacement.Tree h)
    (hU : MovingPlacement.Regular d U) (F : LeafFocus (MovingPlacement.N h))
    (hF : U = F.stem.plug (.leaf F.terminal)) :
    (∫ z, d.G (old (anchoredSpins x.D F.stem F.terminal z)) ^ 2 ∂anchoredLaw x.D f.ht.1 F.stem) =
      d.size ^ 2 := by
  have hT : (F.stem.plug (.leaf F.terminal)).forward 0 := hF ▸ Sites.forward 0 U (Deletion.from_strict hU.ordered)
  have hS : F.stem.ordered 0 := ((F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp hT).1
  rw [← namedEval_anchored x.D f.ht.1 F.stem hS F.terminal (hF ▸ hU.names) (fun w => d.G (old w) ^ 2),
    ← hF]
  exact named_size d U hU

private theorem projection_common (d : MovingProbe f h) (o : MovingPlacement.N h)
    (V U : MovingPlacement.Tree h) (hG : MovingPlacement.Good d o V U) (q : Level) :
    U.anchoredNamed (Thermal.trialCompleted x.D f.ht.1) x.D.profile.val x.D.s o (Mold h) (FG d.G)
        (anchorPredictor x.D f.ht.1 q) =
      V.anchoredNamed (Thermal.trialCompleted x.D f.ht.1) x.D.profile.val x.D.s o (Mold h) (FG d.G)
        (anchorPredictor x.D f.ht.1 q) :=
  CompactTree.anchoredNamed_onTrim _ _ _ o U V (good_forward d hG) hG.1.names hG.2.1 (Mold h) _ _
    (fun z => MovingPlacement.old z ∨ z = o) (Or.inr rfl)
    (fun z hz => Or.inl ((mem_Mold z).mp hz)) hG.2.2.2

private theorem good_estimate (d : MovingProbe f h) (o : MovingPlacement.N h)
    (V U : MovingPlacement.Tree h) (hG : MovingPlacement.Good d o V U) :
    |MovingPlacement.charge d U -
        V.anchoredNamed (Thermal.trialCompleted x.D f.ht.1) x.D.profile.val x.D.s o (Mold h) (FG d.G)
          (anchorPredictor x.D f.ht.1 (MovingPlacement.level U))| ≤
      d.size * √(physicalThermalSquare x.D (MovingPlacement.level U)) := by
  set D := x.D
  set ht := f.ht.1
  set q := MovingPlacement.level U with hq
  obtain ⟨F, hF, hEq, hoA, hOut⟩ := U.focus_of_nodup o hG.1.names hG.2.1
  have hT : (F.stem.plug (.leaf F.terminal)).forward 0 := hEq ▸ good_forward d hG
  have hS : F.stem.ordered 0 := ((F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp hT).1
  have hn : (F.stem.plug (.leaf F.terminal)).labels.Nodup := hEq ▸ hG.1.names
  have hlive : ¬ (F.stem.plug (.leaf F.terminal)).shareLeaf (mark 0 false) (mark 0 true) :=
    hEq ▸ hG.1.live
  have hsplit := charge_split ht d.G d.ignores F.stem F.terminal hS hn (hEq ▸ good_old d hG) hlive
  have hq' : (F.stem.plug (.leaf F.terminal)).sharedLevel (mark 0 false) (mark 0 true) = q := by
    rw [hq, MovingPlacement.level, hEq]
  rw [hq'] at hsplit
  rw [← projection_common d o V U hG q, anchored_focus ht U o F hF]
  change |observedCharge D ht d.G 0 U - _| ≤ _
  rw [hEq, hsplit, add_sub_cancel_right]
  obtain ⟨S', P, hUP, hoP, hpair, hsep⟩ := marker_fork d o V U hG
  have hA : F.stem.plug (.leaf F.terminal) = S'.plug (.fork q P) := hEq.symm.trans hUP
  have hres := resid_sq ht F.stem F.terminal S' q P o hA hoA hoP hT hn hpair hsep
  have hsize := anchored_size d U hG.1 F hEq
  let _ := anchoredLaw_probability D ht F.stem
  obtain ⟨C, -, hC⟩ := G_bound d.G
  have hc := abs_cauchy (anchoredLaw D ht F.stem)
    (anchoredSpins_function_measurable D F.stem F.terminal (fun w => d.G (old w)))
    (resid_measurable ht F.stem F.terminal q) (fun z => hC _) (resid_bound ht F.stem F.terminal q)
  rw [hsize, hres, Real.sqrt_sq (show 0 ≤ d.size from Real.sqrt_nonneg _)] at hc
  exact hc

private theorem transfer_core (d : MovingProbe f h) (o : MovingPlacement.N h) (V : MovingPlacement.Tree h) :
    ∃ g : Sample x.D → ℝ, MemLp g 2 (physicalLaw x.D) ∧
      (∫ ω, (g ω) ^ 2 ∂physicalLaw x.D) ≤ d.size ^ 2 ∧ ∀ U, MovingPlacement.Good d o V U →
      |MovingPlacement.charge d U -
          (∫ ω, g ω * centeredSelf x.D (MovingPlacement.level U) ω ∂physicalLaw x.D)| ≤
        d.size * Real.sqrt (physicalThermalSquare x.D (MovingPlacement.level U)) := by
  by_cases hex : ∃ U₀, MovingPlacement.Good d o V U₀
  · obtain ⟨U₀, hG₀⟩ := hex
    obtain ⟨F, hF, hEq, -, -⟩ := U₀.focus_of_nodup o hG₀.1.names hG₀.2.1
    have hT : (F.stem.plug (.leaf F.terminal)).forward 0 := hEq ▸ good_forward d hG₀
    have hSide : F.stem.sideOrdered := ((F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp hT).2.1
    have hn : (F.stem.plug (.leaf F.terminal)).labels.Nodup := hEq ▸ hG₀.1.names
    obtain ⟨B, -, hB⟩ := gfun_bound d.G F.stem F.terminal (D := x.D)
    refine ⟨gfun d.G F.stem F.terminal,
      MemLp.of_bound (gfun_measurable d.G F.stem F.terminal).aestronglyMeasurable B (.of_forall hB),
      (gfun_sq f.ht.1 d.G d.ignores F.stem F.terminal hSide).trans (anchored_size d U₀ hG₀.1 F hEq).le,
      fun U hG => ?_⟩
    have e := projection_common d o V U₀ hG₀ (MovingPlacement.level U)
    rw [anchored_focus f.ht.1 U₀ o F hF,
      projection_eq f.ht.1 d.G F.stem F.terminal hSide
        (anchoredNamed_count hn (Mold h) (hEq ▸ good_old d hG₀))] at e
    rw [e]
    exact good_estimate d o V U hG
  · refine ⟨fun _ => 0, MemLp.zero, by simpa using sq_nonneg d.size, fun U hG => (hex ⟨U, hG⟩).elim⟩

end Core

end

public theorem MovingTransfer : SKSharp.MovingPlacement.MovingTransferStatement := by
  intro s
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x f h d hs o V
  exact transfer_core d o V

end SKSharp.Short.Proofs
