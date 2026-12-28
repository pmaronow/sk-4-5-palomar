module
public import SX.Short.Statements.TiesLaw

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp
open scoped Topology

private lemma measurable_snoc_apply {j : ℕ} (i : Fin (j+1)) :
    Measurable (fun x : JointTimes j => (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact measurable_snd
  | cast k =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply k).comp measurable_fst

private lemma ofFn_snoc_eq {j : ℕ} (x : JointTimes j) :
    List.ofFn (Fin.snoc x.1 x.2 : Fin (j+1) → Level) = List.ofFn x.1 ++ [x.2] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma joint_le_iff {j : ℕ} (T : Set Level) (x : JointTimes j) :
    ((List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧ ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T) ↔
      ((∀ i k : Fin (j+1), i < k →
          (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ≤ (Fin.snoc x.1 x.2 : Fin (j+1) → Level) k) ∧
        ∀ i : Fin (j+1), (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ∈ T) := by
  rw [← ofFn_snoc_eq, List.pairwise_ofFn, List.forall_mem_ofFn_iff]

private lemma measurableSet_joint_le {j : ℕ} (T : Set Level) (hT : MeasurableSet T) :
    MeasurableSet {x : JointTimes j | (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T} := by
  have hset : {x : JointTimes j | (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T} =
      {x : JointTimes j | (∀ i k : Fin (j+1), i < k →
          (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ≤ (Fin.snoc x.1 x.2 : Fin (j+1) → Level) k) ∧
        ∀ i : Fin (j+1), (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ∈ T} := by
    ext x
    exact joint_le_iff T x
  rw [hset, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_snoc_apply i) (measurable_snoc_apply k)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_snoc_apply i hT

private lemma measurableSet_freeOverlap (D : Trial) :
    MeasurableSet (Ioo (0:Level) 1 ∩ freeSupport D) :=
  isOpen_Ioo.measurableSet.inter
    (Measure.isClosed_support (μ := freeMeasure D)).measurableSet

private lemma measurableSet_domain_le (D : Trial) (j : ℕ) :
    MeasurableSet (jointDomain D j (· ≤ ·)) :=
  measurableSet_joint_le (j := j) _ (measurableSet_freeOverlap D)

private lemma strict_subset_le (D : Trial) (j : ℕ) :
    jointDomain D j (· < ·) ⊆ jointDomain D j (· ≤ ·) := by
  intro x hx
  simp only [jointDomain, Set.mem_ofPred_eq] at hx ⊢
  exact ⟨List.Pairwise.imp (fun {_ _} h => le_of_lt h) hx.1, hx.2⟩

public theorem ShortTieIntegrate : SKSharp.ShortTieIntegrateStatement := by
  unfold SKSharp.ShortTieIntegrateStatement
  intro d χ hχ j f Z hf hsub hZc hZeq hbd
  unfold SKSharp.ShortTieBorelInput at hf
  obtain ⟨hfm, K, hK, hae⟩ := hf
  obtain ⟨C, _, hCb⟩ := hbd K hK
  have hSm : MeasurableSet (jointDomain d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest j d.D.N))) :=
    (measurableSet_domain_le d.D j).prod MeasurableSet.univ
  have hbound : ∀ᵐ z ∂χ, ‖Z (f z)‖ ≤ C := by
    filter_upwards [hae] with z hz
    obtain ⟨hdom, hign, hG⟩ := hz
    have h1 : ContinuousWithinAt Z (jointDomain d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest j d.D.N)))
        ((f z).1, (f z).2) :=
      hZc ((f z).1, (f z).2) ⟨hdom, mem_univ _⟩
    have h2 : ContinuousWithinAt (fun y : JointTimes j => (y, (f z).2))
        (jointDomain d.D j (· ≤ ·)) (f z).1 :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have hcontG : ContinuousWithinAt (Z ∘ fun y : JointTimes j => (y, (f z).2))
        (jointDomain d.D j (· ≤ ·)) (f z).1 :=
      ContinuousWithinAt.comp h1 h2 (fun y hy => ⟨hy, mem_univ _⟩)
    have hne : (𝓝[jointDomain d.D j (· < ·)] (f z).1).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hsub hdom)
    have hlim : Tendsto (fun y : JointTimes j => ‖Z (y, (f z).2)‖)
        (𝓝[jointDomain d.D j (· < ·)] (f z).1) (𝓝 ‖Z ((f z).1, (f z).2)‖) :=
      (Tendsto.mono_left hcontG (nhdsWithin_mono _ (strict_subset_le d.D j))).norm
    have hev : ∀ᶠ y in 𝓝[jointDomain d.D j (· < ·)] (f z).1, ‖Z (y, (f z).2)‖ ≤ C := by
      refine eventually_nhdsWithin_of_forall fun y hy => ?_
      rw [hZeq y hy (f z).2 hign, Real.norm_eq_abs]
      exact hCb y hy (f z).2 hG
    exact le_of_tendsto hlim hev
  have hmeas : AEStronglyMeasurable (fun z => Z (f z)) χ := by
    have hmap : ∀ᵐ y ∂(χ.map f),
        y ∈ (jointDomain d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest j d.D.N))) := by
      refine (ae_map_iff (p := fun y => y ∈
        (jointDomain d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest j d.D.N)))) hfm.aemeasurable hSm).2 ?_
      filter_upwards [hae] with z hz
      exact ⟨hz.1, mem_univ _⟩
    have hZS := hZc.aestronglyMeasurable (μ := χ.map f) hSm
    rw [Measure.restrict_eq_self_of_ae_mem hmap] at hZS
    exact hZS.comp_measurable hfm
  exact Integrable.of_bound hmeas C hbound

end SKSharp.Short.Proofs
