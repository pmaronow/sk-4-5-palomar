module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter
open SKSharp

private abbrev cubicMeasSet (s : SKSharp.EL.Site) : Set SKUpper.Level :=
  Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport s.D

private noncomputable def cubicMeasH (D : SKUpper.Trial) : SKSharp.JointTest 0 D.N :=
  SKSharp.Heat.Sites.timesOverlap (fun _ => (1:ℝ))
    ((none, false) : SKSharp.JointName 0) ((none, true) : SKSharp.JointName 0)

private lemma cubicMeas_mem_of_ne (q : SKUpper.Level) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    q ∈ Ioo (0:SKUpper.Level) 1 :=
  ⟨lt_of_le_of_ne (show (0:SKUpper.Level) ≤ q from q.2.1) (Ne.symm h0),
    lt_of_le_of_ne (show q ≤ (1:SKUpper.Level) from q.2.2) h1⟩

private lemma cubicMeas_measurable (s : SKSharp.EL.Site) :
    MeasurableSet (cubicMeasSet s) :=
  isOpen_Ioo.measurableSet.inter
    (show IsClosed (SKUpper.freeSupport s.D) from
      MeasureTheory.Measure.isClosed_support).measurableSet

private lemma cubicMeas_ae (s : SKSharp.EL.Site) :
    ∀ᵐ q ∂(SKUpper.freeMeasure s.D), q ∈ cubicMeasSet s := by
  have h0 : SKUpper.freeMeasure s.D {0} = 0 := actualFree_atomless s.clock s.transport 0
  have h1 : SKUpper.freeMeasure s.D {1} = 0 := actualFree_atomless s.clock s.transport 1
  have hsup : (SKUpper.freeMeasure s.D).support ∈ ae (SKUpper.freeMeasure s.D) :=
    MeasureTheory.Measure.support_mem_ae
  have h01 : SKUpper.freeMeasure s.D ({0} ∪ {1}) = 0 := measure_union_null h0 h1
  filter_upwards [hsup, measure_eq_zero_iff_ae_notMem.mp h01] with q hq hq01
  have hq0 : q ≠ 0 := fun h => hq01 (Set.mem_union_left _ (mem_singleton_iff.mpr h))
  have hq1 : q ≠ 1 := fun h => hq01 (Set.mem_union_right _ (mem_singleton_iff.mpr h))
  exact ⟨cubicMeas_mem_of_ne q hq0 hq1, hq⟩

private lemma cubicMeas_aesm (μ : Measure SKUpper.Level) (E : Set SKUpper.Level)
    (f : SKUpper.Level → ℝ) (hE : MeasurableSet E) (hae : ∀ᵐ q ∂μ, q ∈ E)
    (hf : ContinuousOn f E) : AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hf.aestronglyMeasurable hE

private lemma cubicMeas_emptyMem (D : SKUpper.Trial) (rel : SKUpper.Level → SKUpper.Level → Prop)
    (q : SKUpper.Level) (hq : q ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) :
    SKSharp.EL.emptyTimes q ∈ SKSharp.jointDomain D 0 rel := by
  simp only [SKSharp.jointDomain, Set.mem_ofPred_eq, SKSharp.EL.emptyTimes, List.ofFn_zero,
    List.nil_append, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
  exact hq

private lemma cubicMeas_phi (D : SKUpper.Trial) (G : SKSharp.JointTest 0 D.N) :
    Continuous (fun q : SKUpper.Level =>
      ((SKSharp.EL.emptyTimes q, G) : SKSharp.JointTimes 0 × SKSharp.JointTest 0 D.N)) := by
  unfold SKSharp.EL.emptyTimes
  fun_prop

private lemma cubicMeas_maps (D : SKUpper.Trial) (rel : SKUpper.Level → SKUpper.Level → Prop)
    (G : SKSharp.JointTest 0 D.N) :
    MapsTo (fun q : SKUpper.Level =>
      ((SKSharp.EL.emptyTimes q, G) : SKSharp.JointTimes 0 × SKSharp.JointTest 0 D.N))
      (Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
      (SKSharp.jointDomain D 0 rel ×ˢ univ) := by
  intro q hq
  exact Set.mk_mem_prod (cubicMeas_emptyMem D rel q hq) (mem_univ _)

private lemma cubicMeas_R_cont (s : SKSharp.EL.Site)
    (R : SKSharp.JointTimes 0 × SKSharp.JointTest 0 s.D.N → Fin 8 → ℝ)
    (hRc : ContinuousOn R (SKSharp.jointDomain s.D 0 (· ≤ ·) ×ˢ univ)) :
    ContinuousOn (fun q : SKUpper.Level => R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)))
      (cubicMeasSet s) :=
  hRc.comp (cubicMeas_phi s.D (fun _ => (1:ℝ))).continuousOn
    (cubicMeas_maps s.D (· ≤ ·) (fun _ => (1:ℝ)))

private lemma cubicMeas_R_eq (s : SKSharp.EL.Site)
    (R : SKSharp.JointTimes 0 × SKSharp.JointTest 0 s.D.N → Fin 8 → ℝ)
    (hRe : ∀ x ∈ SKSharp.jointDomain s.D 0 (· < ·), ∀ G : SKSharp.JointTest 0 s.D.N,
      R (x, G) = SKSharp.jointTerms s.D s.time.1 s.Q SKSharp.EL.pool 3 x G)
    (q : SKUpper.Level) (hq : q ∈ cubicMeasSet s) :
    R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)) =
      SKSharp.jointTerms s.D s.time.1 s.Q SKSharp.EL.pool 3 (SKSharp.EL.emptyTimes q)
        (fun _ => (1:ℝ)) :=
  hRe (SKSharp.EL.emptyTimes q) (cubicMeas_emptyMem s.D (· < ·) q hq) (fun _ => (1:ℝ))

private lemma cubicMeas_X (s : SKSharp.EL.Site)
    (hX : ContinuousOn (fun z : SKSharp.JointTimes 0 × SKSharp.JointTest 0 s.D.N =>
      SKSharp.jointExpect s.D s.time.1 (SKSharp.jointTree z.1) z.2)
      (SKSharp.jointDomain s.D 0 (· ≤ ·) ×ˢ univ)) :
    ContinuousOn (fun q : SKUpper.Level =>
      SKSharp.jointExpect s.D s.time.1 (SKSharp.jointTree (SKSharp.EL.emptyTimes q))
        (cubicMeasH s.D)) (cubicMeasSet s) := by
  have hc := hX.comp (cubicMeas_phi s.D (cubicMeasH s.D)).continuousOn
    (cubicMeas_maps s.D (· ≤ ·) (cubicMeasH s.D))
  exact hc

private lemma cubicMeas_identity (s : SKSharp.EL.Site) (hSE : SKSharp.StrictExpansionStatement)
    (hcard : (SKSharp.EL.pool).card = 3 + 1) (q : SKUpper.Level)
    (hq : q ∈ cubicMeasSet s) :
    SKSharp.jointExpect s.D s.time.1 (SKSharp.jointTree (SKSharp.EL.emptyTimes q))
        (cubicMeasH s.D)
      = (∑ i : Fin 8, SKSharp.jointTerms s.D s.time.1 s.Q SKSharp.EL.pool 3
          (SKSharp.EL.emptyTimes q) (fun _ => (1:ℝ)) i) + s.rest q := by
  obtain ⟨-, -, -, -, -, -, -, hid, -⟩ :=
    hSE s.D s.m s.hm s.size s.time (SKSharp.WeakClock.of_upper s.clock) s.transport 0 3
      SKSharp.EL.pool (le_refl 3) hcard (SKSharp.EL.emptyTimes q)
      (cubicMeas_emptyMem s.D (· < ·) q hq)
      (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  exact hid

private lemma cubicMeas_rest (s : SKSharp.EL.Site) (hSE : SKSharp.StrictExpansionStatement)
    (hcard : (SKSharp.EL.pool).card = 3 + 1)
    (R : SKSharp.JointTimes 0 × SKSharp.JointTest 0 s.D.N → Fin 8 → ℝ)
    (hRe : ∀ x ∈ SKSharp.jointDomain s.D 0 (· < ·), ∀ G : SKSharp.JointTest 0 s.D.N,
      R (x, G) = SKSharp.jointTerms s.D s.time.1 s.Q SKSharp.EL.pool 3 x G)
    (hRΦ : ContinuousOn (fun q : SKUpper.Level =>
      R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ))) (cubicMeasSet s))
    (hXc : ContinuousOn (fun q : SKUpper.Level =>
      SKSharp.jointExpect s.D s.time.1 (SKSharp.jointTree (SKSharp.EL.emptyTimes q))
        (cubicMeasH s.D)) (cubicMeasSet s)) :
    ContinuousOn s.rest (cubicMeasSet s) := by
  have hSum : ContinuousOn (fun q : SKUpper.Level =>
      ∑ i : Fin 8, R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)) i) (cubicMeasSet s) :=
    continuousOn_finsetSum Finset.univ (fun i _ => (continuousOn_pi.mp hRΦ) i)
  refine ContinuousOn.congr (hXc.sub hSum) ?_
  intro q hq
  have hid := cubicMeas_identity s hSE hcard q hq
  have hsum : ∑ i : Fin 8, R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)) i
      = ∑ i : Fin 8, SKSharp.jointTerms s.D s.time.1 s.Q SKSharp.EL.pool 3
          (SKSharp.EL.emptyTimes q) (fun _ => (1:ℝ)) i :=
    Finset.sum_congr rfl (fun i _ => congrFun (cubicMeas_R_eq s R hRe q hq) i)
  show s.rest q = SKSharp.jointExpect s.D s.time.1 (SKSharp.jointTree (SKSharp.EL.emptyTimes q))
        (cubicMeasH s.D) - ∑ i : Fin 8, R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)) i
  rw [hsum, hid]
  ring

set_option maxHeartbeats 1000000 in
public theorem CubicMeas : SKSharp.EL.CubicMeasStatement := by
  unfold SKSharp.EL.CubicMeasStatement
  intro hE s
  obtain ⟨-, -, -, hSE, hOT⟩ := hE
  have hcard : (SKSharp.EL.pool).card = 3 + 1 := by
    simp [SKSharp.EL.pool]
  obtain ⟨-, hX, R, hRc, hRe⟩ :=
    hOT s.D s.m s.hm s.size s.time (SKSharp.WeakClock.of_upper s.clock) s.transport 0 3
      SKSharp.EL.pool (le_refl 3) hcard
  have hRΦ := cubicMeas_R_cont s R hRc
  have hterm : ContinuousOn (s.term 6) (cubicMeasSet s) := by
    refine ContinuousOn.congr ((continuousOn_pi.mp hRΦ) 6) ?_
    intro q hq
    exact (congrFun (cubicMeas_R_eq s R hRe q hq) 6).symm
  have hXc := cubicMeas_X s hX
  have hrest := cubicMeas_rest s hSE hcard R hRe hRΦ hXc
  exact ⟨cubicMeas_aesm _ _ _ (cubicMeas_measurable s) (cubicMeas_ae s) hterm,
    cubicMeas_aesm _ _ _ (cubicMeas_measurable s) (cubicMeas_ae s) hrest⟩

end SKSharp.EarlyLong.Proofs
