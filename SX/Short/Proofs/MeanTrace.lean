module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private theorem phys_mem_Ioo {p : SKUpper.Level} (hp : p ∈ SKUpper.physicalInterior) :
    p ∈ Ioo (0 : SKUpper.Level) 1 := by
  obtain ⟨h0, h1⟩ := hp
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private theorem aesm_of_carrier {μ : Measure SKUpper.Level} {S : Set SKUpper.Level}
    {f g : SKUpper.Level → ℝ} (hS : MeasurableSet S) (hμ : ∀ᵐ p ∂μ, p ∈ S)
    (hg : ContinuousOn g S) (hfg : ∀ p ∈ S, f p = g p) : AEStronglyMeasurable f μ := by
  have h1 : AEStronglyMeasurable g (μ.restrict S) := hg.aestronglyMeasurable hS
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at h1
  refine h1.congr ?_
  filter_upwards [hμ] with p hp
  exact (hfg p hp).symm

private theorem carrier_meas (D : SKUpper.Trial) :
    MeasurableSet (SKUpper.physicalInterior ∩ SKUpper.freeSupport D) := by
  have h1 : MeasurableSet {q : SKUpper.Level | (0:ℝ) < (q:ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have h2 : MeasurableSet {q : SKUpper.Level | (q:ℝ) < 1} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hPI : MeasurableSet SKUpper.physicalInterior := h1.inter h2
  exact hPI.inter (Measure.isClosed_support (μ := SKUpper.freeMeasure D)).measurableSet

private theorem chart_mem (D : SKUpper.Trial) (rel : SKUpper.Level → SKUpper.Level → Prop)
    {p : SKUpper.Level} (hp : p ∈ SKUpper.physicalInterior ∩ SKUpper.freeSupport D) :
    ((fun _ : Fin 0 => p), p) ∈ SKSharp.jointDomain D 0 rel := by
  obtain ⟨hPI, hFS⟩ := hp
  show (List.ofFn (fun _ : Fin 0 => p) ++ [p]).Pairwise rel ∧
    ∀ q ∈ List.ofFn (fun _ : Fin 0 => p) ++ [p],
      q ∈ Ioo (0 : SKUpper.Level) 1 ∩ SKUpper.freeSupport D
  refine ⟨by simp, ?_⟩
  intro q hq
  simp only [List.ofFn_zero, List.nil_append, List.mem_singleton] at hq
  rw [hq]
  exact ⟨phys_mem_Ioo hPI, hFS⟩

public theorem MeanTrace : SKSharp.Mean.TraceStatement := by
  intro hOT s n x f hB
  obtain ⟨_, _, hae0⟩ := hB
  have hmass : SKUpper.VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hcard : SKSharp.shortTiePool.card = 4 + 1 := by simp [SKSharp.shortTiePool]
  obtain ⟨_, _, R, hRc, hRid⟩ :=
    hOT x.D f.m f.hm f.size f.ht f.hc hmass 0 4 SKSharp.shortTiePool (by norm_num) hcard
  let G0 : SKSharp.JointTest 0 x.D.N := fun _ => 1
  have hC : MeasurableSet (SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D) :=
    carrier_meas x.D
  have hae : ∀ᵐ p ∂x.η₀, p ∈ SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D :=
    hae0.mono fun p hp => hp.1
  have hψ : Continuous (fun p : SKUpper.Level => (((fun _ : Fin 0 => p), p), G0)) :=
    Continuous.prodMk (Continuous.prodMk (continuous_pi fun _ => continuous_id) continuous_id)
      continuous_const
  have hΦc : ContinuousOn (fun p : SKUpper.Level => R (((fun _ : Fin 0 => p), p), G0))
      (SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D) :=
    hRc.comp hψ.continuousOn fun p hp =>
      Set.mk_mem_prod (chart_mem x.D (· ≤ ·) hp) (Set.mem_univ _)
  have hmean : ∀ p ∈ SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D, ∀ i : Fin 8,
      f.meanEntry p i = R (((fun _ : Fin 0 => p), p), G0) i := by
    intro p hp i
    exact (congrFun (hRid _ (chart_mem x.D (· < ·) hp) G0) i).symm
  have hgU : ContinuousOn
      (fun p : SKUpper.Level => -(R (((fun _ : Fin 0 => p), p), G0) (5 : Fin 8)))
      (SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D) :=
    ((continuous_apply (5 : Fin 8)).comp_continuousOn hΦc).neg
  have hMeanU : AEStronglyMeasurable f.meanU x.η₀ :=
    aesm_of_carrier hC hae hgU fun p hp => by
      show -(f.meanEntry p 5) = -(R (((fun _ : Fin 0 => p), p), G0) (5 : Fin 8))
      rw [hmean p hp 5]
  have hEso : Continuous (SKUpper.expectedSelfOverlap x.D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap (n := x.D.N) x.D.profile.val x.D.β
      (SKUpper.oldTime x.D) x.D.s (SKUpper.oldTimeBound x.D)
  have hcoord : ∀ i : Fin 8, ContinuousOn
      (fun p : SKUpper.Level => R (((fun _ : Fin 0 => p), p), G0) i)
      (SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D) :=
    fun i => (continuous_apply i).comp_continuousOn hΦc
  have hsum : ContinuousOn
      (fun p : SKUpper.Level => ∑ i : Fin 8, R (((fun _ : Fin 0 => p), p), G0) i)
      (SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D) :=
    continuousOn_finsetSum (f := fun i p => R (((fun _ : Fin 0 => p), p), G0) i)
      Finset.univ fun i _ => hcoord i
  have hgR : ContinuousOn (fun p : SKUpper.Level =>
      SKUpper.expectedSelfOverlap x.D p - ∑ i : Fin 8, R (((fun _ : Fin 0 => p), p), G0) i)
      (SKUpper.physicalInterior ∩ SKUpper.freeSupport x.D) :=
    hEso.continuousOn.sub hsum
  have hMeanRest : AEStronglyMeasurable f.meanRest x.η₀ :=
    aesm_of_carrier hC hae hgR fun p hp => by
      show SKUpper.expectedSelfOverlap x.D p - ∑ i : Fin 8, f.meanEntry p i =
        SKUpper.expectedSelfOverlap x.D p - ∑ i : Fin 8, R (((fun _ : Fin 0 => p), p), G0) i
      simp only [hmean p hp]
  exact ⟨hMeanU, hMeanRest⟩

end SKSharp.Short.Proofs
