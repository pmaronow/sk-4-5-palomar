module
public import SX.EarlyLong.Statements.Seed

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper
open UpperFlank Heat Heat.Sites Heat.MarkedNames Cavity

private theorem probe_continuous (N : ℕ) :
    Continuous (fun q : Level =>
      ((SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)) :
        SKSharp.JointTimes 0 × SKSharp.JointTest 0 N)) := by
  refine Continuous.prodMk ?_ continuous_const
  exact Continuous.prodMk continuous_const continuous_id

private theorem single_mem_domain (D : Trial) (rel : Level → Level → Prop) (q : Level)
    (hq : q ∈ physicalInterior ∩ freeSupport D) :
    SKSharp.EL.emptyTimes q ∈ SKSharp.jointDomain D 0 rel := by
  change List.Pairwise rel [q] ∧
    ∀ p ∈ ([q] : List Level), p ∈ Ioo (0:Level) 1 ∩ freeSupport D
  refine ⟨List.pairwise_singleton rel q, ?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨⟨hq.1.1, hq.1.2⟩, hq.2⟩

private theorem range_card : (Finset.range 4).card = 3 + 1 := by
  rw [Finset.card_range]

public theorem SeedTrace : SKSharp.EL.SeedTraceStatement := by
  intro ordered s η hη i
  obtain ⟨-, -, R, hRc, hRag⟩ :=
    ordered s.D s.m s.hm s.size s.time (WeakClock.of_upper s.clock) s.transport 0 3
      (Finset.range 4) (by norm_num) range_card
  have hpI : MeasurableSet (physicalInterior : Set Level) :=
    measurable_subtype_coe measurableSet_Ioo
  have hs : MeasurableSet (freeSupport s.D) := Measure.isClosed_support.measurableSet
  have hU : MeasurableSet (physicalInterior ∩ freeSupport s.D) := hpI.inter hs
  have hae : ∀ᵐ q ∂η, q ∈ physicalInterior ∩ freeSupport s.D := by
    have h1 : ∀ᵐ q ∂η, q ∈ physicalInterior :=
      ae_mono hη (ae_restrict_mem hpI)
    have h2 : ∀ᵐ q ∂η, q ∈ freeSupport s.D :=
      ae_mono (hη.trans Measure.restrict_le_self)
        (Measure.support_mem_ae (μ := freeMeasure s.D))
    filter_upwards [h1, h2] with q h1q h2q
    exact ⟨h1q, h2q⟩
  have hcomp : ContinuousOn
      (fun q : Level => R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)))
      (physicalInterior ∩ freeSupport s.D) := by
    have hmaps : MapsTo
        (fun q : Level => ((SKSharp.EL.emptyTimes q, fun _ => (1:ℝ)) :
          SKSharp.JointTimes 0 × SKSharp.JointTest 0 s.D.N))
        (physicalInterior ∩ freeSupport s.D)
        (SKSharp.jointDomain s.D 0 (· ≤ ·) ×ˢ univ) :=
      fun q hq => Set.mk_mem_prod (single_mem_domain s.D _ q hq) (mem_univ _)
    exact hRc.comp (probe_continuous s.D.N).continuousOn hmaps
  have hcont : ContinuousOn (s.term i) (physicalInterior ∩ freeSupport s.D) := by
    have hcomp_i : ContinuousOn
        (fun q : Level => (R (SKSharp.EL.emptyTimes q, fun _ => (1:ℝ))) i)
        (physicalInterior ∩ freeSupport s.D) :=
      (continuous_apply i).comp_continuousOn hcomp
    refine hcomp_i.congr (fun q hq => ?_)
    have hstrict := hRag (SKSharp.EL.emptyTimes q)
      (single_mem_domain s.D (· < ·) q hq) (fun _ => (1:ℝ))
    exact (congrFun hstrict i).symm
  have hηU : η = η.restrict (physicalInterior ∩ freeSupport s.D) :=
    (Measure.restrict_eq_self_of_ae_mem hae).symm
  rw [hηU]
  exact hcont.aestronglyMeasurable hU

end SKSharp.EarlyLong.Proofs
