module
public import SX.EarlyLong.Statements.Pairing
import MovingResidual

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper

noncomputable section

private lemma fresh_joint (s : SKSharp.EL.Site) (b : Bool) :
    Measurable (Function.uncurry fun (y : Level) (ω : Path.Point s.D) =>
      SKSharp.longFreshObservation s.D b y ω) := by
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have ht : 0 < s.D.ρ := s.time.1
  cases b
  · exact SKSharp.Moving.fluctuation_meas hN ht
  · exact SKSharp.Moving.xi_meas hN ht

private def fresh (D : Trial) (P : SKSharp.LongList → Path.Point D → ℝ) (b : Bool)
    (w : SKSharp.LongList) (y : Level) : ℝ :=
  ∫ ω, P w ω * SKSharp.longFreshObservation D b y ω ∂Path.law D

private lemma integral_pair_meas {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (P : SKSharp.LongList → Ω → ℝ) (G : Level → Ω → ℝ)
    (hP : Measurable (Function.uncurry P)) (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry fun (w : SKSharp.LongList) (y : Level) =>
      ∫ ω, P w ω * G y ω ∂μ) := by
  have h1 : Measurable (fun u : (SKSharp.LongList × Level) × Ω => P u.1.1 u.2) :=
    hP.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun u : (SKSharp.LongList × Level) × Ω => G u.1.2 u.2) :=
    hG.comp (measurable_fst.snd.prodMk measurable_snd)
  have hF : Measurable (fun u : (SKSharp.LongList × Level) × Ω => P u.1.1 u.2 * G u.1.2 u.2) :=
    h1.mul h2
  have hS := hF.stronglyMeasurable.integral_prod_right' (ν := μ)
  exact hS.measurable

private lemma fresh_meas (s : SKSharp.EL.Site) (P : SKSharp.LongList → Path.Point s.D → ℝ)
    (hP : Measurable (Function.uncurry P)) (b : Bool) :
    Measurable (Function.uncurry (fresh s.D P b)) :=
  integral_pair_meas (Path.law s.D) P (SKSharp.longFreshObservation s.D b) hP
    (fresh_joint s b)

private def tailVal (D : Trial) (P : SKSharp.LongList → Path.Point D → ℝ) (b : Bool)
    (l : Level → Level) (ν : Measure Level) (w : SKSharp.LongList) : ℝ :=
  ∫ y in Icc (l w.2) 1, fresh D P b w y ∂ν

public theorem PairingVersion : SKSharp.EL.PairingVersionStatement := by
  unfold SKSharp.EL.PairingVersionStatement
  intro s η _ t b d h
  unfold SKSharp.EL.Pairing at h
  obtain ⟨⟨P, hP⟩, hall⟩ := h
  have hPv := hP
  obtain ⟨hPm, _, hPae⟩ := hP
  have : IsFiniteMeasure (freeMeasure s.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite s.D.profile.val s.D.s
  have hdiag : Measurable (fun p : Level => (p, p)) := measurable_id.prodMk measurable_id
  have hH : Measurable (Function.uncurry (fresh s.D P b)) := fresh_meas s P hPm b
  have hI : Integrable (Function.uncurry (fresh s.D P b))
      ((η.map fun p => (p, p)).prod (freeMeasure s.D)) :=
    (hall P hPv b (fun _ => 1) (fun _ => 1) measurable_const measurable_const).1
  have hprod : (η.map fun p => (p, p)).prod (freeMeasure s.D)
      = (η.prod (freeMeasure s.D)).map (Prod.map (fun p : Level => (p, p)) id) := by
    rw [← Measure.map_prod_map η (freeMeasure s.D) hdiag measurable_id, Measure.map_id]
  have hGi : Integrable (Function.uncurry fun (p z : Level) => fresh s.D P b (p, p) z)
      (η.prod (freeMeasure s.D)) := by
    rw [hprod] at hI
    exact hI.comp_measurable (hdiag.prodMap measurable_id)
  have hGm : Measurable (Function.uncurry fun (p z : Level) => fresh s.D P b (p, p) z) :=
    hH.comp ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)
  refine ⟨fun p z => fresh s.D P b (p, p) z, ?_, ?_⟩
  · unfold SKSharp.EL.TailPrice
    refine ⟨hGm, hGi, ?_⟩
    intro l hl
    unfold SKSharp.EL.Paid
    have hJi : Integrable (fun w => tailVal s.D P b l (freeMeasure s.D) w)
        (η.map fun p => (p, p)) :=
      (hall P hPv b (fun w => l w.2) (fun _ => 1) (hl.comp measurable_snd)
        measurable_const).2.1
    have hc : ∫ w, |tailVal s.D P b l (freeMeasure s.D) w| ∂(η.map fun p => (p, p)) ≤ d :=
      (hall P hPv b (fun w => l w.2) (fun _ => 1) (hl.comp measurable_snd)
        measurable_const).2.2
    refine ⟨?_, ?_⟩
    · exact hJi.comp_measurable hdiag
    · refine le_trans (le_of_eq ?_) hc
      exact (integral_map hdiag.aemeasurable hJi.abs.aestronglyMeasurable).symm
  · have hae := ae_of_ae_map hdiag.aemeasurable hPae
    filter_upwards [hae] with p hp z
    show fresh s.D P b (p, p) z = SKSharp.EL.pathPair s t b p z
    unfold fresh SKSharp.EL.pathPair
    refine integral_congr_ae ?_
    filter_upwards [hp] with ω hω
    rw [SKSharp.EL.projected, hω]

end

end SKSharp.EarlyLong.Proofs
