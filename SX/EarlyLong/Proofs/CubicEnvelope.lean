module
public import SX.EarlyLong.Statements.Cubic
public import HeatCubicSlotSum
public import SKUpper.Assemblies.III.CrossedReuseBandEstimates

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper SKSharp.Heat.Placement
open scoped Classical BigOperators

private theorem elc17_freeMeas_finite (s : SKSharp.EL.Site) : IsFiniteMeasure (freeMeasure s.D) :=
  ⟨by
    unfold freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩

private theorem elc17_mass_le_one (s : SKSharp.EL.Site) : (freeMeasure s.D).real univ ≤ 1 := by
  unfold freeMeasure
  rw [measureReal_def, QuantitativeFollowup.parisiFreeMeasure_univ, ENNReal.toReal_ofReal]
  · linarith [s.D.floorRange.1]
  · linarith [s.D.floorRange.2]

private theorem elc17_cdf_nonneg (s : SKSharp.EL.Site) (z : SKUpper.Level) : 0 ≤ cdf s.D z :=
  Paper.parisiCDF_nonneg _ _

private theorem elc17_cdf_le_one (s : SKSharp.EL.Site) (z : SKUpper.Level) : cdf s.D z ≤ 1 :=
  Paper.parisiCDF_le_one _ _

private theorem elc17_measurable_cdf (s : SKSharp.EL.Site) :
    Measurable (fun z : SKUpper.Level => cdf s.D z) :=
  (Paper.parisiCDF_monotone s.D.profile.val).measurable.comp measurable_subtype_coe

private theorem elc17_vm_nonneg (s : SKSharp.EL.Site) (z : SKUpper.Level) :
    0 ≤ (varianceMap s.D z : ℝ) :=
  (varianceMap s.D z).property.1

private theorem elc17_vm_le_one (s : SKSharp.EL.Site) (z : SKUpper.Level) :
    (varianceMap s.D z : ℝ) ≤ 1 :=
  (varianceMap s.D z).property.2

private theorem elc17_measurable_vm (s : SKSharp.EL.Site) :
    Measurable (fun z : SKUpper.Level => varianceMap s.D z) := by
  obtain ⟨e, he⟩ := s.clock.2.2.2.1
  have hfun : (fun z : SKUpper.Level => varianceMap s.D z) = fun z => e z :=
    funext fun z => (he z).symm
  rw [hfun]
  exact e.continuous.measurable

private theorem elc17_thirdCont (s : SKSharp.EL.Site) :
    Continuous (fun z : SKUpper.Level => SKSharp.EL.cubeThird s z) :=
  signedCube_continuous s.D s.clock.1.1

private theorem elc17_cubeThird_nonneg (s : SKSharp.EL.Site) (z : SKUpper.Level) :
    0 ≤ SKSharp.EL.cubeThird s z := by
  unfold SKSharp.EL.cubeThird momentPower
  exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

private theorem elc17_cubeRoot_nonneg (s : SKSharp.EL.Site) (z : SKUpper.Level) :
    0 ≤ SKSharp.EL.cubeRoot s z :=
  Real.rpow_nonneg (elc17_cubeThird_nonneg s z) _

private theorem elc17_cubeSingle_nonneg (s : SKSharp.EL.Site) (v : ℝ) (z : SKUpper.Level) :
    0 ≤ SKSharp.EL.cubeSingle s v z := by
  unfold SKSharp.EL.cubeSingle
  split_ifs
  · exact elc17_cubeThird_nonneg s z
  · exact mul_nonneg (add_nonneg (elc17_cdf_nonneg s z) (elc17_vm_nonneg s z))
      (elc17_cubeThird_nonneg s z)

private theorem elc17_cubeSingle_le (s : SKSharp.EL.Site) (v : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : SKUpper.Level, SKSharp.EL.cubeThird s z ≤ C) (z : SKUpper.Level) :
    SKSharp.EL.cubeSingle s v z ≤ 2 * C := by
  unfold SKSharp.EL.cubeSingle
  split_ifs
  · linarith [hC z]
  · have hG : SKSharp.EL.cubeGain s z ≤ 2 := by
      unfold SKSharp.EL.cubeGain
      linarith [elc17_cdf_le_one s z, elc17_vm_le_one s z]
    calc SKSharp.EL.cubeGain s z * SKSharp.EL.cubeThird s z
        ≤ 2 * SKSharp.EL.cubeThird s z := mul_le_mul_of_nonneg_right hG (elc17_cubeThird_nonneg s z)
      _ ≤ 2 * C := by linarith [hC z]

private theorem elc17_measurable_single (s : SKSharp.EL.Site) (v : ℝ) :
    Measurable (fun z : SKUpper.Level => SKSharp.EL.cubeSingle s v z) := by
  have hT : Measurable (fun z : SKUpper.Level => SKSharp.EL.cubeThird s z) :=
    (elc17_thirdCont s).measurable
  have hvm : Measurable (fun z : SKUpper.Level => (varianceMap s.D z : ℝ)) :=
    measurable_subtype_coe.comp (elc17_measurable_vm s)
  have hG : Measurable (fun z : SKUpper.Level => SKSharp.EL.cubeGain s z) :=
    (elc17_measurable_cdf s).add hvm
  unfold SKSharp.EL.cubeSingle
  exact Measurable.ite (measurableSet_le measurable_const (elc17_measurable_cdf s)) hT (hG.mul hT)

private theorem elc17_cubeThird_bound (s : SKSharp.EL.Site) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : SKUpper.Level, SKSharp.EL.cubeThird s z ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := SKUpper.Level)).bddAbove_image
    (elc17_thirdCont s).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z =>
    (hC (Set.mem_image_of_mem _ (Set.mem_univ z))).trans (le_max_left _ _)⟩

private theorem elc17_regular_single (s : SKSharp.EL.Site) (v : ℝ) (u : SKSharp.Heat.ClockLevel) :
    Regular (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u)) := by
  obtain ⟨C, hC0, hC⟩ := elc17_cubeThird_bound s
  refine ⟨?_, 2 * C, by linarith, fun σ => ?_⟩
  · exact (elc17_measurable_single s v).comp (measurable_pi_apply u)
  · rw [Real.norm_eq_abs, abs_of_nonneg (elc17_cubeSingle_nonneg s v _)]
    exact elc17_cubeSingle_le s v hC0 hC _

private theorem elc17_cubeMixed_nonneg (s : SKSharp.EL.Site) (u t : SKSharp.Heat.ClockLevel)
    (σ : Times) : 0 ≤ SKSharp.EL.cubeMixed s u t σ :=
  mul_nonneg (sq_nonneg _) (elc17_cubeRoot_nonneg s _)

private theorem elc17_integral_single_le (s : SKSharp.EL.Site) (v B : ℝ)
    (hB : SKSharp.EL.CubicBudget s v B) :
    ∫ r, SKSharp.EL.cubeSingle s v r ∂freeMeasure s.D ≤ B := by
  have h : (∫ q, |SKSharp.EL.cubeSingle s v q| ∂freeMeasure s.D) ≤ B := hB.third.2
  calc ∫ r, SKSharp.EL.cubeSingle s v r ∂freeMeasure s.D
      = ∫ r, |SKSharp.EL.cubeSingle s v r| ∂freeMeasure s.D :=
        integral_congr_ae (ae_of_all _ fun r => (abs_of_nonneg (elc17_cubeSingle_nonneg s v r)).symm)
    _ ≤ B := h

private theorem elc17_card_le_seven (p : SKUpper.Level) (l : List SKUpper.Level) (hlen : l.length ≤ 6) :
    (SKSharp.EL.cubeSlots p l).card ≤ 7 := by
  unfold SKSharp.EL.cubeSlots
  have h1 := Finset.card_insert_le p l.toFinset
  have h2 := List.toFinset_card_le l
  omega

private theorem elc17_slot_term_le (s : SKSharp.EL.Site) (v B : ℝ) (hB : SKSharp.EL.CubicBudget s v B)
    (p : SKUpper.Level) (l : List SKUpper.Level) (hnd : l.Nodup) (hp : p ∉ l) (hlen : l.length ≤ 6)
    (hv : v ≤ cdf s.D p)
    (hpair : ∀ u ∈ SKSharp.EL.cubeSlots p l, ∀ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
      Regular (SKSharp.EL.cubeMixed s u t) ∧
      integrateSlots (freeMeasure s.D) (SKSharp.EL.cubeMixed s u t) l id ≤ B + SKSharp.EL.cubeThird s p)
    (u : SKUpper.Level) (hu : u ∈ SKSharp.EL.cubeSlots p l) :
    integrateSlots (freeMeasure s.D)
      (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u) +
        ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, SKSharp.EL.cubeMixed s u t σ) l id
      ≤ 7 * (B + SKSharp.EL.cubeThird s p) := by
  have := elc17_freeMeas_finite s
  have hB0 : 0 ≤ B := hB.pos
  have hm3 := elc17_cubeThird_nonneg s p
  have hmass := elc17_mass_le_one s
  have hSingle : integrateSlots (freeMeasure s.D)
      (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u)) l id
      ≤ B + SKSharp.EL.cubeThird s p := by
    rcases Finset.mem_insert.mp hu with h | hul
    · rw [h]
      have h1 := integrateSlots_skip_slot (freeMeasure s.D) l p hp (SKSharp.EL.cubeSingle s v) id
      rw [h1]
      have hpow : (freeMeasure s.D).real univ ^ l.length ≤ 1 := pow_le_one₀ measureReal_nonneg hmass
      have hsp : SKSharp.EL.cubeSingle s v p = SKSharp.EL.cubeThird s p := by
        simp [SKSharp.EL.cubeSingle, hv]
      calc (freeMeasure s.D).real univ ^ l.length * SKSharp.EL.cubeSingle s v (id p)
          ≤ 1 * SKSharp.EL.cubeSingle s v (id p) :=
            mul_le_mul_of_nonneg_right hpow (elc17_cubeSingle_nonneg s v _)
        _ = SKSharp.EL.cubeThird s p := by rw [one_mul]; exact hsp
        _ ≤ B + SKSharp.EL.cubeThird s p := le_add_of_nonneg_left hB0
    · have hul' : u ∈ l := List.mem_toFinset.mp hul
      have h1 := integrateSlots_pay_slot (freeMeasure s.D) hmass l hnd u hul'
        (SKSharp.EL.cubeSingle s v) (fun r => elc17_cubeSingle_nonneg s v r) hB.third.1 id
      refine h1.trans ?_
      have := elc17_integral_single_le s v B hB
      linarith
  have hMixed : integrateSlots (freeMeasure s.D)
      (fun σ : Times => ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
        SKSharp.EL.cubeMixed s u t σ) l id
      ≤ 6 * (B + SKSharp.EL.cubeThird s p) := by
    have hreg : ∀ t ∈ (SKSharp.EL.cubeSlots p l).erase u, Regular (SKSharp.EL.cubeMixed s u t) :=
      fun t ht => (hpair u hu t ht).1
    have e : integrateSlots (freeMeasure s.D)
        (fun σ : Times => ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
          SKSharp.EL.cubeMixed s u t σ) l id
        = ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
          integrateSlots (freeMeasure s.D) (SKSharp.EL.cubeMixed s u t) l id :=
      integrateSlots_finsetSum (freeMeasure s.D) l ((SKSharp.EL.cubeSlots p l).erase u)
        (fun t => SKSharp.EL.cubeMixed s u t) hreg id
    rw [e]
    have hcard : ((SKSharp.EL.cubeSlots p l).erase u).card ≤ 6 := by
      rw [Finset.card_erase_of_mem hu]
      have := elc17_card_le_seven p l hlen
      omega
    calc ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
          integrateSlots (freeMeasure s.D) (SKSharp.EL.cubeMixed s u t) l id
        ≤ ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, (B + SKSharp.EL.cubeThird s p) :=
          Finset.sum_le_sum fun t ht => (hpair u hu t ht).2
      _ = (((SKSharp.EL.cubeSlots p l).erase u).card : ℝ) * (B + SKSharp.EL.cubeThird s p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (B + SKSharp.EL.cubeThird s p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast hcard
  have hadd : integrateSlots (freeMeasure s.D)
      (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u) +
        ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, SKSharp.EL.cubeMixed s u t σ) l id
      = integrateSlots (freeMeasure s.D)
          (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u)) l id
        + integrateSlots (freeMeasure s.D)
          (fun σ : Times => ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
            SKSharp.EL.cubeMixed s u t σ) l id :=
    integrateSlots_add (freeMeasure s.D) l
      (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u))
      (fun σ : Times => ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u,
        SKSharp.EL.cubeMixed s u t σ)
      (elc17_regular_single s v u)
      (regular_finsetSum ((SKSharp.EL.cubeSlots p l).erase u)
        (fun t => SKSharp.EL.cubeMixed s u t) (fun t ht => (hpair u hu t ht).1))
      id
  rw [hadd]
  linarith

public theorem CubicEnvelope : SKSharp.EL.CubicEnvelopeStatement := by
  intro s v B hB p l hnd hp hlen hv hpair
  have := elc17_freeMeas_finite s
  have hS : ∀ u ∈ SKSharp.EL.cubeSlots p l,
      Regular (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u) +
        ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, SKSharp.EL.cubeMixed s u t σ) :=
    fun u hu => (elc17_regular_single s v u).add
      (regular_finsetSum ((SKSharp.EL.cubeSlots p l).erase u)
        (fun t => SKSharp.EL.cubeMixed s u t) (fun t ht => (hpair u hu t ht).1))
  refine ⟨?_, ?_, ?_⟩
  · unfold SKSharp.EL.cubeEnvelope
    exact regular_finsetSum (SKSharp.EL.cubeSlots p l)
      (fun u σ => SKSharp.EL.cubeSingle s v (σ u) +
        ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, SKSharp.EL.cubeMixed s u t σ) hS
  · intro σ
    unfold SKSharp.EL.cubeEnvelope
    exact Finset.sum_nonneg fun u _ =>
      add_nonneg (elc17_cubeSingle_nonneg s v _)
        (Finset.sum_nonneg fun t _ => elc17_cubeMixed_nonneg s u t σ)
  · have hE : integrateSlots (freeMeasure s.D) (SKSharp.EL.cubeEnvelope s v p l) l id
        = ∑ u ∈ SKSharp.EL.cubeSlots p l, integrateSlots (freeMeasure s.D)
          (fun σ : Times => SKSharp.EL.cubeSingle s v (σ u) +
            ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, SKSharp.EL.cubeMixed s u t σ) l id :=
      integrateSlots_finsetSum (freeMeasure s.D) l (SKSharp.EL.cubeSlots p l)
        (fun u σ => SKSharp.EL.cubeSingle s v (σ u) +
          ∑ t ∈ (SKSharp.EL.cubeSlots p l).erase u, SKSharp.EL.cubeMixed s u t σ) hS id
    rw [hE]
    have hcard := elc17_card_le_seven p l hlen
    have hm3 := elc17_cubeThird_nonneg s p
    have hB0 : 0 ≤ B := hB.pos
    have hnn : 0 ≤ 7 * (B + SKSharp.EL.cubeThird s p) := by linarith
    refine (Finset.sum_le_sum fun u hu =>
      elc17_slot_term_le s v B hB p l hnd hp hlen hv hpair u hu).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((SKSharp.EL.cubeSlots p l).card : ℝ) ≤ 7 := by exact_mod_cast hcard
    have := mul_le_mul_of_nonneg_right hc hnn
    linarith
