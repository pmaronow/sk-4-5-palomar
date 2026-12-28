module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKUpper SKSharp.Heat.Placement SKSharp.Low

private theorem meanSlots_section_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (F : Z × Times → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : ∀ p, ‖F p‖ ≤ C) (τ : Times) :
    Integrable (fun z => F (z, τ)) μ := by
  have hg : Measurable (fun z : Z => (z, τ)) := measurable_id.prodMk measurable_const
  exact Integrable.of_bound (hF.comp hg).aestronglyMeasurable C (.of_forall fun z => hC (z, τ))

private theorem meanSlots_read_measurable {Z : Type*} [MeasurableSpace Z]
    (ν : Measure SKSharp.Heat.ClockLevel) [IsFiniteMeasure ν] (l : List SKSharp.Heat.ClockLevel)
    (F : Z × Times → ℝ) (hF : Measurable F) :
    Measurable (fun z : Z => integrateSlots ν (fun τ => F (z, τ)) l id) := by
  have hg : Measurable (fun z : Z => (z, (id : Times))) := measurable_id.prodMk measurable_const
  exact (measurable_integrateSlots_family ν l F hF).comp hg

private theorem meanSlots_read_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : Measure SKSharp.Heat.ClockLevel) [IsFiniteMeasure ν]
    (l : List SKSharp.Heat.ClockLevel) (F : Z × Times → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : ∀ p, ‖F p‖ ≤ C) :
    Integrable (fun z : Z => integrateSlots ν (fun τ => F (z, τ)) l id) μ := by
  refine Integrable.of_bound (meanSlots_read_measurable ν l F hF).aestronglyMeasurable
    (ν.real univ ^ l.length * |C|) (.of_forall fun z => ?_)
  exact integrateSlots_norm_le ν l (fun τ => F (z, τ)) (abs_nonneg _)
    (fun τ => (hC (z, τ)).trans (le_abs_self _)) id

set_option maxHeartbeats 400000 in
public theorem MeanSlots : SKSharp.Low.MeanSlotsStatement := by
  intro _ P w c
  refine ⟨c + 5, fun X sq win i j _hij B hs R hR hctrl hmot => ?_⟩
  unfold SKSharp.Low.MeanControl at hctrl
  have : IsFiniteMeasure X.square := sq.finite
  have : IsFiniteMeasure (freeMeasure X.D) := ⟨freeMeasure_univ_lt_top X.D⟩

  have hMreg := (hs.payable R hR).1
  have hMint := (hs.payable R hR).2
  have hRmem := List.mem_of_mem_filter hR
  have hlen : R.freeSlots.length ≤ 4 := by
    have h := (freeSlots_sub hRmem).length_le
    rw [List.length_map, B.arity] at h
    exact h
  have hlen' : (R.freeSlots.length : ℝ) ≤ 4 := by exact_mod_cast hlen
  have hL : 0 ≤ X.L := by
    have h0 := win.cross 0
    have h2 : 0 ≤ 2 * X.L := le_trans measureReal_nonneg h0
    linarith
  have hMnn : ∀ σ, 0 ≤ meanCharge X i j R σ := fun σ =>
    add_nonneg (SKSharp.replicaVariance_nonneg _ _) (SKSharp.replicaVariance_nonneg _ _)

  have memC : B.change X R ∈ ({B.change X R, B.motion X R} : Set ((ℝ × ℝ) → Times → ℝ)) :=
    Set.mem_insert _ _
  have memM : B.motion X R ∈ ({B.change X R, B.motion X R} : Set ((ℝ × ℝ) → Times → ℝ)) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨hFm, KF, hKF⟩ := hs.regular R hR _ memC
  obtain ⟨hGm, KG, hKG⟩ := hs.regular R hR _ memM
  have hFb : ∀ p : (ℝ × ℝ) × Times, ‖Function.uncurry (B.change X R) p‖ ≤ |KF| := fun p => by
    rw [Real.norm_eq_abs]
    exact (hKF p.1 p.2).trans (le_abs_self _)
  have hGb : ∀ p : (ℝ × ℝ) × Times, ‖Function.uncurry (B.motion X R) p‖ ≤ |KG| := fun p => by
    rw [Real.norm_eq_abs]
    exact (hKG p.1 p.2).trans (le_abs_self _)

  have step1 : (∫ z, |B.read X R z| ∂X.square) ≤
      integrateSlots (freeMeasure X.D) (fun τ => ∫ z, |B.change X R z τ| ∂X.square)
        R.freeSlots id :=
    integrateSlots_abs_fubini (ν := freeMeasure X.D) X.square R.freeSlots _ hFm (abs_nonneg _) hFb id

  have step2 : ∀ τ : Times, (∫ z, |B.change X R z τ| ∂X.square) ≤
      (2 ^ c * (11 * X.L)) * meanCharge X i j R τ := by
    intro τ
    have hset : MeasurableSet {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)} :=
      (shiftNear_measurable R.freeSlots meanLo meanHi win.low win.high).preimage
        (show Measurable (fun z : ℝ × ℝ => (z, τ)) from measurable_id.prodMk measurable_const)
    have hind : ∀ z : ℝ × ℝ,
        (if shiftNear R.freeSlots τ (meanLo z) (meanHi z) then meanCharge X i j R τ else 0)
          = Set.indicator {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
              (fun _ => meanCharge X i j R τ) z := by
      intro z
      by_cases h : shiftNear R.freeSlots τ (meanLo z) (meanHi z) <;> simp [h]
    have hIndInt : Integrable (Set.indicator
        {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
        (fun _ => meanCharge X i j R τ)) X.square :=
      (integrable_const _).indicator hset
    have hChg : Integrable (fun z : ℝ × ℝ => |B.change X R z τ|) X.square :=
      (meanSlots_section_integrable X.square (Function.uncurry (B.change X R)) hFm hFb τ).abs
    have hMot : Integrable (fun z : ℝ × ℝ => |B.motion X R z τ|) X.square :=
      (meanSlots_section_integrable X.square (Function.uncurry (B.motion X R)) hGm hGb τ).abs
    have hae : ∀ᵐ z ∂X.square, |B.change X R z τ| ≤
        2 ^ c * (Set.indicator {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
          (fun _ => meanCharge X i j R τ) z + X.L * meanCharge X i j R τ + |B.motion X R z τ|) := by
      filter_upwards [hctrl] with z hz
      rw [← hind z]
      exact hz τ
    have hRHSint : Integrable (fun z : ℝ × ℝ => 2 ^ c * (Set.indicator
        {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
        (fun _ => meanCharge X i j R τ) z + X.L * meanCharge X i j R τ + |B.motion X R z τ|))
        X.square :=
      ((hIndInt.add (integrable_const _)).add hMot).const_mul _
    have hmono := integral_mono_ae hChg hRHSint hae
    have hI1 : Integrable (fun z : ℝ × ℝ =>
        Set.indicator {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
          (fun _ => meanCharge X i j R τ) z + X.L * meanCharge X i j R τ) X.square :=
      hIndInt.add (integrable_const _)
    have eqI : (∫ z : ℝ × ℝ, (Set.indicator {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
          (fun _ => meanCharge X i j R τ) z + X.L * meanCharge X i j R τ + |B.motion X R z τ|)
          ∂X.square)
        = X.square.real {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
            * meanCharge X i j R τ
          + X.square.real univ * (X.L * meanCharge X i j R τ)
          + (∫ z, |B.motion X R z τ| ∂X.square) := by
      rw [integral_add hI1 hMot, integral_add hIndInt (integrable_const _),
        integral_indicator_const _ hset, integral_const, smul_eq_mul, smul_eq_mul]
    rw [integral_const_mul, eqI] at hmono
    have hS := shiftNear_mass X.square R.freeSlots τ meanLo meanHi win.cross
    have hM0 := hMnn τ
    have hA1 : X.square.real {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
        * meanCharge X i j R τ ≤ (2 * X.L * (R.freeSlots.length : ℝ)) * meanCharge X i j R τ :=
      mul_le_mul_of_nonneg_right hS hM0
    have hA2 : (2 * X.L * (R.freeSlots.length : ℝ)) * meanCharge X i j R τ
        ≤ (2 * X.L * 4) * meanCharge X i j R τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen' (by linarith)) hM0
    have hB : X.square.real univ * (X.L * meanCharge X i j R τ) ≤ X.L * meanCharge X i j R τ :=
      mul_le_of_le_one_left (mul_nonneg hL hM0) win.mass
    have hC' := hmot τ
    have key : X.square.real {z : ℝ × ℝ | shiftNear R.freeSlots τ (meanLo z) (meanHi z)}
        * meanCharge X i j R τ + X.square.real univ * (X.L * meanCharge X i j R τ)
        + (∫ z, |B.motion X R z τ| ∂X.square) ≤ 11 * X.L * meanCharge X i j R τ := by
      linarith
    have hpow : (0:ℝ) ≤ 2 ^ c := by positivity
    have := mul_le_mul_of_nonneg_left key hpow
    linarith

  have hG_reg : SKSharp.Heat.Placement.Regular
      (fun τ => (2 ^ c * (11 * X.L)) * meanCharge X i j R τ) :=
    regular_mul (regular_const _) hMreg
  have step3 : integrateSlots (freeMeasure X.D) (fun τ => ∫ z, |B.change X R z τ| ∂X.square)
      R.freeSlots id ≤ integrateSlots (freeMeasure X.D)
        (fun τ => (2 ^ c * (11 * X.L)) * meanCharge X i j R τ) R.freeSlots id :=
    integrateSlots_mono (freeMeasure X.D) R.freeSlots _ _
      (fun τ => integral_nonneg fun z => abs_nonneg _) hG_reg step2 id

  have step4 : integrateSlots (freeMeasure X.D)
      (fun τ => (2 ^ c * (11 * X.L)) * meanCharge X i j R τ) R.freeSlots id
      = (2 ^ c * (11 * X.L)) * integrateSlots (freeMeasure X.D) (meanCharge X i j R)
          R.freeSlots id :=
    integrateSlots_factor (freeMeasure X.D) R.freeSlots (fun _ => 2 ^ c * (11 * X.L))
      (meanCharge X i j R) (fun _ _ _ _ => rfl) id

  have hIn : 0 ≤ integrateSlots (freeMeasure X.D) (meanCharge X i j R) R.freeSlots id :=
    integrateSlots_nonneg _ _ _ hMnn _
  have hd : 0 ≤ defect X.D := by linarith
  have hK : 0 ≤ 2 ^ c * (11 * X.L) := mul_nonneg (by positivity) (by linarith)
  have hfin := mul_le_mul_of_nonneg_left hMint hK
  have chain : (∫ z, |B.read X R z| ∂X.square) ≤ (2 ^ c * (11 * X.L)) * (2 * defect X.D) :=
    step1.trans (step3.trans (step4.le.trans hfin))
  have e1 : (2:ℝ) ^ (c + 5) * X.L * defect X.D = 32 * (2 ^ c * X.L * defect X.D) := by
    rw [pow_add]; ring
  have e2 : (2 ^ c * (11 * X.L)) * (2 * defect X.D) = 22 * (2 ^ c * X.L * defect X.D) := by
    ring
  have hpos : 0 ≤ (2:ℝ) ^ c * X.L * defect X.D :=
    mul_nonneg (mul_nonneg (by positivity) hL) hd

  have hreadInt : Integrable (B.read X R) X.square :=
    meanSlots_read_integrable X.square (freeMeasure X.D) R.freeSlots
      (Function.uncurry (B.change X R)) hFm hFb
  have final : (2 ^ c * (11 * X.L)) * (2 * defect X.D) ≤ (2:ℝ) ^ (c + 5) * X.L * defect X.D := by
    rw [e1, e2]
    linarith only [hpos]
  unfold SKSharp.Low.Bill
  exact ⟨hreadInt, chain.trans final⟩

end SKSharp.Lower.Proofs
