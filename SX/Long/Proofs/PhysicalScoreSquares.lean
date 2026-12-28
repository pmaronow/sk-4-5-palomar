module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup

noncomputable section

private theorem finite_free (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

private theorem prob_law (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem wps_measurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hfI : Integrable f (freeMeasure D)) :
    Measurable (weightedPlantedScore D f) := by
  rw [SKSharp.Thermal.weightedPlantedScore_affine D hN hρ hfI]
  exact ((measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D)
    (oldTimeBound D) f hf).const_mul 2).sub_const _

private theorem wps_abs_le (D : Trial) {f : Level → ℝ} (hB : ∀ q, |f q| ≤ 1)
    (z : Sample D) : |weightedPlantedScore D f z| ≤ 4 * (freeMeasure D).real univ := by
  have := finite_free D
  have h := norm_integral_le_of_norm_le_const (μ := freeMeasure D)
    (f := fun q => f q * SKSharp.UpperFlank.rawPlanted D q z) (C := 4)
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hB q) (SKSharp.UpperFlank.rawPlanted_bound D q z)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 4))
  rw [Real.norm_eq_abs] at h
  exact h

private theorem wps_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hfI : Integrable f (freeMeasure D))
    (hB : ∀ q, |f q| ≤ 1) :
    (∫ z, weightedPlantedScore D f z ^ 2 ∂physicalLaw D) ≤
      4 * ∫ q, f q ^ 2 * SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
  have := finite_free D
  have := prob_law D
  have hm : Measurable (SKSharp.Thermal.freeScore D f) :=
    measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D)
      (oldTimeBound D) f hf
  have hGm : Measurable (weightedPlantedScore D f) := wps_measurable D hN hρ hf hfI
  have hV : variance (weightedPlantedScore D f) (physicalLaw D) ≤
      4 * ∫ q, f q ^ 2 * SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
    rw [SKSharp.Thermal.weightedPlantedScore_affine D hN hρ hfI,
      variance_sub_const (hm.const_mul 2).aestronglyMeasurable, variance_const_mul]
    simpa only [show (2:ℝ) ^ 2 = 4 by norm_num] using
      (mul_le_mul_of_nonneg_left
        (SKSharp.Thermal.freeScore_variance D hN hρ hf zero_le_one hB) (by norm_num : (0:ℝ) ≤ 4))
  have hFm : Measurable (fun p : Level × Sample D =>
      f p.1 * SKSharp.UpperFlank.rawPlanted D p.1 p.2) :=
    (hf.comp measurable_fst).mul (SKSharp.UpperFlank.rawPlanted_joint D)
  have hFI : Integrable (fun p : Level × Sample D =>
      f p.1 * SKSharp.UpperFlank.rawPlanted D p.1 p.2) ((freeMeasure D).prod (physicalLaw D)) :=
    Integrable.of_bound hFm.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hB _) (SKSharp.UpperFlank.rawPlanted_bound D _ _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 4))
  have hG0 : ∫ z, weightedPlantedScore D f z ∂physicalLaw D = 0 := by
    have hsw : (∫ z, ∫ q, f q * SKSharp.UpperFlank.rawPlanted D q z ∂freeMeasure D
          ∂physicalLaw D) =
        ∫ q, ∫ z, f q * SKSharp.UpperFlank.rawPlanted D q z ∂physicalLaw D ∂freeMeasure D :=
      (integral_integral_swap (μ := freeMeasure D) (ν := physicalLaw D)
        (f := fun (q : Level) (z : Sample D) => f q * SKSharp.UpperFlank.rawPlanted D q z)
        hFI).symm
    have hcon : (∫ z, weightedPlantedScore D f z ∂physicalLaw D) =
        ∫ z, ∫ q, f q * SKSharp.UpperFlank.rawPlanted D q z ∂freeMeasure D ∂physicalLaw D :=
      rfl
    rw [hcon, hsw]
    simp_rw [integral_const_mul, SKSharp.UpperFlank.rawPlanted_mean D hN hρ, mul_zero]
    simp
  have hsq : (∫ z, weightedPlantedScore D f z ^ 2 ∂physicalLaw D) =
      variance (weightedPlantedScore D f) (physicalLaw D) := by
    rw [variance_eq_integral hGm.aemeasurable, hG0]
    simp
  rw [hsq]
  exact hV

private theorem path_sq_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hfI : Integrable f (freeMeasure D)) :
    (∫ ω : Path.Point D, weightedPlantedScore D f ω ^ 2 ∂Path.law D) =
      ∫ z, weightedPlantedScore D f z ^ 2 ∂physicalLaw D :=
  SKSharp.Thermal.integralCompletion (physicalLaw D)
    (f := fun z : Sample D => weightedPlantedScore D f z ^ 2)
    ((wps_measurable D hN hρ hf hfI).pow_const 2)

private theorem path_sq_int (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hfI : Integrable f (freeMeasure D))
    (hB : ∀ q, |f q| ≤ 1) :
    Integrable (fun ω : Path.Point D => weightedPlantedScore D f ω ^ 2) (Path.law D) := by
  have := finite_free D
  have : IsFiniteMeasure (Path.law D) := by
    unfold Path.law
    infer_instance
  have hcoe : Measurable (fun ω : Path.Point D => (show Sample D from ω)) :=
    fun _ hs => hs.nullMeasurableSet
  have hmeas : Measurable (fun ω : Path.Point D => weightedPlantedScore D f ω ^ 2) :=
    ((wps_measurable D hN hρ hf hfI).pow_const 2).comp hcoe
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((4 * (freeMeasure D).real univ) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (wps_abs_le D hB ω) 2

private theorem piece_sq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {S : Set Level}
    (hS : MeasurableSet S) :
    Integrable (fun ω : Path.Point D =>
        (∫ x in S, Thermal.planted D x ω ∂freeMeasure D) ^ 2) (Path.law D) ∧
      (∫ ω : Path.Point D, (∫ x in S, Thermal.planted D x ω ∂freeMeasure D) ^ 2 ∂Path.law D) ≤
        4 * ∫ q in S, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
  have := finite_free D
  set g : Level → ℝ := S.indicator (fun _ => (1:ℝ)) with hg_def
  have hgm : Measurable g := measurable_const.indicator hS
  have hgb : ∀ q, |g q| ≤ 1 := fun q => by
    by_cases h : q ∈ S <;> simp [g, h]
  have hgI : Integrable g (freeMeasure D) :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hgb q)
  have hpt : ∀ ω : Path.Point D,
      (∫ x in S, Thermal.planted D x ω ∂freeMeasure D) = weightedPlantedScore D g ω := by
    intro ω
    have h1 : (∫ x in S, Thermal.planted D x ω ∂freeMeasure D) =
        ∫ x, S.indicator (fun x => Thermal.planted D x ω) x ∂freeMeasure D :=
      (integral_indicator hS).symm
    have key : ∀ q, S.indicator (fun x => Thermal.planted D x ω) q =
        g q * Thermal.planted D q ω := by
      intro q
      by_cases h : q ∈ S
      · simp [g, h]
      · simp [g, h]
    rw [h1]
    show (∫ x, S.indicator (fun x => Thermal.planted D x ω) x ∂freeMeasure D) =
      ∫ q, g q * Thermal.planted D q ω ∂freeMeasure D
    congr 1
    funext q
    exact key q
  have hsim : (fun ω : Path.Point D =>
      (∫ x in S, Thermal.planted D x ω ∂freeMeasure D) ^ 2) =
      fun ω : Path.Point D => weightedPlantedScore D g ω ^ 2 := by
    funext ω
    rw [hpt ω]
  have hfin : (∫ q, g q ^ 2 * SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D) =
      ∫ q in S, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
    have hi := integral_indicator (μ := freeMeasure D)
      (f := fun q => SKSharp.Thermal.scoreEnergy D q) hS
    rw [← hi]
    congr 1
    funext q
    by_cases h : q ∈ S <;> simp [g, h]
  rw [hsim]
  refine ⟨path_sq_int D hN hρ hgm hgI hgb, ?_⟩
  rw [path_sq_eq D hN hρ hgm hgI]
  exact (wps_sq_le D hN hρ hgm hgI hgb).trans (le_of_eq (by rw [hfin]))

private theorem interior_ae (D : Trial) (hatom : ∀ q, freeMeasure D {q} = 0) :
    ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior := by
  have hsub : ∀ T : Set Level, T.Subsingleton → freeMeasure D T = 0 := by
    intro T hT
    rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · rw [hT.eq_singleton_of_mem ha]
      exact hatom a
  have h0 : freeMeasure D {q : Level | (q : ℝ) ≤ 0} = 0 := by
    apply hsub
    intro x hx y hy
    have hx' : (x : ℝ) ≤ 0 := hx
    have hy' : (y : ℝ) ≤ 0 := hy
    have ex : (x : ℝ) = 0 := le_antisymm hx' x.2.1
    have ey : (y : ℝ) = 0 := le_antisymm hy' y.2.1
    exact Subtype.ext (ex.trans ey.symm)
  have h1 : freeMeasure D {q : Level | 1 ≤ (q : ℝ)} = 0 := by
    apply hsub
    intro x hx y hy
    have hx' : 1 ≤ (x : ℝ) := hx
    have hy' : 1 ≤ (y : ℝ) := hy
    have ex : (x : ℝ) = 1 := le_antisymm x.2.2 hx'
    have ey : (y : ℝ) = 1 := le_antisymm y.2.2 hy'
    exact Subtype.ext (ex.trans ey.symm)
  have hU : freeMeasure D ({q : Level | (q : ℝ) ≤ 0} ∪ {q : Level | 1 ≤ (q : ℝ)}) = 0 :=
    measure_union_null h0 h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hU] with q hq
  have hq0 : ¬ (q : ℝ) ≤ 0 := fun h => hq (Or.inl h)
  have hq1 : ¬ 1 ≤ (q : ℝ) := fun h => hq (Or.inr h)
  show 0 < (q : ℝ) ∧ (q : ℝ) < 1
  exact ⟨not_le.mp hq0, not_le.mp hq1⟩

private theorem energy_integral_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hD : MomentTrial D) (hatom : ∀ q, freeMeasure D {q} = 0)
    (hM : 0 < clockMass D.N D.β D.ρ) :
    (∫ q, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D) ≤
      4 / clockMass D.N D.β D.ρ * (-Real.log D.s) := by
  have := finite_free D
  have hpt : ∀ᵐ q ∂freeMeasure D,
      SKSharp.Thermal.scoreEnergy D q ≤ 4 / clockMass D.N D.β D.ρ * (cdf D q)⁻¹ := by
    filter_upwards [Measure.support_mem_ae (μ := freeMeasure D), interior_ae D hatom] with q hs hi
    have hb := SKSharp.UpperFlank.band_slope_bound D hD hs hi
    have hc := SKSharp.Thermal.cdf_positive D q
    show meanHessianSquare D q / cdf D q ≤ _
    rw [div_eq_mul_inv (meanHessianSquare D q)]
    exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hc.le)
  have hI := SKSharp.Energy.freeCDF_inv_integral D
  have hE := SKSharp.Thermal.scoreEnergy_integrable D hN hρ
  calc (∫ q, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D)
      ≤ ∫ q, 4 / clockMass D.N D.β D.ρ * (cdf D q)⁻¹ ∂freeMeasure D :=
        integral_mono_ae hE (hI.1.const_mul _) hpt
    _ = 4 / clockMass D.N D.β D.ρ * ∫ q, (cdf D q)⁻¹ ∂freeMeasure D :=
        integral_const_mul _ _
    _ ≤ 4 / clockMass D.N D.β D.ρ * (-Real.log D.s) :=
        mul_le_mul_of_nonneg_left hI.2 (div_nonneg (by norm_num) hM.le)

private theorem sum_piece_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {ι : Type} [Fintype ι] (S : ι → Set Level) (hS : ∀ j, MeasurableSet (S j))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j))) :
    (∑ j, ∫ q in S j, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D) ≤
      ∫ q, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
  have := finite_free D
  have he : Integrable (fun q => SKSharp.Thermal.scoreEnergy D q) (freeMeasure D) :=
    SKSharp.Thermal.scoreEnergy_integrable D hN hρ
  have he0 : ∀ q, 0 ≤ SKSharp.Thermal.scoreEnergy D q :=
    fun q => SKSharp.Thermal.scoreEnergy_nonneg D q
  calc (∑ j, ∫ q in S j, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D)
      = ∑ j, ∫ q, (S j).indicator (fun q => SKSharp.Thermal.scoreEnergy D q) q
          ∂freeMeasure D :=
        Finset.sum_congr rfl fun j _ => (integral_indicator (hS j)).symm
    _ = ∫ q, ∑ j, (S j).indicator (fun q => SKSharp.Thermal.scoreEnergy D q) q
          ∂freeMeasure D :=
        (integral_finsetSum _ fun j _ => he.indicator (hS j)).symm
    _ ≤ ∫ q, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
        apply integral_mono (integrable_finsetSum _ fun j _ => he.indicator (hS j)) he
        intro q
        dsimp only
        by_cases hq : ∃ k, q ∈ S k
        · obtain ⟨k, hk⟩ := hq
          rw [Finset.sum_eq_single k]
          · rw [Set.indicator_of_mem hk]
          · intro j _ hjk
            exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hjk) hk) _
          · intro h
            exact absurd (Finset.mem_univ k) h
        · have hq' : ∀ k, q ∉ S k := fun k hk => hq ⟨k, hk⟩
          have h0 : ∑ j, (S j).indicator (fun q => SKSharp.Thermal.scoreEnergy D q) q = 0 :=
            Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hq' j) _
          rw [h0]
          exact he0 q

public theorem PhysicalScoreSquares : SKSharp.Long.PhysicalScoreSquaresStatement := by
  unfold SKSharp.Long.PhysicalScoreSquaresStatement
  intro D i t hB
  have hD : MomentTrial D := hB.moment
  have hN : 2 ≤ D.N := hD.1
  have hρ : 0 < D.ρ := hD.2.2.1
  have hM : 0 < clockMass D.N D.β D.ρ := hB.pos
  unfold SKSharp.Long.Squares
  intro ι _ S hS
  obtain ⟨hmeas, hdisj⟩ := hS
  refine ⟨fun j => (piece_sq D hN hρ (hmeas j)).1, ?_⟩
  calc (∑ j, ∫ ω : Path.Point D,
          (∫ x in S j, Thermal.planted D x ω ∂freeMeasure D) ^ 2 ∂Path.law D)
      ≤ ∑ j, 4 * ∫ q in S j, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D :=
        Finset.sum_le_sum fun j _ => (piece_sq D hN hρ (hmeas j)).2
    _ = 4 * ∑ j, ∫ q in S j, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D := by
        rw [Finset.mul_sum]
    _ ≤ 4 * ∫ q, SKSharp.Thermal.scoreEnergy D q ∂freeMeasure D :=
        mul_le_mul_of_nonneg_left (sum_piece_le D hN hρ S hmeas hdisj) (by norm_num)
    _ ≤ 4 * (4 / clockMass D.N D.β D.ρ * (-Real.log D.s)) :=
        mul_le_mul_of_nonneg_left (energy_integral_le D hN hρ hD hB.atom hM) (by norm_num)
    _ ≤ 4 * (4 / clockMass D.N D.β D.ρ * t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB.logFloor (div_nonneg (by norm_num) hM.le)) (by norm_num)
    _ = 16 * t / clockMass D.N D.β D.ρ := by ring

end

end SKSharp.Long.Proofs
