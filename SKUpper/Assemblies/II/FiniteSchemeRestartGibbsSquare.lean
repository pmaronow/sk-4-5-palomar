module
public import SKUpper.Assemblies.II.FiniteSchemeRestartEventCross

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter QuantitativePaper QuantitativeFollowup FourPapersCommon
open SpinGlass SpinGlass.Targets StochasticCalculus
open scoped NNReal BigOperators

namespace SKUpper

theorem finiteSchemeRestart_cell_spin_square_past {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (i : ℕ) (hi : i ≤ k+1) (v : QuantitativePaper.Configuration n → ℝ)
    (a b : ℝ≥0) (hab : a ≤ b) (ha : s.q i ≤ (q:ℝ)+(a:ℝ))
    (hb : (q:ℝ)+(b:ℝ) < s.q (i+1))
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n a] Z) (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C) :
    let P := vectorDisorderBrownianMeasure n
    let ν := Paper.parisiSchemeMeasure s
    let X := vectorRestartState ν β t ht.le q p x
    let R := finiteSchemeRestartSpinMean s β t q p i v
    let Q (r : ℝ≥0) := projIcc (0:ℝ) 1 zero_le_one ((q:ℝ)+(r:ℝ))
    let M (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) :=
      ∫ σ, v σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q r) (p,X r ω)
    Integrable (fun ω => Z ω * ((M b ω)^2 - (M a ω)^2)) P ∧
    (∫ ω, Z ω * ((M b ω)^2 - (M a ω)^2) ∂P) =
      ∫ ω, (∫ r in Ioc a b, Z ω * (((1-t)*β^2) * ∑ l : Fin n,
        (fderiv ℝ (R r) (X r ω) (EuclideanSpace.single l 1))^2)
        ∂nonnegativeLebesgueMeasure) ∂P := by
  let P := vectorDisorderBrownianMeasure n
  let ν := Paper.parisiSchemeMeasure s
  let X := vectorRestartState ν β t ht.le q p x
  let c : ℝ := (1-t)*β^2
  let T : ℝ := s.q (i+1)-(q:ℝ)
  let d := vectorAdditiveDrift (vectorRestartDriftData ν β t ht.le q p)
    (Real.sqrt c) x (vectorRestartHorizon q)
  let U : VectorParameter n → ℝ := fun y => vectorRecursion s β t p (k+1-i) y.2
  let V : VectorParameter n → ℝ := fun y => vectorBackwardMean s β t v (i+1) (p,y.2)
  let Q (r : ℝ≥0) := projIcc (0:ℝ) 1 zero_le_one ((q:ℝ)+(r:ℝ))
  let M (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) :=
    ∫ σ, v σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q r) (p,X r ω)
  let R := finiteSchemeRestartSpinMean s β t q p i v
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t v (i+1)
  let data : VectorJointResponseTestData U V :=
    ((vectorRecursionJointResponseData s β t (k+1-i) hG).fieldData p).fixedParameter
  have hc : 0 < c := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ)
  have hbT : (b:ℝ) < T := by dsimp only [T]; linarith
  have hIto : VectorItoCharacteristics X d (Real.sqrt c) :=
    vectorItoCharacteristics_vectorRestartState ν β t ht.le q p x
  have h := native_jointResponse_square_interval_past data (m := s.m i) hIto
    (Real.sq_sqrt hc.le) hc a b hab hbT Z hZ C hC
  have hValue (r : ℝ≥0) (har : a ≤ r) (hrb : r ≤ b) (ω : VectorDisorderBrownianSample n) :
      vectorJointResponse U V (c*(T-r)) (s.m i) (ω.1,X r ω) = M r ω := by
    have hqr : (q:ℝ)+(r:ℝ) ∈ Icc (s.q i) (s.q (i+1)) :=
      ⟨ha.trans (add_le_add (le_refl _) (show (a:ℝ) ≤ r from har)),
        (add_le_add (le_refl _) (show (r:ℝ) ≤ b from hrb)).trans hb.le⟩
    have hQ : (Q r:ℝ) = (q:ℝ)+(r:ℝ) := congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨add_nonneg q.property.1 r.coe_nonneg,hqr.2.trans (s.q_le_one (by omega))⟩)
    have hCell : (Q r:ℝ) ∈ Icc (s.q i) (s.q (i+1)) := hQ.symm ▸ hqr
    have hh := scheme_endpointMean_eq_openCellResponse hn s β t hβ ht (Q r) p (X r ω) v i hi hCell
    rw [hQ] at hh
    change vectorStepResponse (c*(T-r)) (s.m i) _ _ (X r ω) = M r ω
    rw [show T-(r:ℝ) = s.q (i+1)-((q:ℝ)+(r:ℝ)) by dsimp only [T]; ring]
    exact hh.symm
  simp_rw [hValue b hab le_rfl,hValue a le_rfl hab] at h
  change Integrable (fun ω => Z ω * ((M b ω)^2 - (M a ω)^2)) P ∧ _
  refine ⟨h.1, h.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr₁ : (a:ℝ) < r := hr.1
  have hr₂ : (r:ℝ) ≤ b := hr.2
  have hrCell : (q:ℝ)+(r:ℝ) ∈ Ioo (s.q i) (s.q (i+1)) := ⟨by linarith, by linarith⟩
  have hd : d r ω = c • (s.m i • gradient
      (vectorColeHopfStep (c*(T-r)) (s.m i) (fun y => U (ω.1,y))) (X r ω)) := by
    rw [show T-(r:ℝ) = s.q (i+1)-((q:ℝ)+(r:ℝ)) by dsimp only [T]; ring]
    exact finiteSchemeRestart_cell_drift hn s β t hβ ht q p x i hi r hrCell ω
  rw [native_jointResponse_square_source_drift_cancellation U V (s.m i) c T X d r ω hd]
  rfl

end SKUpper
