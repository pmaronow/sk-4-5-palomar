module
public import SKUpper.Statements.II.RestartInnovationParts
public import QuantitativePaper.VectorNoiseRestartConditional

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1000000

theorem vectorRestartState_restart_relative {n : ℕ}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (p : Couplings n × ℝ) (x : Field n) {a q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) (w : VectorDisorderBrownianSample n) :
    let Q := ((q : ℝ) - (a : ℝ)).toNNReal
    let R := ((r : ℝ) - (a : ℝ)).toNNReal
    let V := vectorFutureBrownianPath Q w
    let X := vectorRestartState μ β t ht a p x
    X R w = vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
      (Real.sqrt ((1-t)*β^2)) q ((p, X Q w), V) ((r : ℝ) - (q : ℝ)) := by
  intro Q R V X
  let d := vectorMeasureDriftData (n := n) μ β t ht
  let d₀ := vectorRestartDriftData (n := n) μ β t ht a p
  let σ := Real.sqrt ((1-t)*β^2)
  let Y := vectorAdditiveState d₀ σ x 1
  let S : Level := ⟨(q : ℝ) - (a : ℝ), sub_nonneg.mpr haq, by linarith [q.property.2, a.property.1]⟩
  let U := ((r : ℝ) - (q : ℝ)).toNNReal
  have hS : (S : ℝ).toNNReal = Q := rfl
  have hU : (U : ℝ) = (r : ℝ) - (q : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hqr)
  have hqa : (q : ℝ) - (a : ℝ) ≤ (r : ℝ) - (a : ℝ) := sub_le_sub_right (show (q : ℝ) ≤ (r : ℝ) from hqr) _
  have hQ : Q ≤ R := Real.toNNReal_le_toNNReal hqa
  have hR : R ≤ vectorRestartHorizon a := Real.toNNReal_le_toNNReal (sub_le_sub_right r.property.2 _)
  have h1 : vectorRestartHorizon a ≤ 1 := by
    simpa only [vectorRestartHorizon, Real.toNNReal_one] using
      Real.toNNReal_le_toNNReal (show 1 - (a : ℝ) ≤ (1:ℝ) by linarith [a.property.1])
  have hY (u : ℝ≥0) (hu : u ≤ vectorRestartHorizon a) : Y u w = X u w := by
    apply vectorAdditiveState_unique d₀ σ x (vectorRestartHorizon a) w (fun u => Y u w)
      (continuous_vectorAdditiveState d₀ σ x 1 w) _ u hu
    intro v hv
    rw [vectorIntegral_Ioc_eq_interval]
    exact vectorAdditiveState_equation d₀ σ x 1 v (hv.trans h1) w
  have hsum : Q + U = R := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr haq) (sub_nonneg.mpr hqr)]
    congr 1
    ring
  have hUq : U ≤ vectorRestartHorizon q := Real.toNNReal_le_toNNReal (sub_le_sub_right r.property.2 _)
  have hH : vectorRestartHorizon q ≤ vectorRestartHorizon S := by
    apply Real.toNNReal_le_toNNReal
    dsimp only [S]
    linarith [a.property.1]
  have hYr := vectorAdditiveState_restart d₀ σ x S w U (hUq.trans hH)
  rw [hS, hsum] at hYr
  change Y R w = vectorNoiseRestartStatePath d₀ σ S ((w.1, Y Q w), V) U at hYr
  rw [hY R hR, hY Q (hQ.trans hR)] at hYr
  let K := ((w.1, X Q w), V)
  let J := ((p, X Q w), V)
  let f := vectorNoiseRestartStatePath d₀ σ S K
  have hco : ((vectorRestartHorizon q : ℝ≥0) : ℝ) = 1 - (q : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)
  have hDom : (U : ℝ) ∈ Icc (0 : ℝ) (vectorRestartHorizon q : ℝ) := ⟨U.coe_nonneg, hUq⟩
  have hfun : f U = vectorNoiseRestartStatePath d σ q J U := by
    apply vectorNoiseStatePath_unique (vectorTimeShiftDriftData d (q : ℝ).toNNReal) σ
      (vectorRestartHorizon q) J f (continuous_vectorNoiseStatePath _ _ _ _) _ U hDom
    intro y hy
    have hy' : y ∈ Icc (0 : ℝ) (vectorRestartHorizon S : ℝ) := ⟨hy.1, hy.2.trans hH⟩
    have hEq := vectorNoiseStatePath_equation (vectorTimeShiftDriftData d₀ (S : ℝ).toNNReal)
      σ (vectorRestartHorizon S) K y hy'
    refine hEq.trans ?_
    change X Q w + σ • vectorContinuousNoise V y +
        ∫ v in 0..y, d.drift ((a : ℝ).toNNReal + ((S : ℝ).toNNReal + v.toNNReal)) p (f v) =
      X Q w + σ • vectorContinuousNoise V y +
        ∫ v in 0..y, d.drift ((q : ℝ).toNNReal + v.toNNReal) p (f v)
    have hsum' : (a : ℝ).toNNReal + (S : ℝ).toNNReal = (q : ℝ).toNNReal := by
      rw [← Real.toNNReal_add a.property.1 S.property.1]
      congr 1
      dsimp only [S]
      ring
    simp only [← add_assoc, hsum']
  change X R w = vectorNoiseRestartStatePath d σ q J ((r : ℝ) - (q : ℝ))
  rw [← hU]
  exact hYr.trans hfun

theorem condExp_vectorRestartState_later {n : ℕ}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (p : Couplings n × ℝ) (x : Field n) {a q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) {f : Field n → ℝ}
    (hf : Measurable f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    let Q := ((q : ℝ) - (a : ℝ)).toNNReal
    let R := ((r : ℝ) - (a : ℝ)).toNNReal
    let U := ((r : ℝ) - (q : ℝ)).toNNReal
    let X := vectorRestartState μ β t ht a p x
    let P := vectorDisorderBrownianMeasure n
    P[(fun w => f (X R w)) | vectorBrownianFiltration n Q] =ᵐ[P] fun w =>
      ∫ z, f (vectorRestartState μ β t ht q p (X Q w) U z) ∂P := by
  intro Q R U X P
  let d := vectorMeasureDriftData (n := n) μ β t ht
  let σ := Real.sqrt ((1-t)*β^2)
  let F := vectorBrownianFiltration n Q
  let V := vectorFutureBrownianPath (n := n) Q
  let g (z : Field n × VectorWienerPath n) :=
    f (vectorNoiseRestartStatePath d σ q ((p, z.1), z.2) ((r : ℝ) - (q : ℝ)))
  have hg : Measurable g :=
    hf.comp ((measurable_uncurry_vectorNoiseRestartStatePath d σ q).comp
      (measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  have hm : Measurable[F] (X Q) := (stronglyAdapted_vectorRestartState μ β t ht a p x Q).measurable
  have h := @condExp_independent_noise (VectorDisorderBrownianSample n) (Field n)
    (VectorWienerPath n) inferInstance inferInstance F
    Prod.instMeasurableSpace P inferInstance
    ((vectorBrownianFiltration n).le Q) (X Q) hm V
    (measurable_vectorFutureBrownianPath Q) (vectorWienerMeasure n) inferInstance (hasLaw_vectorFutureBrownianPath Q)
    (indep_vectorFutureBrownianPath_filtration Q) g hg B (fun z => hB _)
  have hEq : (fun w => g (X Q w, V w)) = fun w => f (X R w) :=
    funext fun w => congrArg f (vectorRestartState_restart_relative μ β t ht p x haq hqr w).symm
  rw [hEq] at h
  refine h.trans (.of_forall fun w => ?_)
  have hU : (U : ℝ) = (r : ℝ) - (q : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hqr)
  have hUr : U ≤ vectorRestartHorizon q := Real.toNNReal_le_toNNReal (sub_le_sub_right r.property.2 _)
  unfold g
  rw [← hU]
  exact integral_vectorNoiseRestartStatePath_eq_fresh d σ q p (X Q w) U hUr f hf

end SKUpper
