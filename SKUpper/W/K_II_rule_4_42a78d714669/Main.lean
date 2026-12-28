module
public import SKUpper.Statements.II.DepartureProjectionParts
public import SKUpper.Statements.II.ReceivingRuleTransferParts

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology

public theorem SKUpper.receivingRuleWholeSlotTransfer_of_deps :
    SKUpper.DepartureProjectionJointTerminalVersionStatement →
      SKUpper.ReceivingRuleWholeSlotTransferStatement := by
  intro hdep
  unfold SKUpper.ReceivingRuleWholeSlotTransferStatement
  intro I J Ω Γ A _ _ _ _ _ R p _ q _ S d Y U V v a hrec hret F hF B b Ay W hproj hU hY c hc
  let P : Measure Ω := R.actual
  let Q : Measure Γ := R.model
  have : IsProbabilityMeasure P := show IsProbabilityMeasure (R.actual : Measure Ω) from inferInstance
  have : IsProbabilityMeasure Q := show IsProbabilityMeasure (R.model : Measure Γ) from inferInstance
  rcases hrec with ⟨hS, hpay, hd, hYmeas, hVmeas, hvmeas, hrec⟩
  rcases hret with ⟨hameas, hUmeas, hret⟩
  rcases hproj with ⟨hWmeas, hWbound, hproj⟩
  let H₁ : I × J → ℝ := fun ij => ∫ x, a ij (R.observe ij x) * Y ij x ∂P
  let H₂ : I × J → ℝ := fun ij => ∫ x, U ij.1 x * W ij.2 (d ij.1) x ∂Q
  have hWbound' : ∀ j t x, |W j t x| ≤ B := hWbound
  have hJoint : Measurable (fun z : (I × J) × Γ =>
      U z.1.1 z.2 * W z.1.2 (d z.1.1) z.2) := by
    fun_prop
  have hH₂meas : StronglyMeasurable H₂ := by
    change StronglyMeasurable (fun ij : I × J => ∫ x, U ij.1 x * W ij.2 (d ij.1) x ∂Q)
    exact hJoint.stronglyMeasurable.integral_prod_right'
  have hH₂bound : ∀ ij, |H₂ ij| ≤ b * B := by
    intro ij
    obtain ⟨x, hx⟩ := (hU ij.1).exists
    have hb : 0 ≤ b := (abs_nonneg (U ij.1 x)).trans hx
    have hB : 0 ≤ B := by
      exact (abs_nonneg (W ij.2 (d ij.1) x)).trans (hWbound' ij.2 (d ij.1) x)
    have hfun : Measurable (fun x : Γ => U ij.1 x * W ij.2 (d ij.1) x) := by
      fun_prop
    have hprod : ∀ᵐ x ∂Q, |U ij.1 x * W ij.2 (d ij.1) x| ≤ b * B := by
      filter_upwards [hU ij.1] with x hx
      rw [abs_mul]
      exact mul_le_mul hx (hWbound' ij.2 (d ij.1) x) (abs_nonneg _) hb
    have hint : Integrable (fun x : Γ => U ij.1 x * W ij.2 (d ij.1) x) Q :=
      (integrable_const (b * B)).mono' hfun.aestronglyMeasurable
        (by simpa [Real.norm_eq_abs] using hprod)
    have hmono : (∫ x, |U ij.1 x * W ij.2 (d ij.1) x| ∂Q) ≤ b * B := by
      calc
        (∫ x, |U ij.1 x * W ij.2 (d ij.1) x| ∂Q) ≤ ∫ _x : Γ, (b * B) ∂Q :=
          integral_mono_ae hint.abs (integrable_const _) hprod
        _ = b * B := by simp
    calc
      |H₂ ij| = |∫ x, U ij.1 x * W ij.2 (d ij.1) x ∂Q| := rfl
      _ ≤ ∫ x, |U ij.1 x * W ij.2 (d ij.1) x| ∂Q := abs_integral_le_integral_abs
      _ ≤ b * B := hmono
  have hprojGood : ∀ᵐ j ∂q,
      (∀ t, W j t =ᵐ[Q] Q[V j | F t]) ∧
        ∀ᵐ x ∂Q, ∀ t, ContinuousWithinAt (fun r => W j r x) (Ici t) t := hproj
  have hgoodPay : ∀ᵐ ij ∂ R.pay, ∀ t, W ij.2 t =ᵐ[Q] Q[V ij.2 | F t] := by
    have hgoodProd : ∀ᵐ ij ∂(p.prod q),
        ∀ t, W ij.2 t =ᵐ[Q] Q[V ij.2 | F t] :=
      (Measure.quasiMeasurePreserving_snd (μ := p) (ν := q)).ae
        (hprojGood.mono fun j hj => hj.1)
    rw [hpay]
    exact ae_restrict_of_ae hgoodProd
  have hsupport : ∀ᵐ ij ∂ R.pay, ij ∈ S := by
    rw [hpay]
    exact ae_restrict_mem hS
  have hpair : ∀ ij, ij ∈ S →
      (∀ t, W ij.2 t =ᵐ[Q] Q[V ij.2 | F t]) → H₁ ij = H₂ ij := by
    intro ij hij hgood
    rcases hrec ij hij with ⟨hdepij, hmap, hYint, hVint, hactualCond, hmodelCond⟩
    rcases hret ij hij with ⟨hfield, hfactor⟩
    have hobsMeas : Measurable (R.observe ij) := by
      convert R.observedMeasurable.comp (measurable_const.prodMk measurable_id) using 1
      ext x
      rfl
    have hrepMeas : Measurable (R.represent ij) := by
      convert R.representedMeasurable.comp (measurable_const.prodMk measurable_id) using 1
      ext x
      rfl
    have hameas' : Measurable (a ij) := by
      have := hameas.comp ((measurable_const (a := ij)).prodMk (measurable_id : Measurable (id : A → A)))
      simpa [Function.comp_def, Function.uncurry] using this
    have hvmeas' : Measurable (v ij) := by
      have := hvmeas.comp ((measurable_const (a := ij)).prodMk (measurable_id : Measurable (id : A → A)))
      simpa [Function.comp_def, Function.uncurry] using this
    have haRepBound : ∀ᵐ x ∂Q, |a ij (R.represent ij x)| ≤ b := by
      filter_upwards [hfactor, hU ij.1] with x hx hu
      rw [hx]
      exact hu
    have haMapBound : ∀ᵐ z ∂(Q.map (R.represent ij)), |a ij z| ≤ b :=
      (ae_map_iff hrepMeas.aemeasurable (measurableSet_le hameas'.abs measurable_const)).mpr haRepBound
    have haObsBound : ∀ᵐ x ∂P, |a ij (R.observe ij x)| ≤ b := by
      rw [← hmap] at haMapBound
      exact ae_of_ae_map hobsMeas.aemeasurable haMapBound
    have hactualMultMeas : AEStronglyMeasurable[R.actualField ij]
        (fun x => a ij (R.observe ij x)) P := hfield.aestronglyMeasurable
    have hprodInt : Integrable (fun x => a ij (R.observe ij x) * Y ij x) P :=
      hYint.bdd_mul (c := b) (hactualMultMeas.mono (R.actualSub ij))
        (by simpa [Real.norm_eq_abs] using haObsBound)
    have hpull := condExp_mul_of_aestronglyMeasurable_left hactualMultMeas hprodInt hYint
    have hactualIntegral :
        (∫ x, a ij (R.observe ij x) * Y ij x ∂P) =
          ∫ x, a ij (R.observe ij x) * v ij (R.observe ij x) ∂P := by
      calc
        (∫ x, a ij (R.observe ij x) * Y ij x ∂P) =
            ∫ x, P[(fun x => a ij (R.observe ij x) * Y ij x) | R.actualField ij] x ∂P := by
              symm
              exact integral_condExp (R.actualSub ij)
        _ = ∫ x, a ij (R.observe ij x) * P[Y ij | R.actualField ij] x ∂P :=
              integral_congr_ae hpull
        _ = ∫ x, a ij (R.observe ij x) * v ij (R.observe ij x) ∂P := by
              apply integral_congr_ae
              filter_upwards [hactualCond] with x hx
              rw [hx]
    have hfA : Measurable (fun z : A => a ij z * v ij z) := by
      exact hameas'.mul hvmeas'
    have hmapIntegral :
        (∫ x, a ij (R.observe ij x) * v ij (R.observe ij x) ∂P) =
          ∫ x, a ij (R.represent ij x) * v ij (R.represent ij x) ∂Q := by
      calc
        (∫ x, a ij (R.observe ij x) * v ij (R.observe ij x) ∂P) =
            ∫ z, a ij z * v ij z ∂(P.map (R.observe ij)) := by
              symm
              exact integral_map hobsMeas.aemeasurable hfA.aestronglyMeasurable
        _ = ∫ z, a ij z * v ij z ∂(Q.map (R.represent ij) : Measure A) := by rw [hmap]
        _ = ∫ x, a ij (R.represent ij x) * v ij (R.represent ij x) ∂Q :=
              integral_map hrepMeas.aemeasurable hfA.aestronglyMeasurable
    have hmodelVersion : W ij.2 (d ij.1) =ᵐ[Q]
        (fun x => v ij (R.represent ij x)) := by
      have h1 := hgood (d ij.1)
      have h2 := hmodelCond
      have h1' : W ij.2 (d ij.1) =ᵐ[Q]
          Q[V ij.2 | R.modelPrefix (d ij.1)] := by
        simpa [hF] using h1
      exact h1'.trans h2
    have hmodelIntegral :
        (∫ x, a ij (R.represent ij x) * v ij (R.represent ij x) ∂Q) = H₂ ij := by
      apply integral_congr_ae
      filter_upwards [hfactor, hmodelVersion] with x ha hv
      rw [ha, hv]
    calc
      H₁ ij = ∫ x, a ij (R.observe ij x) * Y ij x ∂P := rfl
      _ = ∫ x, a ij (R.observe ij x) * v ij (R.observe ij x) ∂P := hactualIntegral
      _ = ∫ x, a ij (R.represent ij x) * v ij (R.represent ij x) ∂Q := hmapIntegral
      _ = H₂ ij := hmodelIntegral
  have hEq : H₁ =ᵐ[R.pay] H₂ := by
    filter_upwards [hsupport, hgoodPay] with ij hij hgood
    exact hpair ij hij hgood
  have hH₂boundPay : ∀ᵐ ij ∂ R.pay, ‖H₂ ij‖ ≤ b * B := by
    exact ae_of_all _ (fun ij => by simpa [Real.norm_eq_abs] using hH₂bound ij)
  have hInt₂ : Integrable (fun ij => c ij * H₂ ij) R.pay :=
    hc.mul_bdd hH₂meas.aestronglyMeasurable hH₂boundPay
  have hH₁meas : AEStronglyMeasurable H₁ R.pay := hH₂meas.aestronglyMeasurable.congr hEq.symm
  have hInt₁ : Integrable (fun ij => c ij * H₁ ij) R.pay := by
    apply hc.mul_bdd (c := b * B) hH₁meas
    filter_upwards [hH₂boundPay, hEq] with ij hbound heq
    simpa [heq] using hbound
  refine ⟨hEq, hInt₁, hInt₂, ?_⟩
  exact integral_congr_ae (hEq.mono fun ij heq => congrArg (c ij * ·) heq)
