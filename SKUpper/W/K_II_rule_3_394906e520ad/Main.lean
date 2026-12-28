module
public import SKUpper.Statements.II.ReceivingRuleTransferParts

@[expose] public section
noncomputable section

open MeasureTheory

namespace SKUpper

public theorem receivingRuleFixedTerminalTransfer_of_deps :
    ReceivingRuleFixedTerminalTransferStatement := by
  intro I Ω Γ A mI mΩ mΓ mA R S Y Z W v w B b hRecv hOutside hYbound c hc
  let P : Measure Ω := R.actual
  let Q : Measure Γ := R.model
  let H₁ : I → ℝ := fun i => ∫ x, w i (R.observe i x) * Y i x ∂P
  let H₂ : I → ℝ := fun i => ∫ x, W x * v i (R.represent i x) ∂Q
  rcases hRecv with ⟨hSmeas, hSae, hYmeas, hvmeas, hZint, hRecvAt⟩
  rcases hOutside with ⟨hWmeas, hWbound, hwmeas, hOutsideAt⟩
  have hFixed : FixedReceiver R Y Z v := by
    refine ⟨hvmeas, ?_, ?_⟩
    · simpa [Q] using hZint
    · filter_upwards [hSae] with i hi
      rcases hRecvAt i hi with ⟨_, hYi, hCEY, hCEZ⟩
      exact ⟨hYi, hCEY, hCEZ⟩
  have hJoint₁ : Measurable (fun z : I × Ω =>
      w z.1 (R.observe z.1 z.2) * Y z.1 z.2) := by
    have hobsPair : Measurable (fun z : I × Ω => (z.1, R.observe z.1 z.2)) :=
      Measurable.prodMk measurable_fst R.observedMeasurable
    exact (hwmeas.comp hobsPair).mul hYmeas
  have hJoint₂ : Measurable (fun z : I × Γ =>
      W z.2 * v z.1 (R.represent z.1 z.2)) := by
    have hrepPair : Measurable (fun z : I × Γ => (z.1, R.represent z.1 z.2)) :=
      Measurable.prodMk measurable_fst R.representedMeasurable
    exact (hWmeas.comp measurable_snd).mul (hvmeas.comp hrepPair)
  have hH₁sm : StronglyMeasurable H₁ := by
    change StronglyMeasurable (fun i => ∫ x, w i (R.observe i x) * Y i x ∂P)
    exact hJoint₁.stronglyMeasurable.integral_prod_right'
  have hH₂sm : StronglyMeasurable H₂ := by
    change StronglyMeasurable (fun i => ∫ x, W x * v i (R.represent i x) ∂Q)
    exact hJoint₂.stronglyMeasurable.integral_prod_right'
  have hLocal : ∀ i ∈ S,
      H₁ i = H₂ i ∧ ‖H₁ i‖ ≤ b * B := by
    intro i hi
    rcases hRecvAt i hi with ⟨hmap, hYi, hCEY, _⟩
    rcases hOutsideAt i hi with ⟨hwField, hWrep⟩
    have hobs : Measurable (R.observe i) :=
      R.observedMeasurable.comp (Measurable.prodMk measurable_const measurable_id)
    have hrep : Measurable (R.represent i) :=
      R.representedMeasurable.comp (Measurable.prodMk measurable_const measurable_id)
    have hWrepBound : ∀ᵐ x ∂Q, |w i (R.represent i x)| ≤ b := by
      filter_upwards [hWrep] with x hx
      rw [hx]
      exact hWbound x
    have hWmapBound : ∀ᵐ a ∂Q.map (R.represent i), |w i a| ≤ b :=
      (ae_map_iff hrep.aemeasurable (by measurability)).2 hWrepBound
    have hWobsMapBound : ∀ᵐ a ∂P.map (R.observe i), |w i a| ≤ b := by
      rw [hmap]
      exact hWmapBound
    have hWobsBound : ∀ᵐ x ∂P, |w i (R.observe i x)| ≤ b :=
      (ae_map_iff hobs.aemeasurable (by measurability)).1 hWobsMapBound
    have hwObsAEStrong : AEStronglyMeasurable[R.actualField i]
        (fun x => w i (R.observe i x)) P :=
      hwField.aestronglyMeasurable
    have hwObsAEStrong' : AEStronglyMeasurable
        (fun x => w i (R.observe i x)) P :=
      (hwField.mono (R.actualSub i) le_rfl).aestronglyMeasurable
    have hProdInt : Integrable
        (fun x => w i (R.observe i x) * Y i x) P :=
      hYi.bdd_mul hwObsAEStrong' hWobsBound
    have hPull := condExp_mul_of_aestronglyMeasurable_left
      hwObsAEStrong hProdInt hYi
    have hActualIntegral :
        (∫ x, w i (R.observe i x) * Y i x ∂P) =
          ∫ x, w i (R.observe i x) * (P[Y i | R.actualField i]) x ∂P := by
      calc
        _ = ∫ x, P[(fun x => w i (R.observe i x) * Y i x) | R.actualField i] x ∂P := by
          symm
          exact integral_condExp (R.actualSub i)
        _ = ∫ x, w i (R.observe i x) * (P[Y i | R.actualField i]) x ∂P :=
          integral_congr_ae hPull
    have hActualCE :
        (∫ x, w i (R.observe i x) * (P[Y i | R.actualField i]) x ∂P) =
          ∫ x, w i (R.observe i x) * v i (R.observe i x) ∂P := by
      apply integral_congr_ae
      filter_upwards [hCEY] with x hx
      rw [hx]
    have hwA : Measurable (w i) := by fun_prop
    have hvA : Measurable (v i) := by fun_prop
    have hφ : Measurable (fun a : A => w i a * v i a) := hwA.mul hvA
    have hMapObs := integral_map (μ := P) hobs.aemeasurable hφ.aestronglyMeasurable
    have hMapRep := integral_map (μ := Q) hrep.aemeasurable hφ.aestronglyMeasurable
    have hTransfer :
        (∫ x, w i (R.observe i x) * v i (R.observe i x) ∂P) =
          ∫ x, w i (R.represent i x) * v i (R.represent i x) ∂Q := by
      calc
        _ = ∫ a, w i a * v i a ∂P.map (R.observe i) := hMapObs.symm
        _ = ∫ a, w i a * v i a ∂Q.map (R.represent i) := by rw [hmap]
        _ = _ := hMapRep
    have hTerminal :
        (∫ x, w i (R.represent i x) * v i (R.represent i x) ∂Q) =
          ∫ x, W x * v i (R.represent i x) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hWrep] with x hx
      rw [← hx]
    have hEq : H₁ i = H₂ i := by
      dsimp [H₁, H₂]
      exact hActualIntegral.trans (hActualCE.trans (hTransfer.trans hTerminal))
    have hProdBound : ∀ᵐ x ∂P,
        ‖w i (R.observe i x) * Y i x‖ ≤ b * B := by
      filter_upwards [hWobsBound, hYbound i hi] with x hw hy
      have hb : 0 ≤ b := by
        rcases hWobsBound.exists with ⟨x', hx'⟩
        exact (abs_nonneg _).trans hx'
      have hB : 0 ≤ B := by
        rcases (hYbound i hi).exists with ⟨x', hx'⟩
        exact (abs_nonneg _).trans hx'
      calc
        ‖w i (R.observe i x) * Y i x‖ =
            |w i (R.observe i x)| * |Y i x| := by simp [Real.norm_eq_abs]
        _ ≤ b * B := calc
          _ ≤ b * |Y i x| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
          _ ≤ b * B := mul_le_mul_of_nonneg_left hy hb
    have hNormIntegral := norm_integral_le_of_norm_le_const hProdBound
    have hBoundH₁ : ‖H₁ i‖ ≤ b * B := by
      simpa [H₁, P] using hNormIntegral
    exact ⟨hEq, hBoundH₁⟩
  have hEq : H₁ =ᵐ[R.pay] H₂ := by
    filter_upwards [hSae] with i hi
    exact (hLocal i hi).1
  have hBoundH₁ : ∀ᵐ i ∂ R.pay, ‖H₁ i‖ ≤ b * B := by
    filter_upwards [hSae] with i hi
    exact (hLocal i hi).2
  have hBoundH₂ : ∀ᵐ i ∂ R.pay, ‖H₂ i‖ ≤ b * B := by
    filter_upwards [hSae] with i hi
    simpa [(hLocal i hi).1] using (hLocal i hi).2
  have hInt₁ : Integrable (fun i => c i * H₁ i) R.pay :=
    hc.mul_bdd hH₁sm.aestronglyMeasurable hBoundH₁
  have hInt₂ : Integrable (fun i => c i * H₂ i) R.pay :=
    hc.mul_bdd hH₂sm.aestronglyMeasurable hBoundH₂
  refine ⟨hFixed, hEq, hInt₁, hInt₂, ?_⟩
  apply integral_congr_ae
  filter_upwards [hEq] with i hi
  change c i * H₁ i = c i * H₂ i
  exact congrArg (fun x : ℝ => c i * x) hi

end SKUpper
