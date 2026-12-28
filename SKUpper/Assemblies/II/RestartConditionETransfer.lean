module
public import SKUpper.Statements.II.RestartInnovationParts
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace SKUpper

set_option maxHeartbeats 600000

private theorem setIntegral_eq_on_sup {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    {G F : MeasurableSpace Ω} (hG : G ≤ m) (hF : F ≤ m)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hrect : ∀ U V : Set Ω, MeasurableSet[G] U → MeasurableSet[F] V →
      (∫ x in U ∩ V, f x ∂P) = ∫ x in U ∩ V, g x ∂P)
    {S : Set Ω} (hS : MeasurableSet[G ⊔ F] S) :
    (∫ x in S, f x ∂P) = ∫ x in S, g x ∂P := by
  let C := {S : Set Ω | ∃ U V : Set Ω, MeasurableSet[G] U ∧ MeasurableSet[F] V ∧ S = U ∩ V}
  have hpi : IsPiSystem C := by
    rintro _ ⟨U, V, hU, hV, rfl⟩ _ ⟨U', V', hU', hV', rfl⟩ _
    exact ⟨U ∩ U', V ∩ V', hU.inter hU', hV.inter hV', by ac_rfl⟩
  have hgen : G ⊔ F = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · exact sup_le
        (fun U hU => .basic _ ⟨U, univ, hU, .univ, (inter_univ U).symm⟩)
        (fun V hV => .basic _ ⟨univ, V, .univ, hV, (univ_inter V).symm⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨U, V, hU, hV, rfl⟩
      exact ((le_sup_left : G ≤ G ⊔ F) U hU).inter ((le_sup_right : F ≤ G ⊔ F) V hV)
  have hall : (∫ x, f x ∂P) = ∫ x, g x ∂P := by
    simpa using hrect univ univ .univ .univ
  have hGF := sup_le hG hF
  induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic S hS =>
    obtain ⟨U, V, hU, hV, rfl⟩ := hS
    exact hrect U V hU hV
  | compl S hS ih =>
    rw [setIntegral_compl (hGF S hS) hf, setIntegral_compl (hGF S hS) hg, ih, hall]
  | iUnion S hd hS ih =>
    rw [integral_iUnion (fun i => hGF _ (hS i)) hd hf.integrableOn,
      integral_iUnion (fun i => hGF _ (hS i)) hd hg.integrableOn]
    exact tsum_congr ih

private theorem indicatorOne_mul {Ω : Type} (S : Set Ω) (f : Ω → ℝ) :
    (S.indicator (fun _ => (1 : ℝ))) * f = S.indicator f := by
  funext ω
  by_cases h : ω ∈ S <;> simp [h]

private theorem setIntegral_condExp_indicator_swap {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {A V : Set Ω} (hA : MeasurableSet[m] A) (hV : MeasurableSet[m] V) :
    (∫ ω in V, P[A.indicator (fun _ => (1 : ℝ)) | G] ω ∂P) =
      ∫ ω in A, P[V.indicator (fun _ => (1 : ℝ)) | G] ω ∂P := by
  let a : Ω → ℝ := A.indicator (fun _ => 1)
  let v : Ω → ℝ := V.indicator (fun _ => 1)
  have ha : Integrable a P := (integrable_const _).indicator hA
  have hv : Integrable v P := (integrable_const _).indicator hV
  have hm (S : Set Ω) (hS : MeasurableSet[m] S) {f : Ω → ℝ} (hf : Integrable f P) :
      (∫ ω in S, P[f | G] ω ∂P) =
        ∫ ω, (P[S.indicator (fun _ => (1 : ℝ)) | G] * P[f | G]) ω ∂P := by
    have hInt : Integrable (S.indicator (fun _ => (1 : ℝ)) * P[f | G]) P := by
      rw [indicatorOne_mul]
      exact integrable_condExp.indicator hS
    calc
      _ = ∫ ω, (S.indicator (fun _ => (1 : ℝ)) * P[f | G]) ω ∂P := by
        rw [indicatorOne_mul, integral_indicator hS]
      _ = ∫ ω, P[S.indicator (fun _ => (1 : ℝ)) * P[f | G] | G] ω ∂P :=
        (integral_condExp hG).symm
      _ = _ := integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
        stronglyMeasurable_condExp hInt ((integrable_const _).indicator hS))
  change (∫ ω in V, P[a | G] ω ∂P) = ∫ ω in A, P[v | G] ω ∂P
  rw [hm V hV ha, hm A hA hv, mul_comm]

theorem indep_enlarged_entry_of_condExp_future {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {G E F U I : MeasurableSpace Ω}
    (hGE : G ≤ E) (hE : E ≤ m) (hF : F ≤ m) (hUF : U ≤ F) (hI : I ≤ G ⊔ F)
    (hcondition : ∀ B : Set Ω, MeasurableSet[F] B →
      P[B.indicator (fun _ => (1 : ℝ)) | E] =ᵐ[P] P[B.indicator (fun _ => (1 : ℝ)) | G])
    (hraw : Indep I (G ⊔ U) P) : Indep I (E ⊔ U) P := by
  have hG := hGE.trans hE
  have hU := hUF.trans hF
  have hIm := hI.trans (sup_le hG hF)
  have hpair (A : Set Ω) (hA : MeasurableSet[E] A) (V : Set Ω)
      (hV : MeasurableSet[G ⊔ F] V) :
      (∫ ω in V, A.indicator (fun _ => (1 : ℝ)) ω ∂P) =
        ∫ ω in V, P[A.indicator (fun _ => (1 : ℝ)) | G] ω ∂P := by
    refine @setIntegral_eq_on_sup Ω m P G F hG hF _ _ ((integrable_const _).indicator (hE _ hA))
      integrable_condExp (fun B C hB hC => ?_) _ hV
    have hCm := hF _ hC
    have hAm := hE _ hA
    have hBAm := hA.inter (hGE _ hB)
    have hBCm := (hG _ hB).inter hCm
    have hi : Integrable (C.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const _).indicator hCm
    have heq : (B ∩ C).indicator (fun _ => (1 : ℝ)) =
        B.indicator (C.indicator (fun _ => (1 : ℝ))) := by
      rw [indicator_indicator]
    calc
      _ = ∫ ω in A ∩ B, C.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [setIntegral_indicator hAm, setIntegral_indicator hCm]
        congr 1
        ac_rfl
      _ = ∫ ω in A ∩ B, P[C.indicator (fun _ => (1 : ℝ)) | E] ω ∂P :=
        (setIntegral_condExp hE hi hBAm).symm
      _ = ∫ ω in A ∩ B, P[C.indicator (fun _ => (1 : ℝ)) | G] ω ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hcondition C hC))
      _ = ∫ ω in A, P[(B ∩ C).indicator (fun _ => (1 : ℝ)) | G] ω ∂P := by
        rw [heq, ← setIntegral_indicator (hG _ hB)]
        exact integral_congr_ae (ae_restrict_of_ae (condExp_indicator hi hB).symm)
      _ = _ := @setIntegral_condExp_indicator_swap Ω m P _ G hG _ _ hBCm hAm
  refine (Indep_iff _ _ _).2 fun T S hT hS => ?_
  have hTm := hIm _ hT
  have hSm := sup_le hE hU _ hS
  have hint : (∫ ω in S, T.indicator (fun _ => (1 : ℝ)) ω ∂P) =
      ∫ _ in S, P.real T ∂P := by
    refine @setIntegral_eq_on_sup Ω m P E U hE hU _ _ ((integrable_const _).indicator hTm)
      (integrable_const _) (fun A B hA hB => ?_) _ hS
    have hAm := hE _ hA
    have hBm := hU _ hB
    let ψ := P[A.indicator (fun _ => (1 : ℝ)) | G]
    have hψ : Measurable[G ⊔ U] (B.indicator ψ) :=
      (stronglyMeasurable_condExp.measurable.mono le_sup_left le_rfl).indicator ((le_sup_right : U ≤ G ⊔ U) _ hB)
    have hTI : Measurable[I] (T.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hT
    have hnative := (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le hraw hTI.comap_le hψ.comap_le)
    have hfactor := hnative.integral_mul_eq_mul_integral
      (hTI.mono hIm le_rfl).aestronglyMeasurable (hψ.mono (sup_le hG hU) le_rfl).aestronglyMeasurable
    have hTone : (∫ ω, T.indicator (fun _ => (1 : ℝ)) ω ∂P) = P.real T := by
      rw [integral_indicator hTm, setIntegral_const, smul_eq_mul, mul_one]
    rw [indicatorOne_mul, integral_indicator hTm, setIntegral_indicator hBm,
      hTone, integral_indicator hBm, inter_comm T B] at hfactor
    have hBT : MeasurableSet[G ⊔ F] (B ∩ T) :=
      ((hUF.trans le_sup_right) _ hB).inter (hI _ hT)
    have hBF : MeasurableSet[G ⊔ F] B := (hUF.trans le_sup_right) _ hB
    calc
      _ = ∫ ω in B ∩ T, A.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [setIntegral_indicator hTm, setIntegral_indicator hAm]
        congr 1
        ac_rfl
      _ = ∫ ω in B ∩ T, ψ ω ∂P := hpair A hA _ hBT
      _ = P.real T * ∫ ω in B, ψ ω ∂P := hfactor
      _ = P.real T * ∫ ω in B, A.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [hpair A hA B hBF]
      _ = _ := by
        rw [setIntegral_indicator hAm, setIntegral_const, setIntegral_const, smul_eq_mul,
          smul_eq_mul, mul_one, inter_comm A B, mul_comm]
  rw [setIntegral_indicator hTm, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul, mul_one, inter_comm S T, mul_comm (P.real S)] at hint
  apply (ENNReal.toReal_eq_toReal_iff' (measure_lt_top P _).ne
    (ENNReal.mul_ne_top (measure_lt_top P _).ne (measure_lt_top P _).ne)).1
  simpa only [measureReal_def, ENNReal.toReal_mul] using hint

end SKUpper
