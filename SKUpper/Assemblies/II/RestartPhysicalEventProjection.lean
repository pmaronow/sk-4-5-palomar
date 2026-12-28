module
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import QuantitativePaper.VectorConditionalReplicaLaw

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

private theorem condExp_entering_indicator_of_compatible {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {G E F : MeasurableSpace Ω}
    (hGE : G ≤ E) (hE : E ≤ m) (hF : F ≤ m)
    (hcond : ∀ B : Set Ω, MeasurableSet[F] B →
      P[B.indicator (fun _ => (1 : ℝ)) | E] =ᵐ[P] P[B.indicator (fun _ => (1 : ℝ)) | G])
    {A : Set Ω} (hA : MeasurableSet[E] A) :
    P[A.indicator (fun _ => (1 : ℝ)) | G ⊔ F] =ᵐ[P]
      P[A.indicator (fun _ => (1 : ℝ)) | G] := by
  let a : Ω → ℝ := A.indicator (fun _ => 1)
  have hG := hGE.trans hE
  have ha : Integrable a P := (integrable_const _).indicator (hE _ hA)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le hG hF) ha
    (fun _ _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
    ((stronglyMeasurable_condExp (m := G)).mono le_sup_left).aestronglyMeasurable
  symm
  refine @setIntegral_eq_on_sup Ω m P G F hG hF _ _ ha integrable_condExp
    (fun B C hB hC => ?_) _ hS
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
      integral_congr_ae (ae_restrict_of_ae (hcond C hC))
    _ = ∫ ω in A, P[(B ∩ C).indicator (fun _ => (1 : ℝ)) | G] ω ∂P := by
      rw [heq, ← setIntegral_indicator (hG _ hB)]
      exact integral_congr_ae (ae_restrict_of_ae (condExp_indicator hi hB).symm)
    _ = _ := @setIntegral_condExp_indicator_swap Ω m P _ G hG _ _ hBCm hAm

private theorem integral_bounded_mul_condExp {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {H : MeasurableSpace Ω} (hH : H ≤ m)
    {f w : Ω → ℝ} (hf : Integrable f P) (hw : StronglyMeasurable[H] w) {K : ℝ}
    (hK : ∀ᵐ ω ∂P, ‖w ω‖ ≤ K) :
    (∫ ω, w ω * f ω ∂P) = ∫ ω, w ω * P[f | H] ω ∂P := by
  have h := condExp_stronglyMeasurable_mul_of_bound hH hw hf K hK
  exact (integral_condExp hH).symm.trans (integral_congr_ae h)

theorem condExp_joined_past_of_compatible {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {G E F U : MeasurableSpace Ω}
    (hGE : G ≤ E) (hE : E ≤ m) (hF : F ≤ m) (hUF : U ≤ F)
    (hcond : ∀ B : Set Ω, MeasurableSet[F] B →
      P[B.indicator (fun _ => (1 : ℝ)) | E] =ᵐ[P] P[B.indicator (fun _ => (1 : ℝ)) | G])
    {f : Ω → ℝ} (hfm : StronglyMeasurable[G ⊔ F] f) (K : ℝ)
    (hK : ∀ᵐ ω ∂P, ‖f ω‖ ≤ K) :
    P[f | E ⊔ U] =ᵐ[P] P[f | G ⊔ U] := by
  let g := P[f | G ⊔ U]
  have hG := hGE.trans hE
  have hGF := sup_le hG hF
  have hU := hUF.trans hF
  have hGU := sup_le hG hU
  have hEU := sup_le hE hU
  have hgu : G ⊔ U ≤ G ⊔ F := sup_le_sup_left hUF G
  have hge : G ⊔ U ≤ E ⊔ U := sup_le_sup_right hGE U
  have hf : Integrable f P :=
    (integrable_const K).mono' (hfm.mono hGF).aestronglyMeasurable hK
  have hg : Integrable g P := integrable_condExp
  have hgm : StronglyMeasurable[G ⊔ U] g := stronglyMeasurable_condExp
  have hgK : ∀ᵐ ω ∂P, ‖g ω‖ ≤ K := ae_bdd_norm_condExp_of_ae_bdd_norm hK
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hEU hf (fun _ _ _ => hg.integrableOn)
    (fun S hS _ => ?_) (hgm.mono hge).aestronglyMeasurable
  symm
  refine @setIntegral_eq_on_sup Ω m P E U hE hU f g hf hg (fun A B hA hB => ?_) S hS
  let eA : Ω → ℝ := A.indicator (fun _ => 1)
  let c := P[eA | G]
  let w := B.indicator c
  have hAi : Integrable eA P := (integrable_const _).indicator (hE _ hA)
  have hBK : ∀ᵐ ω ∂P, ‖eA ω‖ ≤ 1 := .of_forall fun ω => by
    by_cases h : ω ∈ A <;> simp [eA, h]
  have hcK : ∀ᵐ ω ∂P, ‖c ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hBK
  have hwK : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := hcK.mono fun ω hω => by
    change ‖B.indicator c ω‖ ≤ 1
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h]
      exact hω
    · rw [indicator_of_notMem h, norm_zero]
      exact zero_le_one
  have hwm : StronglyMeasurable[G ⊔ U] w :=
    ((stronglyMeasurable_condExp (m := G)).mono le_sup_left).indicator
      ((le_sup_right : U ≤ G ⊔ U) _ hB)
  have hAc : P[eA | G ⊔ F] =ᵐ[P] c :=
    condExp_entering_indicator_of_compatible (m := m) P hGE hE hF hcond hA
  have hrect {u : Ω → ℝ} (hu : StronglyMeasurable[G ⊔ F] u)
      (huK : ∀ᵐ ω ∂P, ‖u ω‖ ≤ K) :
      (∫ ω in A ∩ B, u ω ∂P) = ∫ ω, w ω * u ω ∂P := by
    have hBm : MeasurableSet[G ⊔ F] B := hgu _ ((le_sup_right : U ≤ G ⊔ U) _ hB)
    have hUi : ∀ᵐ ω ∂P, ‖B.indicator u ω‖ ≤ K := huK.mono fun ω hω => by
      by_cases h : ω ∈ B
      · simpa [h] using hω
      · simpa [h] using (norm_nonneg _).trans hω
    calc
      _ = ∫ ω, (B.indicator u ω) * eA ω ∂P := by
        rw [← integral_indicator ((hE _ hA).inter (hU _ hB))]
        apply integral_congr_ae
        exact .of_forall fun ω => by
          by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [eA, ha, hb]
      _ = ∫ ω, (B.indicator u ω) * P[eA | G ⊔ F] ω ∂P :=
        integral_bounded_mul_condExp (m := m) P hGF hAi (hu.indicator hBm) hUi
      _ = _ := integral_congr_ae (hAc.mono fun ω hω => by
        change (B.indicator u ω) * P[eA | G ⊔ F] ω = w ω * u ω
        rw [hω]
        by_cases h : ω ∈ B <;> simp [w, h, mul_comm])
  calc
    _ = ∫ ω, w ω * f ω ∂P := hrect hfm hK
    _ = ∫ ω, w ω * g ω ∂P := integral_bounded_mul_condExp (m := m) P hGU hf hwm hwK
    _ = _ := (hrect (hgm.mono hgu) hgK).symm

@[instance_reducible] def elapsedFieldPrefix {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance

open QuantitativePaper in
theorem condExp_elapsed_spin_of_compatible {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : X.IsCompatible a)
    (d : Configuration D.N → ℝ) :
    let P := (X.law : Measure Ω)
    let f := fun ω => d (X.sample ω).2
    P[f | X.entry ⊔ elapsedFieldPrefix X a q] =ᵐ[P]
      P[f | X.entryPast a ⊔ elapsedFieldPrefix X a q] := by
  dsimp only
  let Y := X.futureRecord a
  let P := (X.law : Measure Ω)
  let sample := X.sample
  let f : Ω → ℝ := fun ω => d (sample ω).2
  let E := X.entry
  let G := @ElapsedExperiment.entryPast D Ω m X a
  let F := MeasurableSpace.comap Y inferInstance
  let _ : MeasurableSpace Ω := m
  have hY : @Measurable Ω _ F _ Y := comap_measurable _
  have hF : F ≤ m := hX.2.2.2.2.1.comap_le
  have hUF : @elapsedFieldPrefix D Ω m X a q ≤ F := by
    apply iSup_le
    intro u
    have hm : @Measurable Ω _ F _ (fun ω => elapsedField D u.val (sample ω)) :=
      (measurable_pi_apply (⟨u.val, u.property.1⟩ : {t : Level // a ≤ t})).comp hY.fst
    change MeasurableSpace.comap (fun ω => elapsedField D u.val (sample ω)) inferInstance ≤ F
    exact hm.comap_le
  have hcond (B : Set Ω) (hB : MeasurableSet[F] B) :
      P[B.indicator (fun _ => (1 : ℝ)) | E] =ᵐ[P] P[B.indicator (fun _ => (1 : ℝ)) | G] := by
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    have hi : (Y ⁻¹' C).indicator (fun _ => (1 : ℝ)) = elapsedIndicator (Y ⁻¹' C) := by
      funext ω
      by_cases h : ω ∈ Y ⁻¹' C <;> simp [elapsedIndicator, h]
    rw [hi]
    exact hX.2.2.2.2.2 C hC
  have hf : @Measurable Ω ℝ F _ f :=
    (measurable_of_finite d).comp hY.snd
  exact condExp_joined_past_of_compatible (m := m) P
    hX.2.2.1 hX.2.2.2.1 hF hUF hcond (hf.stronglyMeasurable.mono le_sup_right)
    (∑ σ, ‖d σ‖) (.of_forall fun ω =>
      Finset.single_le_sum (fun σ _ => norm_nonneg (d σ)) (Finset.mem_univ (sample ω).2))

open QuantitativePaper in
private theorem observedField_comap (D : Trial) (q : Level) :
    MeasurableSpace.comap (fun z : Sample D => vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1) inferInstance =
    MeasurableSpace.comap (elapsedField D q) inferInstance := by
  let state (z : Sample D) := vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (q : ℝ).toNNReal z.1
  have hstate : state = (WithLp.toLp 2 : (Fin D.N → ℝ) → Field D.N) ∘ elapsedField D q := by
    funext z
    exact (WithLp.toLp_ofLp 2 (state z)).symm
  have helapsed : elapsedField D q = (WithLp.ofLp : Field D.N → (Fin D.N → ℝ)) ∘ state := rfl
  change MeasurableSpace.comap state inferInstance =
    MeasurableSpace.comap (elapsedField D q) inferInstance
  apply le_antisymm
  · exact hstate.symm ▸ ((WithLp.measurable_toLp 2 _).comp
      (comap_measurable (elapsedField D q))).comap_le
  · exact helapsed.symm ▸ ((WithLp.measurable_ofLp 2 _).comp
      (comap_measurable state)).comap_le

theorem entryPast_sup_elapsedFieldPrefix {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) :
    X.entryPast a ⊔ elapsedFieldPrefix X a q = (observedPast D q).comap X.sample := by
  let sample := X.sample
  let G := MeasurableSpace.comap (fun ω => (sample ω).1.1) inferInstance
  let H (u : Level) := MeasurableSpace.comap (fun ω => elapsedField D u (sample ω)) inferInstance
  let _ : MeasurableSpace Ω := m
  have hform (v : Level) : (observedPast D v).comap sample =
      G ⊔ ⨆ u : {u : Level // u ≤ v}, H u.val := by
    unfold observedPast
    simp only [observedField_comap, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp] <;> rfl
  unfold ElapsedExperiment.entryPast
  change (observedPast D a).comap sample ⊔ elapsedFieldPrefix X a q =
    (observedPast D q).comap sample
  rw [hform a, hform q]
  change (G ⊔ ⨆ u : {u : Level // u ≤ a}, H u.val) ⊔
    (⨆ u : {u : Level // a ≤ u ∧ u ≤ q}, H u.val) =
    G ⊔ ⨆ u : {u : Level // u ≤ q}, H u.val
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · exact iSup_le fun u => (le_iSup (fun v : {v : Level // v ≤ q} => H v.val)
        ⟨u.val, u.property.trans haq⟩).trans le_sup_right
    · exact iSup_le fun u => (le_iSup (fun v : {v : Level // v ≤ q} => H v.val)
        ⟨u.val, u.property.2⟩).trans le_sup_right
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun u => ?_)
    by_cases hu : u.val ≤ a
    · exact (le_iSup (fun v : {v : Level // v ≤ a} => H v.val) ⟨u.val, hu⟩).trans
        (le_sup_right.trans le_sup_left)
    · exact (le_iSup (fun v : {v : Level // a ≤ v ∧ v ≤ q} => H v.val)
        ⟨u.val, le_of_not_ge hu, u.property⟩).trans le_sup_right

private theorem condExp_comp_of_measurePreserving {Ω S : Type} [m : MeasurableSpace Ω]
    [s : MeasurableSpace S] {P : Measure Ω} {Q : Measure S} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : Ω → S} (hX : MeasurePreserving X P Q) {G : MeasurableSpace S} (hG : G ≤ s)
    {f : S → ℝ} (hf : Integrable f Q) :
    P[f ∘ X | G.comap X] =ᵐ[P] (Q[f | G]) ∘ X := by
  let _ : MeasurableSpace S := s
  have hGm : G.comap X ≤ m := (MeasurableSpace.comap_mono hG).trans hX.measurable.comap_le
  have hcond : StronglyMeasurable[G.comap X] ((Q[f | G]) ∘ X) :=
    stronglyMeasurable_condExp.comp_measurable (comap_measurable X)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hGm (hX.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hX.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun R hR _ => ?_) hcond.aestronglyMeasurable
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hR
  have hchange (v : S → ℝ) (hv : Integrable v Q) :
      (∫ ω in X ⁻¹' T, (v ∘ X) ω ∂P) = ∫ z in T, v z ∂Q := by
    rw [← integral_indicator (hX.measurable (hG _ hT)), ← integral_indicator (hG _ hT)]
    have hh := integral_map hX.measurable.aemeasurable
      (μ := P) (f := T.indicator v)
      (by rw [hX.map_eq]; exact (hv.indicator (hG _ hT)).aestronglyMeasurable)
    rw [hX.map_eq] at hh
    exact hh.symm
  rw [hchange _ integrable_condExp, hchange _ hf]
  exact setIntegral_condExp hG hf hT

open QuantitativePaper in

theorem condExp_elapsed_spin_of_native {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) (hX : X.IsCompatible a)
    (hObs : observedPast D q ≤ (inferInstance : MeasurableSpace (Sample D)))
    (d : Configuration D.N → ℝ)
    {g : Sample D → ℝ}
    (hNative : (physicalLaw D)[(fun z => d z.2) | observedPast D q] =ᵐ[physicalLaw D] g) :
    (X.law : Measure Ω)[(fun ω => d (X.sample ω).2) | X.entry ⊔ elapsedFieldPrefix X a q] =ᵐ[
      (X.law : Measure Ω)] fun ω => g (X.sample ω) := by
  have hMP : MeasurePreserving X.sample (X.law : Measure Ω) (physicalLaw D) := ⟨hX.1, hX.2.1⟩
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hInt : Integrable (fun z : Sample D => d z.2) (physicalLaw D) :=
    (integrable_const (∑ σ, ‖d σ‖)).mono'
      ((measurable_of_finite d).comp measurable_snd).aestronglyMeasurable
      (.of_forall fun z => Finset.single_le_sum (fun σ _ => norm_nonneg (d σ)) (Finset.mem_univ z.2))
  have h := condExp_elapsed_spin_of_compatible X a q hX d
  dsimp only at h
  rw [entryPast_sup_elapsedFieldPrefix X haq] at h
  exact h.trans ((condExp_comp_of_measurePreserving hMP hObs hInt).trans
    (hMP.quasiMeasurePreserving.ae_eq_comp hNative))

end SKUpper

open Filter MeasureTheory Set
open scoped Topology

namespace SKUpper

private theorem condExp_gen {α : Type} (m S mA : MeasurableSpace α) [m0 : MeasurableSpace α]
    (μ : Measure α) (ν : Measure[mA] α) [IsFiniteMeasure μ]
    (hAle : mA ≤ m0) (hμν : ∀ s, MeasurableSet[mA] s → μ s = ν s) (hSA : S ≤ mA)
    (hm1 : m ≤ S ⊔ MeasurableSpace.generateFrom {s : Set α | μ s = 0})
    (hnull : ∀ s, μ s = 0 → MeasurableSet s)
    (F G : α → ℝ) (hF : Measurable[mA] F) (hG : Measurable[mA] G)
    (iF : Integrable F ν) (iG : Integrable G ν) (hGm : Measurable[m] G)
    (hcyl : ∀ t, MeasurableSet[S] t →
      ∫ x, t.indicator G x ∂ν = ∫ x, t.indicator F x ∂ν) :
    μ[F|m] =ᵐ[μ] G := by
  have hm : m ≤ m0 := hm1.trans (sup_le (hSA.trans hAle)
    (MeasurableSpace.generateFrom_le fun s hs => hnull s hs))
  have htr : μ.trim hAle = ν :=
    @Measure.ext α mA _ _ fun s hs => (trim_measurableSet_eq hAle hs).trans (hμν s hs)
  have hcompl : ∀ f : α → ℝ, Measurable[mA] f → ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
    intro f hf
    rw [integral_trim hAle hf.stronglyMeasurable, htr]
  have hint : ∀ f : α → ℝ, Integrable f ν → Integrable f μ := by
    intro f hi
    refine integrable_of_integrable_trim hAle ?_
    rw [htr]
    exact hi
  have hEq : ∀ s, MeasurableSet[m] s → μ s < ⊤ →
      ∫ x in s, G x ∂μ = ∫ x in s, F x ∂μ := by
    intro s hs _
    have hle : S ⊔ MeasurableSpace.generateFrom {s : Set α | μ s = 0} ≤
        @eventuallyMeasurableSpace α S (ae μ) _ := by
      refine sup_le (fun u hu => ⟨u, hu, Filter.EventuallyEq.rfl⟩) ?_
      refine MeasurableSpace.generateFrom_le fun u hu => ?_
      exact ⟨∅, @MeasurableSet.empty α S, ae_eq_empty.mpr hu⟩
    obtain ⟨t, ht, hst⟩ := hle s (hm1 s hs)
    have hT : MeasurableSet[mA] t := hSA _ ht
    rw [setIntegral_congr_set hst, setIntegral_congr_set hst,
      ← integral_indicator (hAle _ hT), ← integral_indicator (hAle _ hT),
      hcompl _ (hG.indicator hT), hcompl _ (hF.indicator hT)]
    exact hcyl t ht
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm (hint F iF)
    (fun s _ _ => (hint G iG).integrableOn) hEq
    hGm.stronglyMeasurable.aestronglyMeasurable).symm

private theorem sequence_above_level (q : Level) (hq : q ≠ 1) :
    ∃ r : ℕ → Level, (∀ n, q < r n) ∧ Tendsto r atTop (𝓝 q) := by
  have hlt : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2 fun h => hq (Subtype.ext h)
  let f (n : ℕ) : ℝ := (q : ℝ) + (1 - (q : ℝ)) * (1 / ((n : ℝ) + 1))
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    exact (div_le_iff₀ (by positivity)).2 (by simp)
  have hlo (n : ℕ) : (q : ℝ) < f n := by
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hlt) (hpos n))
  have hhi (n : ℕ) : f n ≤ 1 := by
    dsimp [f]
    linarith [mul_le_mul_of_nonneg_left (hle n) (sub_nonneg.mpr q.property.2)]
  refine ⟨fun n => ⟨f n, q.property.1.trans (hlo n).le, hhi n⟩, hlo, ?_⟩
  apply tendsto_subtype_rng.2
  simpa [f] using tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

theorem condExp_augmentedPast_of_continuous {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (past : Level → MeasurableSpace Ω)
    (hpast : ∀ q, past q ≤ m) (hmono : Monotone past) (f : Ω → ℝ)
    (hf : Measurable f) (hfi : Integrable f P) (g : Level → Ω → ℝ)
    (a : Level) (hg : ∀ q, a ≤ q → Measurable[past q] (g q))
    (B : ℝ) (hB : ∀ q ω, ‖g q ω‖ ≤ B)
    (hC : ∀ᵐ ω ∂P, Continuous fun q => g q ω)
    (hRaw : ∀ q, a ≤ q → P[f | past q] =ᵐ[P] g q)
    (q : Level) (haq : a ≤ q) :
    @condExp Ω ℝ (augmentedPast P past q) (NullMeasurableSpace.instMeasurableSpace (μ := P))
      _ _ P.completion f =ᵐ[P.completion] g q := by
  let mC : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let μ : @Measure Ω mC := P.completion
  let A := @augmentedPast Ω m P past q
  let R (r : Level) := past r ⊔ MeasurableSpace.generateFrom {s : Set Ω | P s = 0}
  let : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  have hmC : m ≤ mC := fun s hs => hs.nullMeasurableSet
  have hRC (r : Level) : R r ≤ mC := by
    refine sup_le ((hpast r).trans hmC) (MeasurableSpace.generateFrom_le ?_)
    exact fun s hs => NullMeasurableSet.of_null hs
  have hRcurve (r : Level) (hr : a ≤ r) :
      @condExp Ω ℝ (R r) mC _ _ μ f =ᵐ[μ] g r := by
    let _ : MeasurableSpace Ω := mC
    have hPC : ∀ s, MeasurableSet[m] s → μ s = P s := fun _ _ => rfl
    have hgraw : Measurable[m] (g r) := (hg r hr).mono (hpast r) le_rfl
    have hgi : Integrable (g r) P := Integrable.of_bound hgraw.aestronglyMeasurable B
      (.of_forall (hB r))
    refine condExp_gen (R r) (past r) m μ P hmC hPC (hpast r) (by rfl)
      (fun s hs => NullMeasurableSet.of_null hs) f (g r) hf hgraw hfi hgi
      ((hg r hr).mono le_sup_left le_rfl) ?_
    intro t ht
    let _ : MeasurableSpace Ω := m
    rw [integral_indicator (hpast r t ht), integral_indicator (hpast r t ht)]
    exact (setIntegral_congr_ae (hpast r t ht) ((hRaw r hr).symm.mono fun _ h _ => h)).trans
      (setIntegral_condExp (hpast r) hfi ht)
  by_cases hq : q = 1
  · have hA : A = R q := ite_eq_left hq
    change @condExp Ω ℝ A mC _ _ μ f =ᵐ[μ] g q
    rw [hA]
    exact hRcurve q haq
  have hA (r : Level) (hqr : q < r) : A ≤ R r := by
    change (if q = 1 then R q else ⨅ t : {t : Level // q < t}, R t.val) ≤ R r
    rw [ite_eq_right hq]
    exact iInf_le (fun t : {t : Level // q < t} => R t.val) ⟨r, hqr⟩
  have hq1 : q < 1 := lt_of_le_of_ne q.property.2 hq
  have hAC : A ≤ mC := (hA 1 hq1).trans (hRC 1)
  have hpA : past q ≤ A := by
    change past q ≤ (if q = 1 then R q else ⨅ t : {t : Level // q < t}, R t.val)
    rw [ite_eq_right hq]
    exact le_iInf fun r => (hmono r.property.le).trans le_sup_left
  obtain ⟨r, hr, hrq⟩ := sequence_above_level q hq
  let _ : MeasurableSpace Ω := mC
  have htrim : μ.trim hmC = P := @Measure.ext Ω m _ _ fun s hs => trim_measurableSet_eq hmC hs
  have hfμ : Integrable f μ := by
    apply integrable_of_integrable_trim hmC
    rwa [htrim]
  have hgμ (v : Level) (hv : a ≤ v) : Integrable (g v) μ := Integrable.of_bound
    ((hg v hv).mono ((hpast v).trans hmC) le_rfl).aestronglyMeasurable B (.of_forall (hB v))
  change @condExp Ω ℝ A mC _ _ μ f =ᵐ[μ] g q
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hAC hfμ (fun _ _ _ => (hgμ q haq).integrableOn)
    (fun s hs _ => ?_) ((hg q haq).mono hpA le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hsC := hAC s hs
  have hn (n : ℕ) : (∫ ω in s, g (r n) ω ∂μ) = ∫ ω in s, f ω ∂μ := by
    let hqr := hr n
    exact (setIntegral_congr_ae hsC
      ((hRcurve (r n) (haq.trans hqr.le)).symm.mono fun _ h _ => h)).trans
      (setIntegral_condExp (hRC _) hfμ (hA _ hqr s hs))
  have hlim : Tendsto (fun n => ∫ ω in s, g (r n) ω ∂μ) atTop (𝓝 (∫ ω in s, g q ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (μ := μ.restrict s) (fun _ => B)
      (fun n => (hgμ (r n) (haq.trans (hr n).le)).aestronglyMeasurable.restrict) (integrable_const B)
      (fun n => .of_forall (hB (r n))) ?_
    change ∀ᵐ ω ∂μ.restrict s, Tendsto (fun n => g (r n) ω) atTop (𝓝 (g q ω))
    have hCμ : ∀ᵐ ω ∂μ, Continuous fun v => g v ω := hC
    filter_upwards [ae_restrict_of_ae hCμ (s := s)] with ω hω
    exact hω.continuousAt.tendsto.comp hrq
  simp only [hn] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem condExp_elapsed_of_continuous {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (f : Ω → ℝ) (hf : Measurable f) (hfi : Integrable f (X.law : Measure Ω))
    (g : Level → Ω → ℝ) (B : ℝ) (hB : ∀ q ω, ‖g q ω‖ ≤ B)
    (hC : ∀ᵐ ω ∂(X.law : Measure Ω), Continuous fun q => g q ω) :
    let raw (q : Level) := X.entry ⊔ ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
      MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance
    (∀ q, a ≤ q → Measurable[raw q] (g q)) →
    (∀ q, a ≤ q → (X.law : Measure Ω)[f | raw q] =ᵐ[(X.law : Measure Ω)] g q) →
    ∀ q, a ≤ q → X.project a q f =ᵐ[(X.law : Measure Ω).completion] g q := by
  dsimp only
  intro hg hRaw q haq
  let raw (r : Level) := X.entry ⊔ ⨆ u : {u : Level // a ≤ u ∧ u ≤ r},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance
  let _ : MeasurableSpace Ω := m
  have hR (r : Level) : raw r ≤ m := by
    refine sup_le hX.2.2.2.1 (iSup_le fun u => ?_)
    exact ((measurable_pi_apply (⟨u.val, u.property.1⟩ : {t : Level // a ≤ t})).comp
      hX.2.2.2.2.1.fst).comap_le
  have hmono : Monotone raw := by
    intro r t hrt
    refine sup_le_sup_left (iSup_le fun u => ?_) _
    exact le_iSup_of_le ⟨u.val, u.property.1, u.property.2.trans hrt⟩ le_rfl
  exact condExp_augmentedPast_of_continuous (X.law : Measure Ω) raw hR hmono
    f hf hfi g a hg B hB hC hRaw q haq

end SKUpper

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 900000

def physicalRestartSpinMean (D : Trial) (d : Configuration D.N → ℝ) (q : Level) (z : Sample D) : ℝ :=
  ∫ σ, d σ ∂pinRestartSpin D z.1.1 q
    (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal z.1)

private theorem observedPast_le_nativeBrownianPast (D : Trial) (q : Level) :
    observedPast D q ≤ brownianPast D q := by
  unfold observedPast
  apply sup_le
  · exact ((stronglyMeasurable_initialVectorDisorder D.N (q:ℝ).toNNReal).measurable.comp
      (comap_measurable Prod.fst)).comap_le
  · refine iSup_le fun r => ?_
    have hh := (stronglyAdapted_vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D) (r.val:ℝ).toNNReal).mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono r.property))
    exact (hh.measurable.comp (comap_measurable Prod.fst)).comap_le

private theorem measurable_physicalRestartSpinMean_observed (D : Trial)
    (d : Configuration D.N → ℝ) (q : Level) :
    Measurable[observedPast D q] (physicalRestartSpinMean D d q) := by
  let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hK : Measurable (fun z : VectorState D.N => ∫ σ, d σ ∂K z) :=
    ((measurable_of_finite d).stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hp : Measurable[observedPast D q] (fun z : Sample D => z.1.1) :=
    measurable_iff_comap_le.mpr le_sup_left
  have hx : Measurable[observedPast D q] (fun z : Sample D => vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal z.1) :=
    measurable_iff_comap_le.mpr ((le_iSup (fun r : {r : Level // r ≤ q} =>
      MeasurableSpace.comap (fun z : Sample D => vectorMeasureState D.profile.val D.β
        (oldTime D) (oldTimeBound D) (r.val:ℝ).toNNReal z.1) inferInstance) ⟨q,le_rfl⟩).trans le_sup_right)
  exact hK.comp (hp.prodMk hx)

theorem physicalRestartSpinMean_condExp_observed (D : Trial) (d : Configuration D.N → ℝ)
    (q : Level) :
    (physicalLaw D)[(fun z => d z.2) | observedPast D q] =ᵐ[physicalLaw D] physicalRestartSpinMean D d q := by
  let : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hBG : brownianPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le D.N (q:ℝ).toNNReal
  let : IsFiniteMeasure ((physicalLaw D).trim hBG) := isFiniteMeasure_trim hBG
  have hOB := observedPast_le_nativeBrownianPast D q
  have hB : (physicalLaw D)[(fun z => d z.2) | brownianPast D q] =ᵐ[physicalLaw D]
      physicalRestartSpinMean D d q := by
    refine (vectorConditionalTerminalSpinKernel_condExp D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) q d).trans ?_
    filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val
      D.β (oldTime D) D.s (oldTimeBound D) q] with z hz
    rw [hz]
    rfl
  refine (condExp_condExp_of_le (μ := physicalLaw D) (f := fun z : Sample D => d z.2) hOB hBG).symm.trans ?_
  refine (condExp_congr_ae hB).trans (.of_eq ?_)
  exact condExp_of_stronglyMeasurable (hOB.trans hBG)
    (measurable_physicalRestartSpinMean_observed D d q).stronglyMeasurable
    (integrable_condExp.congr hB)

private theorem rawCompatibleSpinMean_le_ambient {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : X.IsCompatible a) :
    X.entry ⊔ elapsedFieldPrefix X a q ≤ m := by
  apply sup_le hX.2.2.2.1
  refine iSup_le fun u => ?_
  exact ((measurable_pi_apply (⟨u.val,u.property.1⟩ : {r : Level // a ≤ r})).comp
    hX.2.2.2.2.1.fst).comap_le

private theorem measurable_physicalRestartSpinMean_raw {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hq : a ≤ q) (hX : X.IsCompatible a)
    (d : Configuration D.N → ℝ) :
    Measurable[X.entry ⊔ elapsedFieldPrefix X a q] (fun ω => physicalRestartSpinMean D d q (X.sample ω)) := by
  have h := (measurable_physicalRestartSpinMean_observed D d q).comp (comap_measurable X.sample)
  rw [← entryPast_sup_elapsedFieldPrefix X hq] at h
  exact h.mono (sup_le_sup_right hX.2.2.1 _) le_rfl

theorem physicalRestartSpinMean_bound (D : Trial) (d : Configuration D.N → ℝ) (B : ℝ)
    (hd : ∀ σ, ‖d σ‖ ≤ B) (q : Level) (z : Sample D) :
    ‖physicalRestartSpinMean D d q z‖ ≤ B := by
  let K := pinRestartSpin D z.1.1 q
    (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal z.1)
  have : IsProbabilityMeasure K := by unfold K pinRestartSpin; infer_instance
  simpa only [physicalRestartSpinMean,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := K) (.of_forall hd)

theorem continuous_pinRestartSpinMean_along_path (D : Trial) (hρ : 0 < D.ρ) (p : Couplings D.N × ℝ)
    (d : Configuration D.N → ℝ) (x : Level → Field D.N) (hx : Continuous x) :
    Continuous (fun q => ∫ σ, d σ ∂pinRestartSpin D p q (x q)) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hβ : D.β ≠ 0 := D.positiveBeta.ne'
  let η := Real.sqrt ((1 - oldTime D) * D.β^2)
  have hη : η ≠ 0 := (Real.sqrt_pos.2 (mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ))).ne'
  let A := standardSKOffDiagonalModel D.N D.β (oldTime D) hβ ht
  let g : AnisotropicDisorder D.N := WithLp.toLp 2 (fun e =>
    (standardSKCouplingEquiv D.N e).elim p.1 (fun _ => 0))
  let p₀ : Couplings D.N × ℝ := (p.1, 0)
  have hg : standardSKOffDiagonalCompression g = p₀ := by
    apply Prod.ext
    · funext e
      change (standardSKCouplingEquiv D.N ⟨e.1, e.2.le⟩).elim p.1 (fun _ => 0) = p.1 e
      simp [standardSKCouplingEquiv, e.2]
    · rfl
  let restart (q : Level) (W : VectorWienerPath D.N) :=
    vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      η q ((p₀, x q), W) (1 - (q : ℝ))
  have hpath (q : Level) (W : VectorWienerPath D.N) :
      restart q W = η • anisotropicRestartNoiseStatePath A D.profile.val q
        ((g, η⁻¹ • x q), W) (1 - (q : ℝ)) := by
    have hr : 1-(q:ℝ) ∈ Icc (0:ℝ) (vectorRestartHorizon q) := by
      rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
      exact ⟨sub_nonneg.mpr q.property.2, le_rfl⟩
    have he := standardSKOffDiagonalRestartNoiseState D.profile.val D.β (oldTime D)
      hβ ht q g (η⁻¹ • x q) W _ hr
    change _ = vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      η q ((standardSKOffDiagonalCompression g, η • (η⁻¹ • x q)), W) (1 - (q : ℝ)) at he
    rw [hg, smul_smul, mul_inv_cancel₀ hη, one_smul] at he
    exact he.symm
  let f (y : VectorState D.N) := terminalMean (vectorTerminalExponent D.N D.β (oldTime D) y.1 y.2) d
  have hf : Continuous f := continuous_vectorTerminalMean_joint D.β (oldTime D) d
  have hmean (q : Level) : (∫ σ, d σ ∂pinRestartSpin D p q (x q)) =
      ∫ W, f (p₀, restart q W) ∂vectorWienerMeasure D.N := by
    unfold pinRestartSpin
    rw [cavityVectorEndpointSpinKernel_removeDiagonal]
    exact cavityVectorEndpointSpinKernel_mean D.profile.val D.β (oldTime D)
      (oldTimeBound D) q d (p₀, x q)
  simp_rw [hmean]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hqs
  let C := ∑ σ : Configuration D.N, |d σ|
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    have hm : Measurable (fun W : VectorWienerPath D.N => ((p₀, x (qs n)), W)) :=
      measurable_const.prodMk measurable_id
    exact (hf.measurable.comp ((measurable_cavityVectorEndpointAdvance
      D.profile.val D.β (oldTime D) (oldTimeBound D) (qs n)).comp hm)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact .of_forall fun W => terminalMean_bound _ d C (fun σ =>
      Finset.single_le_sum (fun τ _ => abs_nonneg (d τ)) (Finset.mem_univ σ))
  · exact .of_forall fun W => by
      simp_rw [hpath]
      have hd : Tendsto (fun n => 1 - (qs n : ℝ)) atTop (𝓝 (1 - (q : ℝ))) :=
        tendsto_const_nhds.sub ((continuous_subtype_val.tendsto q).comp hqs)
      have hrestart := tendsto_anisotropicRestartNoiseStatePath_level A D.profile.val g hqs
        ((hx.tendsto q |>.comp hqs).const_smul η⁻¹) W hd
        (fun n => ⟨sub_nonneg.mpr (qs n).property.2, le_rfl⟩) ⟨sub_nonneg.mpr q.property.2, le_rfl⟩
      exact (hf.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hrestart.const_smul η))

theorem physicalRestartSpinMean_continuous (D : Trial) (hρ : 0 < D.ρ)
    (d : Configuration D.N → ℝ) (z : Sample D) :
    Continuous (fun q => physicalRestartSpinMean D d q z) :=
  continuous_pinRestartSpinMean_along_path D hρ z.1.1 d _
    ((continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) z.1).comp
      (continuous_real_toNNReal.comp continuous_subtype_val))

theorem physicalRestartSpinMean_project {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) (hρ : 0 < D.ρ)
    (d : Configuration D.N → ℝ) (q : Level) (hq : a ≤ q) :
    (fun ω => physicalRestartSpinMean D d q (X.sample ω)) =ᵐ[(X.law : Measure Ω)]
      X.project a q (fun ω => d (X.sample ω).2) := by
  let P := (X.law : Measure Ω)
  let f (ω : Ω) := d (X.sample ω).2
  let g (r : Level) (ω : Ω) := physicalRestartSpinMean D d r (X.sample ω)
  let B := ∑ σ, ‖d σ‖
  have hBound (σ : Configuration D.N) : ‖d σ‖ ≤ B :=
    Finset.single_le_sum (fun σ _ => norm_nonneg (d σ)) (Finset.mem_univ σ)
  have hf : Measurable f := (measurable_of_finite d).comp hX.1.snd
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun ω => hBound (X.sample ω).2)
  have hRaw (r : Level) (hr : a ≤ r) :
      P[f | X.entry ⊔ elapsedFieldPrefix X a r] =ᵐ[P] g r :=
    condExp_elapsed_spin_of_native X hr hX ((observedPast_le_nativeBrownianPast D r).trans
      (vectorSpinPast_le D.N (r:ℝ).toNNReal)) d (physicalRestartSpinMean_condExp_observed D d r)
  exact (condExp_elapsed_of_continuous X a hX f hf hfi g B
    (fun r ω => physicalRestartSpinMean_bound D d B hBound r (X.sample ω))
    (.of_forall fun ω => physicalRestartSpinMean_continuous D hρ d (X.sample ω))
    (fun r hr => measurable_physicalRestartSpinMean_raw X a r hr hX d) hRaw q hq).symm

theorem physicalRestartSpinMean_martingale {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q)) (d : Configuration D.N → ℝ) :
    let p (q : Level) (ω : Ω) := physicalRestartSpinMean D d (max a q) (X.sample ω)
    Measurable (Function.uncurry p) ∧ (∀ ω, Continuous (fun q => p q ω)) ∧
      (∀ q, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (fun ω => d (X.sample ω).2)) ∧
      Martingale p F (X.law : Measure Ω).completion := by
  let P := (X.law : Measure Ω)
  let μ := P.completion
  let f (ω : Ω) := d (X.sample ω).2
  let p (q : Level) (ω : Ω) := physicalRestartSpinMean D d (max a q) (X.sample ω)
  let : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  have hpc (ω : Ω) : Continuous (fun q => p q ω) :=
    (physicalRestartSpinMean_continuous D hρ d (X.sample ω)).comp (continuous_const.max continuous_id)
  have hpr (q : Level) : Measurable[X.entry ⊔ elapsedFieldPrefix X a (max a q)] (p q) :=
    measurable_physicalRestartSpinMean_raw X a (max a q) (le_max_left _ _) hX d
  have hpm (q : Level) : Measurable (p q) :=
    (hpr q).mono (rawCompatibleSpinMean_le_ambient X a (max a q) hX) le_rfl
  have ha (q : Level) (hq : a ≤ q) : p q =ᵐ[P] X.project a q f := by
    simpa only [p,max_eq_right hq] using physicalRestartSpinMean_project X a hX hρ d q hq
  refine ⟨measurable_uncurry_of_continuous_of_measurable hpc hpm,hpc,ha,?_⟩
  have hMart := @martingale_condExp (NullMeasurableSpace Ω P) ℝ Level _ _ _ _ _
    (fun ω => f ω) F μ (IsFiniteMeasure.sigmaFiniteFiltration μ F)
  apply hMart.congr
  · intro q
    refine (hpr q).stronglyMeasurable.mono ?_
    rw [hF]
    unfold ElapsedExperiment.past augmentedPast
    split
    · exact le_sup_left
    · refine le_iInf fun r => ?_
      refine (sup_le_sup_left (iSup_le fun u => ?_) _).trans le_sup_left
      exact le_iSup_of_le ⟨u.val,u.property.1,u.property.2.trans r.property.le⟩ le_rfl
  · intro q
    have hh := (physicalRestartSpinMean_project X a hX hρ d (max a q) (le_max_left _ _)).symm
    unfold ElapsedExperiment.project at hh
    simp only [hF]
    filter_upwards [hh] with ω hω
    exact hω

end SKUpper
