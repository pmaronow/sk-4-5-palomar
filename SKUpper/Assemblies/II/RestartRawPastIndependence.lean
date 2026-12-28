module
public import SKUpper.Assemblies.II.RestartCompletedPastIndependence
public import SKUpper.Assemblies.II.RestartConditionETransfer
public import SKUpper.Statements.I.ObservedPastIdentificationParts
public import QuantitativePaper.VectorTiltedBrownian

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 750000

private theorem indep_comap_of_measurePreserving {Ω A : Type} [m : MeasurableSpace Ω]
    [mA : MeasurableSpace A] {P : Measure Ω} {Q : Measure A}
    {Y : Ω → A} (hY : MeasurePreserving Y P Q)
    {I G : MeasurableSpace A} (hI : I ≤ mA) (hG : G ≤ mA) (hi : Indep I G Q) :
    Indep (I.comap Y) (G.comap Y) P := by
  let : MeasurableSpace A := mA
  refine (Indep_iff _ _ _).2 fun S T hS hT => ?_
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS
  obtain ⟨V, hV, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hT
  have hmap (B : Set A) (hB : MeasurableSet[mA] B) : P (Y ⁻¹' B) = Q B := by
    rw [← Measure.map_apply hY.measurable hB, hY.map_eq]
  rw [← preimage_inter, hmap _ ((hI _ hU).inter (hG _ hV)), hmap _ (hI _ hU), hmap _ (hG _ hV)]
  exact (Indep_iff _ _ _).1 hi _ _ hU hV

private theorem observedPast_mono_of_inversion
    (hInv : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) : Monotone (observedPast D) := by
  intro q r hqr
  rw [(hInv D hρ q).1, (hInv D hρ r).1]
  exact MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono
    (Real.toNNReal_mono (show (q : ℝ) ≤ r from hqr)))

private theorem observedState_comap (D : Trial) (t : Level) :
    (inferInstance : MeasurableSpace (Field D.N)).comap
      (fun z : Sample D => vectorMeasureState D.profile.val D.β (oldTime D)
        (oldTimeBound D) (t : ℝ).toNNReal z.1) =
      (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap (elapsedField D t) := by
  let state (z : Sample D) := vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (t : ℝ).toNNReal z.1
  have hstate : state = (WithLp.toLp 2 : (Fin D.N → ℝ) → Field D.N) ∘ elapsedField D t := by
    funext z
    exact (WithLp.toLp_ofLp 2 (state z)).symm
  have helapsed : elapsedField D t = (WithLp.ofLp : Field D.N → (Fin D.N → ℝ)) ∘ state := rfl
  change (inferInstance : MeasurableSpace (Field D.N)).comap state =
    (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap (elapsedField D t)
  apply le_antisymm
  · exact hstate.symm ▸ ((WithLp.measurable_toLp 2 _).comp
      (comap_measurable (elapsedField D t))).comap_le
  · exact helapsed.symm ▸ ((WithLp.measurable_ofLp 2 _).comp
      (comap_measurable state)).comap_le

private theorem elapsedField_comap_le_observedPast (D : Trial) {t q : Level} (ht : t ≤ q) :
    (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap (elapsedField D t) ≤ observedPast D q := by
  unfold observedPast
  simp only [observedState_comap]
  exact (le_iSup (fun v : {u : Level // u ≤ q} =>
    (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap (elapsedField D v.val)) ⟨t, ht⟩).trans le_sup_right

theorem restartInnovationRawPastIndependenceV2_of_inversion
    (hInv : ObservedPastIdentificationObservationInversionStatement) :
    RestartInnovationRawPastIndependenceV2Statement := by
  intro D hρ Ω m X a hX q r haq hqr
  let P := (X.law : Measure Ω)
  let sample : Ω → Sample D := X.sample
  let future : Ω → (({t : Level // a ≤ t} → Fin D.N → ℝ) × Configuration D.N) :=
    X.futureRecord a
  let Y : Ω → VectorDisorderBrownianSample D.N := Prod.fst ∘ sample
  let K := disorderVectorBrownianIncrement (n := D.N) (q : ℝ).toNNReal (r : ℝ).toNNReal
  let B (t : Level) := vectorBrownianFiltration D.N ((t : ℝ).toNNReal)
  let G := X.entryPast a
  let F := (inferInstance :
    MeasurableSpace (({t : Level // a ≤ t} → Fin D.N → ℝ) × Configuration D.N)).comap future
  let U := ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap (fun ω => elapsedField D u.val (sample ω))
  let I := (inferInstance : MeasurableSpace (Field D.N)).comap (K ∘ Y)
  let : MeasurableSpace Ω := m
  have hqr' : (q : ℝ).toNNReal ≤ (r : ℝ).toNNReal :=
    Real.toNNReal_mono (show (q : ℝ) ≤ r from hqr.le)
  have hY : MeasurePreserving Y P
      (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) := by
    exact (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp ⟨hX.1, hX.2.1⟩
  have hK : Measurable[B r] K :=
    (stronglyAdapted_disorderVectorBrownian D.N (r : ℝ).toNNReal).measurable.sub
      ((stronglyAdapted_disorderVectorBrownian D.N (q : ℝ).toNNReal).measurable.mono
        ((vectorBrownianFiltration D.N).mono hqr') le_rfl)
  have hF : F ≤ m := hX.2.2.2.2.1.comap_le
  have hFr : Measurable[F] future := comap_measurable _
  have hUF : U ≤ F := by
    refine iSup_le fun u => ?_
    have hcoord : Measurable (fun z : ({t : Level // a ≤ t} → Fin D.N → ℝ) × Configuration D.N =>
        z.1 ⟨u.val, u.property.1⟩) := (measurable_pi_apply _).comp measurable_fst
    exact (hcoord.comp hFr).comap_le
  have hobs (t : Level) : (observedPast D t).comap X.sample = (B t).comap Y := by
    rw [(hInv D hρ t).1]
    dsimp only [brownianPast, vectorSpinPast, B, Y, sample]
    rw [MeasurableSpace.comap_comp]
  have hi : I ≤ G ⊔ F := by
    calc
      I ≤ (B r).comap Y := by
        dsimp only [I]
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hK.comap_le
      _ = (observedPast D r).comap X.sample := (hobs r).symm
      _ ≤ G ⊔ F := by
        unfold observedPast
        simp only [observedState_comap, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
        refine sup_le ?_ (iSup_le fun u => ?_)
        · exact (MeasurableSpace.comap_mono (le_sup_left : _ ≤ observedPast D a)).trans le_sup_left
        · by_cases hua : u.val ≤ a
          · exact (MeasurableSpace.comap_mono
              (elapsedField_comap_le_observedPast D hua)).trans le_sup_left
          · have hau : a ≤ u.val := le_of_not_ge hua
            have hcoord : Measurable (fun z :
                ({t : Level // a ≤ t} → Fin D.N → ℝ) × Configuration D.N => z.1 ⟨u.val, hau⟩) :=
              (measurable_pi_apply _).comp measurable_fst
            rw [MeasurableSpace.comap_comp]
            exact (hcoord.comp hFr).comap_le.trans le_sup_right
  have hGU : G ⊔ U ≤ (B q).comap Y := by
    rw [← hobs q]
    refine sup_le ?_ (iSup_le fun u => ?_)
    · exact MeasurableSpace.comap_mono (observedPast_mono_of_inversion hInv D hρ haq)
    · change (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap
        (elapsedField D u.val ∘ X.sample) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (elapsedField_comap_le_observedPast D u.property.2)
  have hcanonical := indep_disorderVectorBrownianIncrement_filtration_tilted (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) _ _ hqr'
  have hpull := indep_comap_of_measurePreserving hY
    (hK.comap_le.trans ((vectorBrownianFiltration D.N).le _))
    ((vectorBrownianFiltration D.N).le _) hcanonical
  rw [MeasurableSpace.comap_comp] at hpull
  have hraw : Indep I (G ⊔ U) P := indep_of_indep_of_le_right hpull hGU
  have hCondition (S : Set Ω) (hS : MeasurableSet[F] S) :
      P[S.indicator (fun _ => (1 : ℝ)) | X.entry] =ᵐ[P] P[S.indicator (fun _ => (1 : ℝ)) | G] := by
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS
    have he : elapsedIndicator (X.futureRecord a ⁻¹' T) =
        (X.futureRecord a ⁻¹' T).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : ω ∈ X.futureRecord a ⁻¹' T <;> simp [elapsedIndicator, h]
    rw [← he]
    exact hX.2.2.2.2.2 T hT
  have h := indep_enlarged_entry_of_condExp_future P hX.2.2.1 hX.2.2.2.1 hF hUF hi hCondition hraw
  have hEq : (fun ω => X.innovation a r ω - X.innovation a q ω) = K ∘ Y := by
    funext ω
    simp only [ElapsedExperiment.innovation, max_eq_right haq, max_eq_right (haq.trans hqr.le),
      K, Y, Function.comp_apply, disorderVectorBrownianIncrement]
    abel
  rw [hEq]
  exact h

theorem restartInnovationCompletedPastIndependenceV2_of_inversion
    (hInv : ObservedPastIdentificationObservationInversionStatement) :
    RestartInnovationCompletedPastIndependenceV2Statement :=
  restartInnovationCompletedPastIndependenceV2_of_raw
    (restartInnovationRawPastIndependenceV2_of_inversion hInv)

end SKUpper
