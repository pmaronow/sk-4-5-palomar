module
public import SKUpper.Assemblies.VI.ReservedPhysicalTriplePrefixV4
public import SKUpper.MarkedAdapters.ObservedPathPrefixV2
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper.Route
open Marked

private def rowSpineLaw {m : ℕ} (R : CascadeRow m) (r : Level) : Measure (ObservedPrefixState m) :=
  (rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 r (g,0))

private theorem rowSpineLaw_extend {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b : Level} (hab : a ≤ b) :
    rowSpineLaw R b = (rowSpineLaw R a).bind (rowObservedPrefixKernel R a b) := by
  have hK : Measurable (fun g : Couplings m => rowObservedPrefixKernel R 0 a (g,0)) :=
    (rowObservedPrefixKernel R 0 a).measurable.comp (measurable_id.prodMk measurable_const)
  unfold rowSpineLaw
  rw [Measure.bind_bind hK.aemeasurable (rowObservedPrefixKernel R a b).measurable.aemeasurable]
  apply Measure.bind_congr_right
  exact Filter.Eventually.of_forall fun g => by
    change rowObservedPrefixKernel R 0 b (g,0) =
      (rowObservedPrefixKernel R 0 a (g,0)).bind (rowObservedPrefixKernel R a b)
    rw [← Kernel.comp_apply, rowObservedPrefixKernel_comp rowPathCompositionV3 R hR 0 a b a.property.1 hab]

private theorem preserve_observedField {m : ℕ} (R : CascadeRow m) {a b r : Level} (hr : r ≤ a)
    (z : ObservedPrefixState m) (w : VectorBrownianSample m) :
    (sampleObservedPrefix R a b z w).2 r = z.2 r := by
  simp [sampleObservedPrefix, extendObservedPrefix, hr.not_gt]

private theorem rowSpineLaw_map_step {m : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (hR : AdmissibleRow R) {a b : Level} (hab : a ≤ b)
    (decode : A → Couplings m × (Fin m → ℝ)) (hDecode : Measurable decode)
    (record : ObservedPrefixState m → A) (hRecord : Measurable record)
    (hState : ∀ z, decode (record z) = (z.1,z.2 a))
    (hPast : ∀ z w, record (sampleObservedPrefix R a b z w) = record z) :
    (rowSpineLaw R b).map (fun z => (record z,z.2 b)) =
      ((rowSpineLaw R a).map record).bind
        (fun t => (edgeEndpoint R (decode t).1 a b (decode t).2).map (Prod.mk t)) := by
  let κ := rowObservedPrefixKernel R a b
  let read := fun z : ObservedPrefixState m => (record z,z.2 b)
  have hRead : Measurable read := hRecord.prodMk ((measurable_pi_apply b).comp measurable_snd)
  let E := fun t : A => edgeEndpoint R (decode t).1 a b (decode t).2
  have hRest := normalizedRowLawsV3.2.2 m R hR
  have hE : Measurable E := hRest.1.comp
    (hDecode.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk hDecode.snd)))
  have hMarkov (t : A) : IsProbabilityMeasure (E t) :=
    (hRest.2 (decode t).1 a b (decode t).2 hab).1
  rw [rowSpineLaw_extend R hR hab, map_bind_measurable _ κ.measurable hRead,
    bind_map_measurable _ hRecord (measurable_tag hE hMarkov)]
  apply Measure.bind_congr_right
  exact Filter.Eventually.of_forall fun z => by
    change (κ z).map read = (E (record z)).map (Prod.mk (record z))
    have hSample : Measurable (sampleObservedPrefix R a b z) :=
      (measurable_sampleObservedPrefix R a b).comp measurable_prodMk_left
    rw [show κ z = (freshEdge R z.1 a b (z.2 a)).map (sampleObservedPrefix R a b z) from
      rowObservedPrefixKernel_apply R hR a b z, Measure.map_map hRead hSample]
    unfold E
    rw [hState]
    let field := fun w => edgeField R a (z.2 a) w b
    have hField : Measurable field := (measurable_edgeField_fixed R a b).comp measurable_prodMk_left
    change _ = ((freshEdge R z.1 a b (z.2 a)).map field).map (Prod.mk (record z))
    rw [Measure.map_map measurable_prodMk_left hField]
    congr 1
    funext w
    exact Prod.ext (hPast z w) (sampleObservedPrefix_endpoint R hab z w)

private theorem rowSpineLaw_map_entrance (D : Trial) (q : Level) :
    (rowSpineLaw (physicalRow D) q).map (fun z => (z.1,z.2 q)) = physicalSourceForkState D q := by
  let R := physicalRow D
  let K := fun g : Couplings D.N => rowObservedPrefixKernel R 0 q (g,0)
  let read := fun z : ObservedPrefixState D.N => (z.1,z.2 q)
  have hK : Measurable K :=
    (rowObservedPrefixKernel R 0 q).measurable.comp (measurable_id.prodMk measurable_const)
  have hRead : Measurable read := measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd)
  change ((rowRoot R).bind K).map read = _
  rw [map_bind_measurable _ hK hRead]
  change _ = (rowRoot R).bind (fun g => (edgeEndpoint R g 0 q 0).map (Prod.mk g))
  apply Measure.bind_congr_right
  exact Filter.Eventually.of_forall fun g => by
    have hSample : Measurable (sampleObservedPrefix R 0 q (g,0)) :=
      (measurable_sampleObservedPrefix R 0 q).comp measurable_prodMk_left
    change (rowObservedPrefixKernel R 0 q (g,0)).map read = (edgeEndpoint R g 0 q 0).map (Prod.mk g)
    rw [rowObservedPrefixKernel_apply R (physicalSourceRow_admissible D), Measure.map_map hRead hSample]
    let field := fun w => edgeField R 0 0 w q
    have hField : Measurable field := (measurable_edgeField_fixed R 0 q).comp measurable_prodMk_left
    change _ = ((freshEdge R g 0 q 0).map field).map (Prod.mk g)
    rw [Measure.map_map measurable_prodMk_left hField]
    congr 1
    funext w
    exact Prod.ext rfl (sampleObservedPrefix_endpoint R q.property.1 (g,0) w)

theorem nativeObservedSpine_triplePrefixLaw (D : Trial) {q o f : Level} (hqo : q ≤ o) (hof : o ≤ f) :
    ((rowRoot (physicalRow D)).bind (fun g => rowObservedPrefixKernel (physicalRow D) 0 1 (g,0))).map
      (fun z : ObservedPrefixState D.N => (((z.1,z.2 q),z.2 o),z.2 f)) =
      reservedTriplePrefixRowLawV4 D q o f := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let read₁ := fun z : ObservedPrefixState D.N => (z.1,z.2 q)
  let read₂ := fun z : ObservedPrefixState D.N => (read₁ z,z.2 o)
  let read₃ := fun z : ObservedPrefixState D.N => (read₂ z,z.2 f)
  have h₁ : Measurable read₁ := measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd)
  have h₂ : Measurable read₂ := h₁.prodMk ((measurable_pi_apply o).comp measurable_snd)
  have h₃ : Measurable read₃ := h₂.prodMk ((measurable_pi_apply f).comp measurable_snd)
  have hTwo : (rowSpineLaw R o).map read₂ = reservedPrefixRowLawV4 D q o := by
    change (rowSpineLaw R o).map (fun z => (read₁ z,z.2 o)) = _
    rw [rowSpineLaw_map_step R hR hqo id measurable_id read₁ h₁ (fun _ => rfl) (fun z w =>
      Prod.ext rfl (preserve_observedField R le_rfl z w)), rowSpineLaw_map_entrance D q]
    rfl
  have hThree : (rowSpineLaw R f).map read₃ = reservedTriplePrefixRowLawV4 D q o f := by
    change (rowSpineLaw R f).map (fun z => (read₂ z,z.2 f)) = _
    rw [rowSpineLaw_map_step R hR hof (fun z : ReservedPrefixRecordV4 D => (z.1.1,z.2))
      (measurable_fst.fst.prodMk measurable_snd) read₂ h₂ (fun _ => rfl) (fun z w =>
        Prod.ext (Prod.ext rfl (preserve_observedField R hqo z w)) (preserve_observedField R le_rfl z w)), hTwo]
    rfl
  change (rowSpineLaw R 1).map read₃ = _
  rw [← hThree, rowSpineLaw_extend R hR f.property.2,
    map_bind_measurable _ (rowObservedPrefixKernel R f 1).measurable h₃]
  have hPush (z : ObservedPrefixState D.N) : (rowObservedPrefixKernel R f 1 z).map read₃ =
      Measure.dirac (read₃ z) := by
    have hSample : Measurable (sampleObservedPrefix R f 1 z) :=
      (measurable_sampleObservedPrefix R f 1).comp measurable_prodMk_left
    rw [rowObservedPrefixKernel_apply R hR, Measure.map_map h₃ hSample]
    have hPast : read₃ ∘ sampleObservedPrefix R f 1 z = fun _ => read₃ z := by
      funext w
      exact Prod.ext (Prod.ext (Prod.ext rfl (preserve_observedField R (hqo.trans hof) z w))
        (preserve_observedField R hof z w)) (preserve_observedField R le_rfl z w)
    rw [hPast, Measure.map_const]
    let _ := (normalizedRowLawsV3.1 D.N R hR).2.2.2.2.1 z.1 f 1 (z.2 f) f.property.2
    rw [measure_univ, one_smul]
  simp_rw [hPush]
  change (rowSpineLaw R f).bind (Measure.dirac ∘ read₃) = _
  rw [← bind_map_measurable _ h₃ Measure.measurable_dirac, Measure.bind_dirac]

end SKUpper.Route
