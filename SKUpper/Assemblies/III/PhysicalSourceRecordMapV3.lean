module
public import SKUpper.Statements.III.PhysicalSourceEndpointV3
public import SKUpper.Marked.Projection

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SKUpper
open QuantitativePaper FourPapersCommon FiniteTerminalGenealogy

private theorem measurable_bind_record {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (F : A → Measure B) (hF : Measurable F) (hP : ∀ a, IsProbabilityMeasure (F a)) :
    Measurable (fun a => (F a).map (Prod.mk a)) := by
  let k : Kernel A B := ⟨F, hF⟩
  have : IsMarkovKernel k := ⟨hP⟩
  have he (a : A) : (Kernel.id ×ₖ k) a = (F a).map (Prod.mk a) := by
    ext s hs
    rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
    rfl
  rw [show (fun a => (F a).map (Prod.mk a)) = ⇑(Kernel.id ×ₖ k) from (funext he).symm]
  exact (Kernel.id ×ₖ k).measurable

theorem map_bind_record {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] (μ : Measure A) (F : A → Measure B)
    (G : C → Measure E) (f : A → C) (g : B → E) (hf : Measurable f) (hg : Measurable g)
    (hF : Measurable F) (hG : Measurable G) (pF : ∀ a, IsProbabilityMeasure (F a))
    (pG : ∀ c, IsProbabilityMeasure (G c)) (h : ∀ a, (F a).map g = G (f a)) :
    (μ.bind (fun a => (F a).map (Prod.mk a))).map (Prod.map f g) =
      (μ.map f).bind (fun c => (G c).map (Prod.mk c)) := by
  have hmF := measurable_bind_record F hF pF
  have hmG := measurable_bind_record G hG pG
  have hfg : Measurable (Prod.map f g) := hf.prodMap hg
  ext s hs
  have hm : Measurable (fun c => ((G c).map (Prod.mk c)) s) :=
    (Measure.measurable_coe hs).comp hmG
  rw [Measure.map_apply hfg hs, Measure.bind_apply (hfg hs) hmF.aemeasurable,
    Measure.bind_apply hs hmG.aemeasurable, lintegral_map hm hf]
  apply lintegral_congr
  intro a
  rw [Measure.map_apply measurable_prodMk_left (hfg hs),
    Measure.map_apply measurable_prodMk_left hs, ← h a,
    Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

private def sourceRetainedRecord (D : Trial) (color : Fin 2) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) →
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) T →
      Records (VectorBrownianSample D.N) (Configuration D.N) T
  | _, .leaf => sourcePhysicalSpin D color
  | _, .advance T => Prod.map (sourceRetainedWiener D color) (sourceRetainedRecord D color T)
  | _, .fork T U => Prod.map (sourceRetainedRecord D color T) (sourceRetainedRecord D color U)

private theorem measurable_sourceRetainedWiener (D : Trial) (color : Fin 2) :
    Measurable (sourceRetainedWiener D color) :=
  Measurable.of_eval fun i => measurable_pi_apply (sourceRetainedSite D color i)

private theorem measurable_sourceRetainedField (D : Trial) (color : Fin 2) :
    Measurable (sourceRetainedField D color) :=
  Measurable.of_eval fun i => measurable_pi_apply (sourceRetainedSite D color i)

private theorem measurable_sourceRetainedDisorder (D : Trial) (color : Fin 2) :
    Measurable (sourceRetainedDisorder D color) :=
  Measurable.of_eval fun e => measurable_pi_apply
    (⟨(sourceRetainedSite D color e.val.1, sourceRetainedSite D color e.val.2),
      sourceRetainedSite_strictMono D color e.property⟩ : Edge ((D.N - 1) + 2))

private theorem measurable_sourceRetainedRecord (D : Trial) (color : Fin 2) {d : ℕ}
    (T : FiniteTerminalGenealogy d) : Measurable (sourceRetainedRecord D color T) := by
  induction T with
  | leaf => exact measurable_of_finite _
  | advance T ih => exact (measurable_sourceRetainedWiener D color).prodMap ih
  | fork T U ihT ihU => exact ihT.prodMap ihU

private theorem sourceRetainedRecord_spinAt (D : Trial) (color : Fin 2) {d : ℕ}
    (T : FiniteTerminalGenealogy d) (i : SpinAddress T)
    (u : Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) T) :
    spinAt (E := VectorBrownianSample D.N) i (sourceRetainedRecord D color T u) =
      sourcePhysicalSpin D color (spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) i u) := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih i u.2
  | fork T U ihT ihU =>
    cases i with
    | inl i => exact ihT i u.1
    | inr i => exact ihU i u.2

private theorem sourceRetained_edgeField (D : Trial) (color : Fin 2)
    (hc : ∀ i r, (sourceEndpointRow D color).clock (sourceRetainedSite D color i) r =
      (physicalRow D).clock i r) (a b : Level)
    (x : Fin ((D.N - 1) + 2) → ℝ) (w : VectorBrownianSample ((D.N - 1) + 2)) :
    sourceRetainedField D color (edgeField (sourceEndpointRow D color) a x w b) =
      edgeField (physicalRow D) a (sourceRetainedField D color x) (sourceRetainedWiener D color w) b := by
  funext i
  simp only [sourceRetainedField, sourceRetainedWiener, edgeField, hc]

private theorem sourceRetained_continuation (D : Trial) (color : Fin 2)
    (q : ℕ → Level) (hq : Antitone q)
    (hS : Marked.RecordKernelsOn (sourceEndpointRow D color) q)
    (hR : Marked.RecordKernelsOn (physicalRow D) q)
    (hc : ∀ i r, (sourceEndpointRow D color).clock (sourceRetainedSite D color i) r =
      (physicalRow D).clock i r)
    (hG : ∀ g x, (rowGibbs (sourceEndpointRow D color) g x).map (sourcePhysicalSpin D color) =
      rowGibbs (physicalRow D) (sourceRetainedDisorder D color g) (sourceRetainedField D color x))
    (hE : ∀ g x (a b : Level), a ≤ b →
      (freshEdge (sourceEndpointRow D color) g a b x).map (sourceRetainedWiener D color) =
        freshEdge (physicalRow D) (sourceRetainedDisorder D color g) a b (sourceRetainedField D color x))
    {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings ((D.N - 1) + 2))
    (x : Fin ((D.N - 1) + 2) → ℝ) :
    (treeContinuation (sourceEndpointRow D color) g q T x).map (sourceRetainedRecord D color T) =
      treeContinuation (physicalRow D) (sourceRetainedDisorder D color g) q T (sourceRetainedField D color x) := by
  induction T generalizing x with
  | leaf => exact hG g x
  | fork T U ihT ihU =>
    have := (hS T).2 g x
    have := (hS U).2 g x
    simp only [treeContinuation, sourceRetainedRecord]
    rw [← Measure.map_prod_map _ _ (measurable_sourceRetainedRecord D color T)
      (measurable_sourceRetainedRecord D color U), ihT, ihU]
  | @advance d T ih =>
    let a := q (d + 1)
    let b := q d
    let f := sourceRetainedWiener D color
    let S := sourceEndpointRow D color
    let R := physicalRow D
    let g' := sourceRetainedDisorder D color g
    let x' := sourceRetainedField D color x
    let F := fun w => treeContinuation S g q T (edgeField S a x w b)
    let G := fun w => treeContinuation R g' q T (edgeField R a x' w b)
    have hF : Measurable F := (hS T).1.comp (measurable_const.prodMk
      ((measurable_edgeField_fixed S a b).comp (measurable_const.prodMk measurable_id)))
    have hG' : Measurable G := (hR T).1.comp (measurable_const.prodMk
      ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)))
    have hh (w) : (F w).map (sourceRetainedRecord D color T) = G (f w) := by
      dsimp only [F, G]
      rw [ih, sourceRetained_edgeField D color hc]
    simp only [treeContinuation, sourceRetainedRecord]
    rw [map_bind_record _ F G f _ (measurable_sourceRetainedWiener D color)
      (measurable_sourceRetainedRecord D color T) hF hG' (fun _ => (hS T).2 _ _)
      (fun _ => (hR T).2 _ _) hh, hE g x a b (hq (Nat.le_succ d))]

theorem sourceEndpoint_retainedClock (D : Trial) (color : Fin 2) (i : Fin D.N) (q : Level) :
    (sourceEndpointRow D color).clock (sourceRetainedSite D color i) q = (physicalRow D).clock i q := by
  by_cases hi : i.val < D.N - 1
  · simp [sourceEndpointRow, sourceRetainedSite, twoProbeRow, physicalRow, hi]
  · have h1 : (sourceParameter 1 : Level) = 1 := projIcc_of_mem zero_le_one (by simp)
    fin_cases color <;> simp [sourceRetainedSite, hi, sourceEndpointRow, twoProbeRow, physicalRow,
      probeSite, sourceAxis, h1, Function.update]

theorem physicalSourceRow_admissible (D : Trial) : AdmissibleRow (physicalRow D) := by
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, D.profile.property, ?_, ?_⟩
  · intro e
    exact div_nonneg (mul_nonneg (sq_nonneg _) ht) (Nat.cast_nonneg D.N)
  · intro i
    have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    refine ⟨by simp [physicalRow], fun _ _ h => mul_le_mul_of_nonneg_left h hs, ?_⟩
    exact ⟨_, (lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp hL⟩

theorem physicalSourceSpectatorTreeV3_of_deps
    (hlimit : RowLimitStatement) (hrow : RowKernelStatement)
    (hroot : PhysicalSourceSpectatorRootV3Statement)
    (hKernels : PhysicalSourceSpectatorKernelsV3Statement) : PhysicalSourceSpectatorTreeV3Statement := by
  intro D K tag hD l G color
  let S := sourceEndpointRow D color
  let R := physicalRow D
  let q := G.level
  let T := G.tree
  have hAS : AdmissibleRow S := (hlimit.2 D K tag hD.2.1 hD.2.2).1 _
  have hAR : AdmissibleRow R := physicalSourceRow_admissible D
  have hS : Marked.RecordKernelsOn S q := Marked.recordKernelsOn_of_rowKernel S q hrow hAS G.schedule.2.1 G.schedule.1
  have hR : Marked.RecordKernelsOn R q := Marked.recordKernelsOn_of_rowKernel R q hrow hAR G.schedule.2.1 G.schedule.1
  let f := sourceRetainedDisorder D color
  let g := sourceRetainedRecord D color T
  have hf := measurable_sourceRetainedDisorder D color
  have hg := measurable_sourceRetainedRecord D color T
  let F := fun u => treeContinuation S u q T 0
  let B := fun v => treeContinuation R v q T 0
  have hF : Measurable F := (hS T).1.comp (measurable_id.prodMk measurable_const)
  have hB : Measurable B := (hR T).1.comp (measurable_id.prodMk measurable_const)
  have hproj (u) : (F u).map g = B (f u) :=
    sourceRetained_continuation D color q G.schedule.1 hS hR (sourceEndpoint_retainedClock D color)
      (fun u x => (hKernels D K tag hD color u x).1)
      (fun u x a b hab => (hKernels D K tag hD color u x).2 a b hab) T u 0
  have hRaw : (rawLaw S q T).map (Prod.map f g) = rawLaw R q T := by
    rw [rawLaw, rawLaw, map_bind_record _ F B f g hf hg hF hB (fun _ => (hS T).2 _ _)
      (fun _ => (hR T).2 _ _) hproj, hroot D K tag hD color]
  let spin := fun (y : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) T)
    (i : Fin l) => spinAt (E := VectorBrownianSample D.N) (G.labels i) y.2
  have hspin : Measurable spin := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin T (G.labels i)).comp measurable_snd
  change (rawLaw S q T).map _ = (rawLaw R q T).map spin
  rw [← hRaw, Measure.map_map hspin (hf.prodMap hg)]
  congr 1
  funext y i
  exact (sourceRetainedRecord_spinAt D color T (G.labels i) y.2).symm

end SKUpper
