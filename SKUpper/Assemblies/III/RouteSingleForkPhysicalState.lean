module
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Definitions.Local.III.SourcePhysicalEndpoint
public import SKUpper.Native.PhysicalSourceNativeAction
public import SKUpper.MarkedAdapters.NativeThermalRawLawV3
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
public import SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
public import SKUpper.Assemblies.III.PhysicalSourceNativeEdgeV3
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Kernel.Composition.Lemmas

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SKUpper
open FourPapersCommon QuantitativePaper QuantitativeFollowup FiniteTerminalGenealogy Marked

theorem physicalSummand_map_spins {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (anchor mate : Fin k) :
    (physicalSummandLaw D X anchor mate).map (fun y => y.2.1) =
      physicalSpinsLaw D X.history.original := by
  let G := X.history.original
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original anchor else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original anchor, X.original mate)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  change ((rawLaw R G.level G.tree).map read).map _ = _
  rw [Measure.map_map measurable_snd.fst hread]
  rfl

theorem physicalSourceMoment_eq_spinIntegral {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (anchor mate : Fin k)
    (F : (Fin X.arity → Configuration D.N) → ℝ) :
    physicalSourceMoment D X anchor mate F =
      ∫ σ, F σ * physicalRawPair D X.history.original X.first σ *
        physicalRawPair D X.history.original X.second σ ∂physicalSpinsLaw D X.history.original := by
  rw [← physicalSummand_map_spins X anchor mate,
    integral_map measurable_snd.fst.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  rfl

namespace RouteSingleForkPhysicalState

abbrev SpinPair (m : ℕ) := Configuration m × Configuration m

abbrev Entrance (m : ℕ) := SpinPair m × RowEntrance m

def advance (D : Trial) (a b : Level) : Kernel (Entrance D.N) (Entrance D.N) :=
  Kernel.id ∥ₖ Marked.rowFieldEndpointV3 (physicalRow D) a b

theorem endpoint_markov (D : Trial) (a b : Level) (hab : a ≤ b) :
    IsMarkovKernel (Marked.rowFieldEndpointV3 (physicalRow D) a b) := by
  refine ⟨fun x => ?_⟩
  rw [Marked.rowFieldEndpointV3_apply _ (physicalSourceRow_admissible D) _ _ hab]
  have hP : IsProbabilityMeasure (edgeEndpoint (physicalRow D) x.1 a b x.2) :=
    ((Marked.normalizedRowLawsV3.2.2 D.N (physicalRow D)
      (physicalSourceRow_admissible D)).2 x.1 a b x.2 hab).1
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_const.prodMk measurable_id).aemeasurable).2 hP

theorem advance_markov (D : Trial) (a b : Level) (hab : a ≤ b) :
    IsMarkovKernel (advance D a b) := by
  let := endpoint_markov D a b hab
  unfold advance
  infer_instance

theorem advance_comp (D : Trial) (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) :
    advance D b c ∘ₖ advance D a b = advance D a c := by
  let := endpoint_markov D a b hab
  let := endpoint_markov D b c hbc
  rw [advance, advance, advance, Kernel.parallelComp_comp_parallelComp, Kernel.id_comp,
    Marked.rowFieldEndpointV3_comp _ (physicalSourceRow_admissible D) _ _ _ hab hbc]

def entranceLaw (D : Trial) (q : Level) : Measure (RowEntrance D.N) :=
  rowFieldEndpointV3 (physicalRow D) 0 q ∘ₘ
    (rowRoot (physicalRow D)).map (fun g => (g,0))

theorem entranceLaw_probability (D : Trial) (q : Level) :
    IsProbabilityMeasure (entranceLaw D q) := by
  let := endpoint_markov D 0 q q.property.1
  let := (normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).1
  have : IsProbabilityMeasure ((rowRoot (physicalRow D)).map (fun g => (g,0))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMk measurable_const).aemeasurable).2 inferInstance
  unfold entranceLaw
  infer_instance

theorem entrance_transport (D : Trial) (a b : Level) (hab : a ≤ b) :
    entranceLaw D b = rowFieldEndpointV3 (physicalRow D) a b ∘ₘ entranceLaw D a := by
  rw [entranceLaw, entranceLaw, Measure.comp_assoc,
    rowFieldEndpointV3_comp _ (physicalSourceRow_admissible D) _ _ _ a.property.1 hab]

def child (D : Trial) (q z : Level) : Kernel (RowEntrance D.N) (SpinPair D.N) :=
  thermalPairFromV3 (physicalRow D) z ∘ₖ rowFieldEndpointV3 (physicalRow D) q z

theorem child_markov (D : Trial) (q z : Level) (hqz : q ≤ z) : IsMarkovKernel (child D q z) := by
  let := endpoint_markov D q z hqz
  let := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) z
  unfold child thermalPairFromV3
  infer_instance

theorem child_transport (D : Trial) (a b z : Level) (hab : a ≤ b) (hbz : b ≤ z) :
    child D a z = child D b z ∘ₖ rowFieldEndpointV3 (physicalRow D) a b := by
  rw [child, child, Kernel.comp_assoc,
    rowFieldEndpointV3_comp _ (physicalSourceRow_admissible D) _ _ _ hab hbz]

def defect (D : Trial) (z : Level) (σ : SpinPair D.N) : ℝ :=
  overlap D.N σ.1 σ.2 - expectedSelfOverlap D z

def childMean (D : Trial) (q z : Level) (x : RowEntrance D.N) : ℝ :=
  ∫ σ, defect D z σ ∂child D q z x

theorem childMean_measurable (D : Trial) (q z : Level) : Measurable (childMean D q z) :=
  ((measurable_of_finite (defect D z)).stronglyMeasurable.integral_kernel
    (κ := child D q z)).measurable

theorem defect_abs_le (D : Trial) (z : Level) (σ : SpinPair D.N) : |defect D z σ| ≤ 2 := by
  have hO := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize σ.1 σ.2)
  have hE : 0 ≤ expectedSelfOverlap D z ∧ expectedSelfOverlap D z ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) z
  rw [abs_le]
  dsimp only [defect]
  constructor <;> linarith [hO.1, hO.2, hE.1, hE.2]

theorem childMean_transport (D : Trial) (a b z : Level) (hab : a ≤ b) (hbz : b ≤ z)
    (x : RowEntrance D.N) :
    childMean D a z x =
      ∫ y, childMean D b z y ∂rowFieldEndpointV3 (physicalRow D) a b x := by
  let := endpoint_markov D a b hab
  let := child_markov D b z hbz
  unfold childMean
  rw [child_transport D a b z hab hbz]
  apply Kernel.integral_comp
  have hM : IsMarkovKernel (child D b z ∘ₖ rowFieldEndpointV3 (physicalRow D) a b) :=
    inferInstance
  let := hM.isProbabilityMeasure x
  exact Integrable.of_bound (measurable_of_finite (defect D z)).aestronglyMeasurable 2
    (ae_of_all _ fun σ => by simpa only [Real.norm_eq_abs] using defect_abs_le D z σ)

def firstArm : FiniteTerminalGenealogy 3 :=
  .advance (.fork (.advance (.advance .leaf)) (.advance (.advance .leaf)))

def secondArm : FiniteTerminalGenealogy 3 :=
  .advance (.advance (.fork (.advance .leaf) (.advance .leaf)))

def strictTree : FiniteTerminalGenealogy 4 :=
  .advance (.fork firstArm secondArm)

def strictSchedule (q z₁ z₂ : Level) : ℕ → Level
  | 0 => 1
  | 1 => z₂
  | 2 => z₁
  | 3 => q
  | _ + 4 => 0

theorem strictSchedule_antitone {q z₁ z₂ : Level} (hq : q ≤ z₁) (hz : z₁ ≤ z₂) :
    Antitone (strictSchedule q z₁ z₂) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact z₂.property.2
  | 1 => exact hz
  | 2 => exact hq
  | 3 => exact q.property.1
  | _ + 4 => exact le_rfl

def strictLabels : Fin 4 ≃ SpinAddress strictTree where
  toFun i := if i = 0 then .inl (.inl ()) else if i = 1 then .inl (.inr ())
    else if i = 2 then .inr (.inl ()) else .inr (.inr ())
  invFun
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr (.inl _) => 2
    | .inr (.inr _) => 3
  left_inv i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  right_inv a := by
    rcases a with (u | u) | (u | u) <;> cases u <;> rfl

def strictOriginal (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂) : OriginalTree 4 :=
  ⟨4, strictTree, strictSchedule q z₁ z₂,
    ⟨strictSchedule_antitone hq hz, rfl, rfl⟩, strictLabels⟩

theorem strictOriginal_meets (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂)
    (i j : Fin 4) :
    pairMeet (strictOriginal q z₁ z₂ hq hz) (i,j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl

private theorem map_compProd_comap {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [SFinite μ] (κ : Kernel B C) [IsSFiniteKernel κ]
    (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr
  intro a
  rfl

private theorem prefix_map_entrance (D : Trial) (q : Level) :
    (rowRoot (physicalRow D) ⊗ₘ rowPrefixKernel (rowFixedEdgeKernelV3 (physicalRow D) 0 q)).map
      (rowPrefixEntrance (physicalRow D) 0 q) = entranceLaw D q := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let := (normalizedRowLawsV3.1 D.N R hR).1
  let := endpoint_markov D 0 q q.property.1
  let _ : IsMarkovKernel (rowFixedEdgeKernelV3 R 0 q) :=
    Subdivision.rowScheduleKernel_markov_admissible R hR (strictSchedule q q q)
      (strictSchedule_antitone le_rfl le_rfl) 3
  let attach : Couplings D.N → RowEntrance D.N := fun g => (g,0)
  have hAttach : Measurable attach := measurable_id.prodMk measurable_const
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ x, f x ∂(rowRoot R ⊗ₘ rowPrefixKernel (rowFixedEdgeKernelV3 R 0 q)).map
    (rowPrefixEntrance R 0 q)) = ∫⁻ x, f x ∂((rowRoot R).map attach).bind (rowFieldEndpointV3 R 0 q)
  rw [lintegral_map hf (measurable_rowPrefixEntrance _ _ _),
    Measure.lintegral_compProd (f := fun x => f (rowPrefixEntrance R 0 q x))
      (hf.comp (measurable_rowPrefixEntrance _ _ _)),
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hf.lintegral_kernel hAttach]
  apply lintegral_congr
  intro g
  rw [rowFieldEndpointV3_apply R hR 0 q q.property.1]
  change _ = ∫⁻ x, f x ∂(edgeEndpoint R g 0 q 0).map (Prod.mk g)
  have hField : Measurable (fun w : VectorBrownianSample D.N => edgeField R 0 0 w q) :=
    (measurable_edgeField_fixed R 0 q).comp (measurable_const.prodMk measurable_id)
  rw [edgeEndpoint, Measure.map_map measurable_prodMk_left hField,
    lintegral_map hf (measurable_prodMk_left.comp hField)]
  rw [rowPrefixKernel, Kernel.comap_apply]
  change (∫⁻ w, f (rowPrefixEntrance R 0 q (g,w)) ∂rowScheduleKernel R (strictSchedule q q q) 3 (g,0)) = _
  rw [Subdivision.rowScheduleKernel_apply_admissible R hR]
  rfl

private theorem strict_children (D : Trial) (q z₁ z₂ : Level)
    (hq : q ≤ z₁) (hz : z₁ ≤ z₂) :
    rowSpinKernel (physicalRow D) (strictSchedule q z₁ z₂)
      (rowScheduleKernel (physicalRow D) (strictSchedule q z₁ z₂)) (.fork firstArm secondArm) =
      child D q z₁ ×ₖ child D q z₂ := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let sch := strictSchedule q z₁ z₂
  let edge := rowScheduleKernel R sch
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR sch (strictSchedule_antitone hq hz)
  have hend (j : ℕ) : rowEndpointKernel R (sch (j+1)) (sch j) (edge j) =
      rowFieldEndpointV3 R (sch (j+1)) (sch j) := rfl
  have hleft : rowSpinKernel R sch edge firstArm = child D q z₁ := by
    dsimp only [firstArm]
    simp only [rowSpinKernel_advance R sch edge he, rowSpinKernel_fork R sch edge he,
      rowSpinKernel_leaf, hend]
    change ((rowGibbsKernel R ∘ₖ rowFieldEndpointV3 R z₂ 1 ∘ₖ rowFieldEndpointV3 R z₁ z₂) ×ₖ
      (rowGibbsKernel R ∘ₖ rowFieldEndpointV3 R z₂ 1 ∘ₖ rowFieldEndpointV3 R z₁ z₂)) ∘ₖ
      rowFieldEndpointV3 R q z₁ = _
    simp only [Kernel.comp_assoc, rowFieldEndpointV3_comp R hR z₁ z₂ 1 hz z₂.property.2]
    rfl
  have hright : rowSpinKernel R sch edge secondArm = child D q z₂ := by
    dsimp only [secondArm]
    simp only [rowSpinKernel_advance R sch edge he, rowSpinKernel_fork R sch edge he,
      rowSpinKernel_leaf, hend]
    change (((rowGibbsKernel R ∘ₖ rowFieldEndpointV3 R z₂ 1) ×ₖ
      (rowGibbsKernel R ∘ₖ rowFieldEndpointV3 R z₂ 1)) ∘ₖ rowFieldEndpointV3 R z₁ z₂) ∘ₖ
      rowFieldEndpointV3 R q z₁ = _
    simp only [Kernel.comp_assoc, rowFieldEndpointV3_comp R hR q z₁ z₂ hq hz]
    rfl
  rw [rowSpinKernel_fork R sch edge he, hleft, hright]
  rfl

private theorem strict_rawLaw (D : Trial) (q z₁ z₂ : Level)
    (hq : q ≤ z₁) (hz : z₁ ≤ z₂) :
    (rawLaw (physicalRow D) (strictSchedule q z₁ z₂) strictTree).map
      (fun y : RawSample D.N strictTree =>
        (rowPrefixEntrance (physicalRow D) 0 q (y.1,y.2.1),
          spins (.fork firstArm secondArm) y.2.2)) =
      entranceLaw D q ⊗ₘ (child D q z₁ ×ₖ child D q z₂) := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let sch := strictSchedule q z₁ z₂
  let edge := rowScheduleKernel R sch
  let stem := rowRoot R ⊗ₘ rowPrefixKernel (edge 3)
  let U : FiniteTerminalGenealogy 3 := .fork firstArm secondArm
  let en := rowPrefixEntrance R 0 q
  let K := rowRecordKernel R sch edge U
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR sch (strictSchedule_antitone hq hz)
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  let := (normalizedRowLawsV3.1 D.N R hR).1
  let := he 3
  let := rowRecordKernel_markov R sch edge he U
  let _ : IsMarkovKernel (K.comap en (measurable_rowPrefixEntrance _ _ _)) :=
    Kernel.IsMarkovKernel.comap _ _
  have hspin := measurable_spins (E := VectorBrownianSample D.N) (S := Configuration D.N) U
  have hen := measurable_rowPrefixEntrance R 0 q
  change (rawLaw R sch (.advance U)).map
    ((Prod.map en (spins U)) ∘ MeasurableEquiv.prodAssoc.symm) = _
  rw [← Measure.map_map (hen.prodMap hspin) (MeasurableEquiv.measurable _),
    rawLaw_advance_eq_compProd R sch edge he ha U]
  change (stem ⊗ₘ K.comap en hen).map (Prod.map en (spins U)) = _
  rw [show Prod.map en (spins U) = (Prod.map id (spins U)) ∘ (Prod.map en id) from rfl,
    ← Measure.map_map (measurable_id.prodMap hspin) (hen.prodMap measurable_id),
    map_compProd_comap stem K en hen, ← Measure.compProd_map hspin]
  change stem.map en ⊗ₘ rowSpinKernel R sch edge U = _
  have hStem : stem.map en = entranceLaw D q := prefix_map_entrance D q
  rw [hStem, strict_children D q z₁ z₂ hq hz]
  rfl

def observedPairs (m : ℕ) (y : ObservedTreeSample m 4 3) :
    RowEntrance m × (SpinPair m × SpinPair m) :=
  ((y.1,y.2.2 0),((y.2.1 0,y.2.1 1),(y.2.1 2,y.2.1 3)))

theorem observedPairs_measurable (m : ℕ) : Measurable (observedPairs m) := by
  have hσ (i : Fin 4) : Measurable (fun y : ObservedTreeSample m 4 3 => y.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  exact (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd.snd)).prodMk
    ((hσ 0).prodMk (hσ 1) |>.prodMk ((hσ 2).prodMk (hσ 3)))

private theorem strict_observedLaw (D : Trial) (q z₁ z₂ : Level)
    (hq : q ≤ z₁) (hz : z₁ ≤ z₂) (path : Fin 3 → Fin 4) (mark : Fin 3 → Level)
    (hm : mark 0 = q) :
    (observedTreeLaw (physicalRow D) (strictOriginal q z₁ z₂ hq hz) path mark).map
      (observedPairs D.N) = entranceLaw D q ⊗ₘ (child D q z₁ ×ₖ child D q z₂) := by
  let G := strictOriginal q z₁ z₂ hq hz
  let R := physicalRow D
  let read : RawSample D.N G.tree → ObservedTreeSample D.N 4 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  change ((rawLaw R G.level G.tree).map read).map (observedPairs D.N) = _
  rw [Measure.map_map (observedPairs_measurable _) hread]
  have hf (y : RawSample D.N strictTree) :
      (observedPairs D.N ∘ read) y =
        (rowPrefixEntrance R 0 q (y.1,y.2.1),spins (.fork firstArm secondArm) y.2.2) := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change fieldAlong R G.level strictTree (G.labels (path 0)) 0 y.2 (mark 0) =
          edgeField R 0 0 y.2.1 q
        rw [hm]
        change (if q ≤ q then observedSegment R 0 q 0 y.2.1 q
          else fieldAlong R G.level (.fork firstArm secondArm) (G.labels (path 0))
            (edgeField R 0 0 y.2.1 q) y.2.2 q) = _
        simp [observedSegment]
    · rfl
  rw [funext hf]
  exact strict_rawLaw D q z₁ z₂ hq hz

theorem physicalSummand_joint_eq {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂)
    (e : Fin 4 ≃ Fin X.arity)
    (hold₀ : e 0 = X.original 0) (hold₁ : e 2 = X.original 1)
    (hfirst : (e 0,e 1) = X.first) (hsecond : (e 2,e 3) = X.second)
    (hMeet : ∀ i j, pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q) :
    (physicalSummandLaw D X 0 1).map (fun y =>
      ((y.1,y.2.2 0),((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2)))) =
      entranceLaw D q ⊗ₘ (child D q z₁ ×ₖ child D q z₂) := by
  let G := X.history.original
  let J : OriginalTree 4 := { G with labels := e.trans G.labels }
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 0 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 0, X.original 1)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let paths : Fin 3 → Fin 4 := e.symm ∘ path
  let select := fun y : ObservedTreeSample D.N X.arity 3 => (y.1, y.2.1 ∘ e, y.2.2)
  have hselect : Measurable select :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hselected : (physicalSummandLaw D X 0 1).map select = observedTreeLaw R J paths mark := by
    let read : RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
      (y.1, fun i => spinAt (G.labels i) y.2,
        fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
    have hread : Measurable read := by
      refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
        (Measurable.of_eval fun i => ?_))
      · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
      · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
          (measurable_const.prodMk measurable_snd)
    change ((rawLaw R G.level G.tree).map read).map select = observedTreeLaw R J paths mark
    rw [Measure.map_map hselect hread]
    congr 1
    funext y
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i) =
      fieldAlong R G.level G.tree (G.labels (e (e.symm (path i)))) 0 y.2 (mark i)
    rw [Equiv.apply_symm_apply]
  have hmarked : mark 0 = q := by
    change pairMeet G (X.original 0, X.original 1) = q
    rw [← hold₀, ← hold₁, hMeet]
    rfl
  have hmatch (i j : Fin 4) : meetLevel J.level (J.labels i) (J.labels j) =
      pairMeet (strictOriginal q z₁ z₂ hq hz) (i,j) :=
    (hMeet i j).trans (strictOriginal_meets q z₁ z₂ hq hz i j).symm
  have hobs := observedRecordSubdivisionV3 D.N 4 3 R (physicalSourceRow_admissible D) J
    (strictOriginal q z₁ z₂ hq hz) hmatch paths mark
  have hr : (fun y : ObservedTreeSample D.N X.arity 3 =>
      ((y.1,y.2.2 0),((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2)))) =
      (observedPairs D.N) ∘ select := by
    funext y
    change ((y.1,y.2.2 0),((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2))) =
      ((y.1,y.2.2 0),((y.2.1 (e 0),y.2.1 (e 1)),(y.2.1 (e 2),y.2.1 (e 3))))
    rw [← hfirst, ← hsecond]
  rw [hr, ← Measure.map_map (observedPairs_measurable _) hselect, hselected, hobs]
  exact strict_observedLaw D q z₁ z₂ hq hz paths mark hmarked

theorem physicalSummand_pairs_eq {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂)
    (e : Fin 4 ≃ Fin X.arity)
    (hold₀ : e 0 = X.original 0) (hold₁ : e 2 = X.original 1)
    (hfirst : (e 0,e 1) = X.first) (hsecond : (e 2,e 3) = X.second)
    (hMeet : ∀ i j, pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q) :
    (physicalSummandLaw D X 0 1).map (fun y =>
      ((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2))) =
      (child D q z₁ ×ₖ child D q z₂) ∘ₘ entranceLaw D q := by
  let := entranceLaw_probability D q
  let := child_markov D q z₁ hq
  let := child_markov D q z₂ (hq.trans hz)
  let read := fun y : ObservedTreeSample D.N X.arity 3 =>
    ((y.1,y.2.2 0),((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2)))
  have hσ (i : Fin X.arity) : Measurable (fun y : ObservedTreeSample D.N X.arity 3 => y.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hRead : Measurable read :=
    (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd.snd)).prodMk
      ((hσ X.first.1).prodMk (hσ X.first.2) |>.prodMk ((hσ X.second.1).prodMk (hσ X.second.2)))
  change (physicalSummandLaw D X 0 1).map (Prod.snd ∘ read) = _
  rw [← Measure.map_map measurable_snd hRead]
  change (((physicalSummandLaw D X 0 1).map read).snd) = _
  rw [show (physicalSummandLaw D X 0 1).map read =
      entranceLaw D q ⊗ₘ (child D q z₁ ×ₖ child D q z₂) from
    physicalSummand_joint_eq X q z₁ z₂ hq hz e hold₀ hold₁ hfirst hsecond hMeet,
    Measure.snd_compProd]

private theorem entranceLaw_eq_sourceForkState (D : Trial) (q : Level) :
    entranceLaw D q = physicalSourceForkState D q := by
  let R := physicalRow D
  let F : Couplings D.N → RowEntrance D.N := fun g => (g,0)
  have hF : Measurable F := measurable_id.prodMk measurable_const
  change rowFieldEndpointV3 R 0 q ∘ₘ (rowRoot R).map F = _
  rw [← Measure.deterministic_comp_eq_map hF, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  unfold physicalSourceForkState
  congr 1
  funext g
  rw [Kernel.comap_apply, rowFieldEndpointV3_apply R (physicalSourceRow_admissible D) _ _ q.property.1]

private theorem terminal_eq_sourceForkArm (D : Trial) (z : Level) (x : RowEntrance D.N) :
    rowTerminalFromV3 (physicalRow D) z x = physicalSourceForkArm D z x := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let := endpoint_markov D z 1 z.property.2
  unfold rowTerminalFromV3 physicalSourceForkArm
  ext s hs
  have htag : Measurable (Prod.mk x.1 : (Fin D.N → ℝ) → RowEntrance D.N) := measurable_prodMk_left
  have hg : Measurable (rowGibbs (physicalRow D) x.1) := by
    have he : (fun y : Fin D.N → ℝ => rowGibbsKernel R (x.1,y)) = rowGibbs (physicalRow D) x.1 :=
      funext fun y => rowGibbsKernel_apply R (x.1,y)
    rw [← he]
    exact (rowGibbsKernel R).measurable.comp htag
  rw [Kernel.comp_apply' _ _ _ hs, rowFieldEndpointV3_apply R hR _ _ z.property.2,
    lintegral_map ((rowGibbsKernel R).measurable_coe hs) htag, Measure.bind_apply hs hg.aemeasurable]
  simp only [rowGibbsKernel_apply, R]

theorem child_marginal_eq_replica {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) (q z : Level) (hqz : q ≤ z) :
    child D q z ∘ₘ entranceLaw D q = (replicaLaw D z).map Prod.snd := by
  obtain ⟨hState, hArm⟩ := physicalSourceNativeForkV3_of_edge physicalSourceNativeEdgeV3 D K tag hD z
  rw [child, ← Measure.comp_assoc, ← entrance_transport D q z hqz, entranceLaw_eq_sourceForkState,
    replicaLaw_pair_eq_nativeFork, ← hState]
  change (physicalSourceForkState D z).bind (thermalPairFromV3 (physicalRow D) z) = _
  congr 1
  funext x
  let := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) z
  rw [thermalPairFromV3, Kernel.prod_apply, terminal_eq_sourceForkArm D z x, hArm x]

def replicaDefectSquare (D : Trial) (z : Level) : ℝ :=
  ∫ σ, defect D z σ ^ 2 ∂(replicaLaw D z).map Prod.snd

private theorem bounded_integrable {A : Type} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hB x)

theorem childMean_abs_le (D : Trial) (q z : Level) (hqz : q ≤ z) (x : RowEntrance D.N) :
    |childMean D q z x| ≤ 2 := by
  let := child_markov D q z hqz
  let _ : IsProbabilityMeasure (child D q z x) := inferInstance
  simpa only [childMean, Real.norm_eq_abs, measureReal_def, mul_one, measure_univ, ENNReal.toReal_one] using
    (norm_integral_le_of_norm_le_const (μ := child D q z x) (f := defect D z) (C := 2)
      (ae_of_all _ fun σ => by simpa only [Real.norm_eq_abs] using defect_abs_le D z σ))

theorem childMean_sq_le_replica {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) (q z : Level) (hqz : q ≤ z) :
    (∫ x, childMean D q z x ^ 2 ∂entranceLaw D q) ≤ replicaDefectSquare D z := by
  let μ := entranceLaw D q
  let P := child D q z
  let F := defect D z
  let := entranceLaw_probability D q
  let := child_markov D q z hqz
  have hF : Measurable F := measurable_of_finite F
  have hSq (ν : Measure (SpinPair D.N)) [IsFiniteMeasure ν] :
      Integrable (fun σ => F σ ^ 2) ν :=
    bounded_integrable (hF.pow_const _) fun σ => by
      rw [abs_pow]
      calc
        |F σ| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (defect_abs_le D z σ) 2
        _ = 4 := by norm_num
  have hComp : Integrable (fun σ => F σ ^ 2) ((P ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hSq _
  have hIter : Integrable (fun x => ∫ σ, F σ ^ 2 ∂P x) μ := by
    simpa only [Kernel.const_apply] using hComp.integral_comp
  calc
    (∫ x, childMean D q z x ^ 2 ∂μ) ≤ ∫ x, ∫ σ, F σ ^ 2 ∂P x ∂μ := by
      apply integral_mono_ae
      · apply bounded_integrable ((childMean_measurable D q z).pow_const _) (B := 4)
        intro x
        rw [abs_pow]
        calc
          |childMean D q z x| ^ 2 ≤ 2 ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (childMean_abs_le D q z hqz x) 2
          _ = 4 := by norm_num
      · exact hIter
      · apply ae_of_all
        intro x
        change (∫ σ, F σ ∂P x) ^ 2 ≤ _
        exact (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even (2 : ℕ))).map_integral_le
          (continuous_id.pow 2).continuousOn isClosed_univ (.of_forall fun _ => Set.mem_univ _)
          (bounded_integrable hF (defect_abs_le D z)) (hSq (P x))
    _ = ∫ σ, F σ ^ 2 ∂(P ∘ₘ μ) := by
      rw [Measure.comp_eq_comp_const_apply]
      simpa only [Kernel.const_apply] using (Kernel.integral_comp hComp).symm
    _ = replicaDefectSquare D z := by
      rw [show P ∘ₘ μ = (replicaLaw D z).map Prod.snd from child_marginal_eq_replica hD q z hqz]
      rfl

theorem physicalSummand_tested_squares {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : sourceTestDomain D K tag) {H : HistoryTree 2} (X : ConnectedSummand H)
    (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂)
    (e : Fin 4 ≃ Fin X.arity)
    (hold₀ : e 0 = X.original 0) (hold₁ : e 2 = X.original 1)
    (hfirst : (e 0,e 1) = X.first) (hsecond : (e 2,e 3) = X.second)
    (hMeet : ∀ i j, pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q) :
    (∫ y, physicalRawPair D X.history.original X.first y.2.1 ^ 2
      ∂physicalSummandLaw D X 0 1) = replicaDefectSquare D z₁ ∧
    (∫ y, physicalRawPair D X.history.original X.second y.2.1 ^ 2
      ∂physicalSummandLaw D X 0 1) = replicaDefectSquare D z₂ := by
  let P := physicalSummandLaw D X 0 1
  let μ := entranceLaw D q
  let R₁ := child D q z₁
  let R₂ := child D q z₂
  let := child_markov D q z₁ hq
  let := child_markov D q z₂ (hq.trans hz)
  let read := fun y : ObservedTreeSample D.N X.arity 3 =>
    ((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2))
  have hRead : Measurable read :=
    (measurable_of_finite (fun σ : Fin X.arity → Configuration D.N =>
      ((σ X.first.1,σ X.first.2),(σ X.second.1,σ X.second.2)))).comp measurable_snd.fst
  have hPair : P.map read = (R₁ ×ₖ R₂) ∘ₘ μ :=
    physicalSummand_pairs_eq X q z₁ z₂ hq hz e hold₀ hold₁ hfirst hsecond hMeet
  have h₁ : P.map (Prod.fst ∘ read) = (replicaLaw D z₁).map Prod.snd := by
    rw [← Measure.map_map measurable_fst hRead, hPair, Measure.map_comp _ _ measurable_fst,
      ← Kernel.fst_eq, Kernel.fst_prod]
    exact child_marginal_eq_replica hD q z₁ hq
  have h₂ : P.map (Prod.snd ∘ read) = (replicaLaw D z₂).map Prod.snd := by
    rw [← Measure.map_map measurable_snd hRead, hPair, Measure.map_comp _ _ measurable_snd,
      ← Kernel.snd_eq, Kernel.snd_prod]
    exact child_marginal_eq_replica hD q z₂ (hq.trans hz)
  have hm₁ : pairMeet X.history.original X.first = z₁ := by
    rw [← hfirst, hMeet]
    rfl
  have hm₂ : pairMeet X.history.original X.second = z₂ := by
    rw [← hsecond, hMeet]
    rfl
  constructor
  · unfold physicalRawPair
    rw [hm₁, replicaDefectSquare, ← h₁, integral_map (measurable_fst.comp hRead).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    rfl
  · unfold physicalRawPair
    rw [hm₂, replicaDefectSquare, ← h₂, integral_map (measurable_snd.comp hRead).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    rfl

theorem physicalSourceMoment_eq_childMeans {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂)
    (e : Fin 4 ≃ Fin X.arity)
    (hold₀ : e 0 = X.original 0) (hold₁ : e 2 = X.original 1)
    (hfirst : (e 0,e 1) = X.first) (hsecond : (e 2,e 3) = X.second)
    (hMeet : ∀ i j, pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q) :
    physicalSourceMoment D X 0 1 (fun _ => 1) =
      ∫ x, childMean D q z₁ x * childMean D q z₂ x ∂entranceLaw D q := by
  let μ := entranceLaw D q
  let P := child D q z₁ ×ₖ child D q z₂
  let := entranceLaw_probability D q
  let := child_markov D q z₁ hq
  let := child_markov D q z₂ (hq.trans hz)
  let read := fun y : ObservedTreeSample D.N X.arity 3 =>
    ((y.2.1 X.first.1,y.2.1 X.first.2),(y.2.1 X.second.1,y.2.1 X.second.2))
  let F := fun σ : SpinPair D.N × SpinPair D.N => defect D z₁ σ.1 * defect D z₂ σ.2
  have hRead : Measurable read := by
    exact (measurable_of_finite (fun σ : Fin X.arity → Configuration D.N =>
      ((σ X.first.1,σ X.first.2),(σ X.second.1,σ X.second.2)))).comp measurable_snd.fst
  have hF : Measurable F := measurable_of_finite F
  have hPair : (physicalSummandLaw D X 0 1).map read = P ∘ₘ μ :=
    physicalSummand_pairs_eq X q z₁ z₂ hq hz e hold₀ hold₁ hfirst hsecond hMeet
  have hm₁ : pairMeet X.history.original X.first = z₁ := by
    rw [← hfirst, hMeet]
    rfl
  have hm₂ : pairMeet X.history.original X.second = z₂ := by
    rw [← hsecond, hMeet]
    rfl
  have hInt : Integrable F ((P ∘ₖ Kernel.const Unit μ) ()) := by
    apply bounded_integrable hF (B := 2 * 2)
    intro σ
    exact (abs_mul _ _).trans_le
      (mul_le_mul (defect_abs_le D z₁ σ.1) (defect_abs_le D z₂ σ.2) (abs_nonneg _) (by norm_num))
  simp only [physicalSourceMoment, one_mul, physicalRawPair, hm₁, hm₂]
  change (∫ y, F (read y) ∂physicalSummandLaw D X 0 1) = _
  rw [← integral_map hRead.aemeasurable hF.aestronglyMeasurable, hPair, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp hInt, Kernel.const_apply]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ σ, F σ ∂(child D q z₁ ×ₖ child D q z₂) x) = _
  rw [Kernel.prod_apply]
  exact integral_prod_mul (defect D z₁) (defect D z₂)

theorem strictOldFresh_roles {D : Trial} (A : ConnectedAppends D 2)
    (i : Fin (A.base.vertices+1)) (r : ℝ)
    (hL : legalChoice D A.base.skeleton (.inr (i,r)))
    (j : Fin ((A.first.oldFresh 0 (.inr (i,r))).after.vertices+1)) (s : ℝ)
    (hR : legalChoice D (A.first.oldFresh 0 (.inr (i,r))).after.skeleton (.inr (j,s))) :
    let u : A.FirstChoice := .oldFresh 0 (.inr (i,r))
    let U := u.apply A.first
    let v : A.SecondChoice u := .oldFresh (U.keep.spin 1) (.inr (j,s))
    let X := A.summand u v
    u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton = 4 ∧
    ∃ e : Fin 4 ≃ Fin X.arity,
      e 0 = X.original 0 ∧ e 2 = X.original 1 ∧
      (e 0,e 1) = X.first ∧ (e 2,e 3) = X.second := by
  intro u U v X
  constructor
  · change (-2 * addressCoefficient D A.base.skeleton (.inr (i,r))) *
      (-2 * addressCoefficient D (A.first.oldFresh 0 (.inr (i,r))).after.skeleton (.inr (j,s))) = _
    norm_num [addressCoefficient, hL, hR]
  let V := v.apply (A.second u)
  obtain ⟨_, _, hFirst, hLeft, _, _⟩ := A.firstGeometry.2.1 0 (.inr (i,r)) hL
  obtain ⟨_, _, hSecond, hRight, _, _⟩ := (A.secondGeometry u).2.1 (U.keep.spin 1) (.inr (j,s)) hR
  change U.first = U.keep.spin 0 at hFirst
  change V.first = V.keep.spin (U.keep.spin 1) at hSecond
  have hLnew (l : Fin 2) : U.keep.spin l ≠ U.second := hLeft.1 l
  have hRnew (l : Fin U.arity) : V.keep.spin l ≠ V.second := hRight.1 l
  let a := V.keep.spin (U.keep.spin 0)
  let b := V.keep.spin U.second
  let c := V.keep.spin (U.keep.spin 1)
  let d := V.second
  have hab : a ≠ b := fun h => hLnew 0 (V.keep.spin_injective h)
  have hac : a ≠ c := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (U.keep.spin_injective (V.keep.spin_injective h))
  have had : a ≠ d := hRnew _
  have hbc : b ≠ c := fun h => hLnew 1 (V.keep.spin_injective h.symm)
  have hbd : b ≠ d := hRnew _
  have hcd : c ≠ d := hRnew _
  let f : Fin 4 → Fin V.arity := ![a,b,c,d]
  have hInjective : Function.Injective f := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [f, Ne.symm]
  have hSurjective : Function.Surjective f := by
    intro x
    rcases V.exhaustive x with ⟨y, rfl⟩ | rfl | rfl
    · rcases U.exhaustive y with ⟨l, rfl⟩ | hy | rfl
      · have hh : l = 0 ∨ l = 1 := by omega
        rcases hh with rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨2,rfl⟩
      · rw [hy, hFirst]
        exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rw [hSecond]
      exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  let e := Equiv.ofBijective f ⟨hInjective,hSurjective⟩
  refine ⟨e,rfl,rfl,?_,?_⟩
  · change (a,b) = (V.keep.spin U.first,V.keep.spin U.second)
    rw [hFirst]
  · change (c,d) = (V.first,V.second)
    rw [hSecond]

theorem advance_apply (D : Trial) (a b : Level) (hab : a ≤ b) (x : Entrance D.N) :
    advance D a b x =
      (rowFieldEndpointV3 (physicalRow D) a b x.2).map (Prod.mk x.1) := by
  let := endpoint_markov D a b hab
  rw [advance, Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod]

def retainedEntranceLaw (D : Trial) (cut q : Level) (μ : Measure (Entrance D.N)) :
    Measure (Entrance D.N) :=
  advance D cut q ∘ₘ μ

theorem retainedEntranceLaw_probability (D : Trial) (cut q : Level) (hq : cut ≤ q)
    (μ : Measure (Entrance D.N)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (retainedEntranceLaw D cut q μ) := by
  let := advance_markov D cut q hq
  unfold retainedEntranceLaw
  infer_instance

theorem retainedEntrance_transport (D : Trial) (cut a b : Level) (hcut : cut ≤ a)
    (hab : a ≤ b) (μ : Measure (Entrance D.N)) :
    retainedEntranceLaw D cut b μ = advance D a b ∘ₘ retainedEntranceLaw D cut a μ := by
  rw [retainedEntranceLaw, retainedEntranceLaw, Measure.comp_assoc, advance_comp D cut a b hcut hab]

def retainedChildMean (D : Trial) (q z : Level)
    (side : SpinPair D.N → Configuration D.N) (x : Entrance D.N) : ℝ :=
  ∫ σ, defect D z (σ,side x.1) ∂rowTerminalFromV3 (physicalRow D) q x.2

theorem retainedChildMean_measurable (D : Trial) (q z : Level)
    (side : SpinPair D.N → Configuration D.N) :
    Measurable (retainedChildMean D q z side) := by
  let K := Kernel.prodMkLeft (SpinPair D.N) (rowTerminalFromV3 (physicalRow D) q)
  let := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) q
  let _ : IsMarkovKernel K := by unfold K; infer_instance
  let read : Entrance D.N × Configuration D.N → SpinPair D.N × Configuration D.N :=
    fun y => (y.1.1,y.2)
  let F : SpinPair D.N × Configuration D.N → ℝ := fun y => defect D z (y.2,side y.1)
  have hr : Measurable read := measurable_fst.fst.prodMk measurable_snd
  have hf : Measurable (F ∘ read) := (measurable_of_finite F).comp hr
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem retainedChildMean_abs_le (D : Trial) (q z : Level)
    (side : SpinPair D.N → Configuration D.N) (x : Entrance D.N) :
    |retainedChildMean D q z side x| ≤ 2 := by
  let T := rowTerminalFromV3 (physicalRow D) q
  let := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) q
  let _ : IsProbabilityMeasure (T x.2) := inferInstance
  simpa only [retainedChildMean, Real.norm_eq_abs, measureReal_def,
    mul_one, measure_univ, ENNReal.toReal_one] using
    (norm_integral_le_of_norm_le_const (μ := T x.2) (f := fun σ => defect D z (σ,side x.1)) (C := 2)
      (ae_of_all _ fun σ => by simpa only [Real.norm_eq_abs] using defect_abs_le D z (σ,side x.1)))

theorem retainedChildMean_transport (D : Trial) (a b z : Level) (hab : a ≤ b)
    (side : SpinPair D.N → Configuration D.N) (x : Entrance D.N) :
    retainedChildMean D a z side x =
      ∫ y, retainedChildMean D b z side y ∂advance D a b x := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let T := rowTerminalFromV3 R b
  let E := rowFieldEndpointV3 R a b
  let := rowTerminalFromV3_markov R hR b
  let := endpoint_markov D a b hab
  let F := fun σ : Configuration D.N => defect D z (σ,side x.1)
  have hT : rowTerminalFromV3 R a = T ∘ₖ E := by
    change rowTerminalFromV3 R a = rowTerminalFromV3 R b ∘ₖ rowFieldEndpointV3 R a b
    rw [rowTerminalFromV3, rowTerminalFromV3, Kernel.comp_assoc,
      rowFieldEndpointV3_comp R hR _ _ _ hab b.property.2]
  change (∫ σ, F σ ∂rowTerminalFromV3 R a x.2) = _
  rw [hT, advance_apply D a b hab x,
    integral_map measurable_prodMk_left.aemeasurable (retainedChildMean_measurable D b z side).aestronglyMeasurable]
  apply Kernel.integral_comp
  let _ : IsMarkovKernel (T ∘ₖ E) := inferInstance
  let _ : IsProbabilityMeasure ((T ∘ₖ E) x.2) := inferInstance
  exact bounded_integrable (measurable_of_finite F) (fun σ => defect_abs_le D z (σ,side x.1))

def retainedForkRead {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (a b s t : SpinAddress T) (y : RawSample m T) : Entrance m :=
  ((spinAt s y.2,spinAt t y.2),rawThermalEntryV3 R q T a b y)

theorem retainedForkRead_measurable {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (a b s t : SpinAddress T) :
    Measurable (retainedForkRead R q T a b s t) :=
  (((measurable_observationLeafSpin T s).comp measurable_snd).prodMk
    ((measurable_observationLeafSpin T t).comp measurable_snd)).prodMk
      (measurable_rawThermalEntryV3 R q T a b)

theorem rawLaw_retained_side_pair {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0)
    (T : FiniteTerminalGenealogy d) (a b s t : SpinAddress T) (hab : a ≠ b)
    (hs : ∀ i, i = a ∨ i = b → i ≠ s ∧ meetLevel q i s ≤ meetLevel q a b)
    (ht : ∀ i, i = a ∨ i = b → i ≠ t ∧ meetLevel q i t ≤ meetLevel q a b) :
    let μ := rawLaw R q T
    let F := retainedForkRead R q T a b s t
    let K := Kernel.prodMkLeft (SpinPair m) (thermalPairFromV3 R (meetLevel q a b))
    μ.map (fun y => (F y,rawThermalDrawV3 a b y)) = (μ.map F) ⊗ₘ K := by
  intro μ F K
  let keep := rawThermalRetainedV3 (m := m) q T a b
  let draw := rawThermalDrawV3 (m := m) a b
  have hF : Measurable F := retainedForkRead_measurable _ _ _ _ _ _ _
  have hKeep : Measurable keep := measurable_rawThermalRetainedV3 _ _ _ _
  have hDraw : Measurable draw := measurable_rawThermalDrawV3 _ _ _
  let := (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.2 d q T h0 hq hd
  let := rowTerminalFromV3_markov R hR (meetLevel q a b)
  let _ : IsMarkovKernel K := by
    dsimp [K, thermalPairFromV3]
    infer_instance
  have hid (y : RawSample m T) : F (keep y) = F y := by
    change ((spinAt s (keep y).2,spinAt t (keep y).2),rawThermalEntryV3 R q T a b (keep y)) =
      ((spinAt s y.2,spinAt t y.2),rawThermalEntryV3 R q T a b y)
    exact Prod.ext (Prod.ext
      (spinAt_retainedThermalRecordV3 q hq _ T (fun c => c = a ∨ c = b) s hs y.2)
      (spinAt_retainedThermalRecordV3 q hq _ T (fun c => c = a ∨ c = b) t ht y.2))
      (rawThermalEntryV3_retained R q hq T a b y)
  have hRaw : μ.map (fun y => (keep y,draw y)) =
      (μ.map keep) ⊗ₘ rawThermalContinuationV3 R q T a b :=
    rawLaw_retainedThermalPairV3 R hR q h0 hq hd T a b hab
  have hKernel : rawThermalContinuationV3 R q T a b = K.comap F hF := by
    ext y : 1
    rfl
  rw [hKernel] at hRaw
  let _ : IsProbabilityMeasure (μ.map keep) :=
    (Measure.isProbabilityMeasure_map_iff hKeep.aemeasurable).2 inferInstance
  have hMap := congrArg (Measure.map (Prod.map F id)) hRaw
  rw [Measure.map_map (hF.prodMap measurable_id) (hKeep.prodMk hDraw),
    map_compProd_comap _ K F hF, Measure.map_map hF hKeep] at hMap
  have hleft : (Prod.map F id) ∘ (fun y => (keep y,draw y)) = fun y => (F y,draw y) := by
    funext y
    exact Prod.ext (hid y) rfl
  have hRight : F ∘ keep = F := funext hid
  rw [hleft, hRight] at hMap
  exact hMap

def retainedSummandRead {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (y : ObservedTreeSample D.N X.arity 3) : Entrance D.N :=
  ((y.2.1 X.first.2,y.2.1 X.second.2),(y.1,y.2.2 0))

theorem retainedSummandRead_measurable {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H) :
    Measurable (retainedSummandRead (D := D) X) := by
  let σ : Fin X.arity → ObservedTreeSample D.N X.arity 3 → Configuration D.N :=
    fun i y => y.2.1 i
  have hσ (i : Fin X.arity) : Measurable (σ i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  exact ((hσ X.first.2).prodMk (hσ X.second.2)).prodMk
    (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd.snd))

theorem physicalSummand_retained_joint {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (hne : X.original 0 ≠ X.original 1)
    (hs : ∀ i, i = X.original 0 ∨ i = X.original 1 → i ≠ X.first.2 ∧
      pairMeet X.history.original (i,X.first.2) ≤ pairMeet X.history.original (X.original 0,X.original 1))
    (ht : ∀ i, i = X.original 0 ∨ i = X.original 1 → i ≠ X.second.2 ∧
      pairMeet X.history.original (i,X.second.2) ≤ pairMeet X.history.original (X.original 0,X.original 1)) :
    let P := physicalSummandLaw D X 0 1
    let q := pairMeet X.history.original (X.original 0,X.original 1)
    let K := Kernel.prodMkLeft (SpinPair D.N) (thermalPairFromV3 (physicalRow D) q)
    P.map (fun y => (retainedSummandRead (D := D) X y,(y.2.1 (X.original 0),y.2.1 (X.original 1)))) =
      (P.map (retainedSummandRead (D := D) X)) ⊗ₘ K := by
  intro P q K
  let G := X.history.original
  let R := physicalRow D
  let a := G.labels (X.original 0)
  let b := G.labels (X.original 1)
  let s := G.labels X.first.2
  let t := G.labels X.second.2
  have sep (i : Fin X.arity) (h : ∀ j, j = X.original 0 ∨ j = X.original 1 →
      j ≠ i ∧ pairMeet G (j,i) ≤ q) :
      ∀ l, l = a ∨ l = b → l ≠ G.labels i ∧ meetLevel G.level l (G.labels i) ≤ q := by
    intro l hl
    obtain ⟨j,rfl⟩ := G.labels.surjective l
    have hj : j = X.original 0 ∨ j = X.original 1 :=
      hl.elim (fun h => Or.inl (G.labels.injective h)) (fun h => Or.inr (G.labels.injective h))
    exact ⟨fun he => (h j hj).1 (G.labels.injective he), (h j hj).2⟩
  have hRaw := rawLaw_retained_side_pair R (physicalSourceRow_admissible D) G.level
    G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree a b s t
    (fun h => hne (G.labels.injective h)) (sep X.first.2 hs) (sep X.second.2 ht)
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 0 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then q else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hRead : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  let F := retainedSummandRead (D := D) X
  let draw := fun y : ObservedTreeSample D.N X.arity 3 =>
    (y.2.1 (X.original 0),y.2.1 (X.original 1))
  have hF : Measurable F := retainedSummandRead_measurable X
  have hDraw : Measurable draw := ((measurable_pi_apply (X.original 0)).comp measurable_snd.fst).prodMk
    ((measurable_pi_apply (X.original 1)).comp measurable_snd.fst)
  change ((rawLaw R G.level G.tree).map read).map (fun y => (F y, draw y)) =
    (((rawLaw R G.level G.tree).map read).map F) ⊗ₘ K
  rw [Measure.map_map (hF.prodMk hDraw) hRead, Measure.map_map hF hRead]
  exact hRaw

private def observe {m j : ℕ} {B : Type} [MeasurableSpace B] (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m)) (T : FiniteTerminalGenealogy j)
    (f : RowEntrance m × RowRecords m T → B) : Kernel (RowEntrance m) B :=
  (Kernel.id ×ₖ rowRecordKernel R q edge T).map f

private theorem observe_apply {m j : ℕ} {B : Type} [MeasurableSpace B] (R : CascadeRow m)
    (q : ℕ → Level) (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i)) (T : FiniteTerminalGenealogy j)
    (f : RowEntrance m × RowRecords m T → B) (hf : Measurable f) (x : RowEntrance m) :
    observe R q edge T f x = (rowRecordKernel R q edge T x).map (fun r => f (x,r)) := by
  let K := rowRecordKernel R q edge T
  let := rowRecordKernel_markov R q edge he T
  have hKeep : (Kernel.id ×ₖ K) x = (K x).map (Prod.mk x) := by
    ext s hs
    rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
  rw [observe, Kernel.map_apply _ hf, hKeep, Measure.map_map hf measurable_prodMk_left]
  rfl

private theorem observe_fork {m j : ℕ} {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    (R : CascadeRow m) (q : ℕ → Level) (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i)) (U V : FiniteTerminalGenealogy j)
    (f : RowEntrance m × RowRecords m U → B) (hf : Measurable f)
    (g : RowEntrance m × RowRecords m V → C) (hg : Measurable g) :
    observe R q edge (.fork U V) (fun y => (f (y.1,y.2.1),g (y.1,y.2.2))) =
      observe R q edge U f ×ₖ observe R q edge V g := by
  let := rowRecordKernel_markov R q edge he U
  let := rowRecordKernel_markov R q edge he V
  let _ : IsMarkovKernel (observe R q edge U f) :=
    Kernel.IsMarkovKernel.map (Kernel.id ×ₖ rowRecordKernel R q edge U) hf
  let _ : IsMarkovKernel (observe R q edge V g) :=
    Kernel.IsMarkovKernel.map (Kernel.id ×ₖ rowRecordKernel R q edge V) hg
  have hp : Measurable (fun y : RowEntrance m × RowRecords m (.fork U V) =>
      (f (y.1,y.2.1),g (y.1,y.2.2))) :=
    (hf.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hg.comp (measurable_fst.prodMk measurable_snd.snd))
  ext x : 1
  rw [observe_apply R q edge he (.fork U V) _ hp, Kernel.prod_apply,
    observe_apply R q edge he U f hf, observe_apply R q edge he V g hg, rowRecordKernel,
    Kernel.prod_apply]
  exact (Measure.map_prod_map _ _ (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)).symm

private theorem observe_advance {m j : ℕ} {B : Type} [MeasurableSpace B] (R : CascadeRow m)
    (q : ℕ → Level) (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i)) (U : FiniteTerminalGenealogy j)
    (f : RowEntrance m × RowRecords m U → B) (hf : Measurable f) :
    observe R q edge (.advance U)
        (fun y => f (advanceRowEntrance R (q (j+1)) (q j) (y.1,y.2.1),y.2.2)) =
      observe R q edge U f ∘ₖ rowEndpointKernel R (q (j+1)) (q j) (edge j) := by
  let := he j
  let := rowRecordKernel_markov R q edge he U
  have hentry := measurable_advanceRowEntrance R (q (j+1)) (q j)
  have hpush : Measurable (fun y : RowEntrance m × RowRecords m (.advance U) =>
      f (advanceRowEntrance R (q (j+1)) (q j) (y.1,y.2.1),y.2.2)) :=
    hf.comp ((hentry.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  ext x : 1
  apply Measure.ext_of_lintegral
  intro g hg
  let read (r : RowRecords m (.advance U)) :=
    f (advanceRowEntrance R (q (j+1)) (q j) (x,r.1),r.2)
  have hRead : Measurable read := hpush.comp measurable_prodMk_left
  rw [observe_apply R q edge he (.advance U) _ hpush]
  change (∫⁻ w, g w ∂(rowRecordKernel R q edge (.advance U) x).map read) = _
  rw [lintegral_map hg hRead,
    lintegral_rowRecordKernel_advance R q edge he U x (fun r => g (read r)) (hg.comp hRead),
    Kernel.lintegral_comp _ _ _ hg, rowEndpointKernel, Kernel.lintegral_snd _ _ hg.lintegral_kernel]
  have hnext : Measurable (fun p : VectorBrownianSample m × RowEntrance m =>
      ∫⁻ w, g w ∂observe R q edge U f p.2) :=
    hg.lintegral_kernel.comp measurable_snd
  rw [Kernel.lintegral_compProd _ _ _ hnext]
  apply lintegral_congr
  intro w
  rw [Kernel.lintegral_deterministic, observe_apply R q edge he U f hf]
  let en := advanceRowEntrance R (q (j+1)) (q j) (x,w)
  have hF : Measurable (fun r : RowRecords m U => f (en,r)) :=
    hf.comp measurable_prodMk_left
  change _ = ∫⁻ v, g v ∂(rowRecordKernel R q edge U en).map (fun r => f (en,r))
  rw [lintegral_map hg hF]

private theorem observe_entry {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i)) (U : FiniteTerminalGenealogy j) :
    observe R q edge U Prod.fst = Kernel.id := by
  let := rowRecordKernel_markov R q edge he U
  ext x : 1
  rw [observe_apply R q edge he U _ measurable_fst, Kernel.id_apply]
  change (rowRecordKernel R q edge U x).map (fun _ => x) = _
  rw [Measure.map_const, measure_univ, one_smul]

private theorem observe_terminal {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i))
    (ha : ∀ i x, edge i x = freshEdge R x.1 (q (i+1)) (q i) x.2)
    (U : FiniteTerminalGenealogy j) (a : SpinAddress U) :
    observe R q edge U (fun y => spinAt a y.2) = rowTerminalFromV3 R (q j) := by
  rw [← rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha U a]
  ext x : 1
  have hSpin := measurable_observationLeafSpin (E := VectorBrownianSample m) (S := Configuration m) U a
  have hF : Measurable (fun y : RowEntrance m × RowRecords m U => spinAt a y.2) :=
    hSpin.comp measurable_snd
  rw [observe_apply R q edge he U _ hF, Kernel.map_apply _ hSpin]

def retainedPrefixLaw (D : Trial) (z₁ z₂ : Level) : Measure (Entrance D.N) :=
  let R := physicalRow D
  let tail := (rowTerminalFromV3 R z₂ ×ₖ Kernel.id) ∘ₖ rowFieldEndpointV3 R z₁ z₂
  ((rowTerminalFromV3 R z₁ ×ₖ tail).map MeasurableEquiv.prodAssoc.symm) ∘ₘ entranceLaw D z₁

theorem retainedPrefixLaw_probability (D : Trial) (z₁ z₂ : Level) (h : z₁ ≤ z₂) :
    IsProbabilityMeasure (retainedPrefixLaw D z₁ z₂) := by
  let := entranceLaw_probability D z₁
  let := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) z₁
  let := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) z₂
  let := endpoint_markov D z₁ z₂ h
  let R := physicalRow D
  let H := rowTerminalFromV3 R z₁ ×ₖ
    ((rowTerminalFromV3 R z₂ ×ₖ Kernel.id) ∘ₖ rowFieldEndpointV3 R z₁ z₂)
  let e : Entrance D.N ≃ᵐ Configuration D.N × Configuration D.N × RowEntrance D.N :=
    MeasurableEquiv.prodAssoc
  let _ : IsMarkovKernel H := by unfold H R; infer_instance
  let _ : IsMarkovKernel (H.map e.symm) := Kernel.IsMarkovKernel.map _ e.symm.measurable
  change IsProbabilityMeasure (H.map e.symm ∘ₘ entranceLaw D z₁)
  infer_instance

private theorem advance_assoc_kernel (D : Trial) (a b : Level) (hab : a ≤ b) :
    let e : Entrance D.N ≃ᵐ Configuration D.N × Configuration D.N × RowEntrance D.N :=
      MeasurableEquiv.prodAssoc
    (advance D a b).comap e.symm e.symm.measurable =
      (Kernel.id ∥ₖ (Kernel.id ∥ₖ rowFieldEndpointV3 (physicalRow D) a b)).map e.symm := by
  intro e
  let := endpoint_markov D a b hab
  ext x : 1
  rw [Kernel.comap_apply, Kernel.map_apply _ e.symm.measurable, advance_apply D a b hab,
    Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map e.symm.measurable measurable_prodMk_left,
    Measure.map_map (e.symm.measurable.comp measurable_prodMk_left) measurable_prodMk_left]
  rfl

private theorem retainedEntrance_expansion (D : Trial) (z₁ z₂ q : Level)
    (hz : z₁ ≤ z₂) (hq : z₂ ≤ q) :
    let R := physicalRow D
    let tail := (rowTerminalFromV3 R z₂ ×ₖ rowFieldEndpointV3 R z₂ q) ∘ₖ rowFieldEndpointV3 R z₁ z₂
    retainedEntranceLaw D z₂ q (retainedPrefixLaw D z₁ z₂) =
      ((rowTerminalFromV3 R z₁ ×ₖ tail).map MeasurableEquiv.prodAssoc.symm) ∘ₘ entranceLaw D z₁ := by
  intro R tail
  let E₁ := rowFieldEndpointV3 R z₁ z₂
  let E₂ := rowFieldEndpointV3 R z₂ q
  let T₁ := rowTerminalFromV3 R z₁
  let T₂ := rowTerminalFromV3 R z₂
  let := endpoint_markov D z₁ z₂ hz
  let := endpoint_markov D z₂ q hq
  let := rowTerminalFromV3_markov R (physicalSourceRow_admissible D) z₁
  let := rowTerminalFromV3_markov R (physicalSourceRow_admissible D) z₂
  let e : Entrance D.N ≃ᵐ Configuration D.N × Configuration D.N × RowEntrance D.N :=
    MeasurableEquiv.prodAssoc
  change advance D z₂ q ∘ₘ ((T₁ ×ₖ ((T₂ ×ₖ Kernel.id) ∘ₖ E₁)).map e.symm) ∘ₘ entranceLaw D z₁ =
    ((T₁ ×ₖ ((T₂ ×ₖ E₂) ∘ₖ E₁)).map e.symm) ∘ₘ entranceLaw D z₁
  have hAssoc : (advance D z₂ q).comap e.symm e.symm.measurable =
      (Kernel.id ∥ₖ (Kernel.id ∥ₖ E₂)).map e.symm := advance_assoc_kernel D z₂ q hq
  rw [Measure.comp_assoc, Kernel.comp_map _ _ e.symm.measurable, hAssoc, ← Kernel.map_comp,
    Kernel.parallelComp_comp_prod, Kernel.id_comp, ← Kernel.comp_assoc,
    Kernel.parallelComp_comp_prod, Kernel.id_comp, Kernel.comp_id]

private def earlierSchedule (z₁ z₂ q : Level) : ℕ → Level
  | 0 => 1
  | 1 => q
  | 2 => z₂
  | 3 => z₁
  | _ + 4 => 0

private theorem earlierSchedule_antitone {z₁ z₂ q : Level} (hz : z₁ ≤ z₂) (hq : z₂ ≤ q) :
    Antitone (earlierSchedule z₁ z₂ q) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact q.property.2
  | 1 => exact hq
  | 2 => exact hz
  | 3 => exact z₁.property.1
  | _ + 4 => exact le_rfl

private abbrev earlierOldFork : FiniteTerminalGenealogy 1 :=
  .fork (.advance .leaf) (.advance .leaf)

private abbrev earlierSide₂ : FiniteTerminalGenealogy 2 := .advance (.advance .leaf)

private abbrev earlierSide₁ : FiniteTerminalGenealogy 3 := .advance earlierSide₂

private abbrev earlierFork₂ : FiniteTerminalGenealogy 2 :=
  .fork earlierSide₂ (.advance earlierOldFork)

private abbrev earlierFork₁ : FiniteTerminalGenealogy 3 :=
  .fork earlierSide₁ (.advance earlierFork₂)

private abbrev earlierTree : FiniteTerminalGenealogy 4 := .advance earlierFork₁

private def earlierLabels : Fin 4 ≃ SpinAddress earlierTree where
  toFun i := if i = 0 then .inr (.inr (.inl ())) else if i = 1 then .inl ()
    else if i = 2 then .inr (.inr (.inr ())) else .inr (.inl ())
  invFun
    | .inr (.inr (.inl _)) => 0
    | .inl _ => 1
    | .inr (.inr (.inr _)) => 2
    | .inr (.inl _) => 3
  left_inv i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  right_inv a := by
    rcases a with u | u | u | u <;> cases u <;> rfl

private def earlierOriginal (z₁ z₂ q : Level) (hz : z₁ ≤ z₂) (hq : z₂ ≤ q) : OriginalTree 4 :=
  ⟨4, earlierTree, earlierSchedule z₁ z₂ q,
    ⟨earlierSchedule_antitone hz hq, rfl, rfl⟩, earlierLabels⟩

private theorem earlierOriginal_meets (z₁ z₂ q : Level) (hz : z₁ ≤ z₂) (hq : z₂ ≤ q)
    (i j : Fin 4) :
    pairMeet (earlierOriginal z₁ z₂ q hz hq) (i,j) =
      if i = j then 1 else if i = 1 ∨ j = 1 then z₁ else if i = 3 ∨ j = 3 then z₂ else q := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl

private def earlierRead₂ {m : ℕ} (R : CascadeRow m) (z₂ q : Level)
    (y : RowEntrance m × RowRecords m earlierFork₂) : Configuration m × RowEntrance m :=
  (spinAt (T := earlierSide₂) () y.2.1, advanceRowEntrance R z₂ q (y.1,y.2.2.1))

private theorem earlierRead₂_measurable {m : ℕ} (R : CascadeRow m) (z₂ q : Level) :
    Measurable (earlierRead₂ R z₂ q) :=
  ((measurable_observationLeafSpin earlierSide₂ ()).comp measurable_snd.fst).prodMk
    ((measurable_advanceRowEntrance R z₂ q).comp (measurable_fst.prodMk measurable_snd.snd.fst))

private def earlierRead₁ {m : ℕ} (R : CascadeRow m) (z₁ z₂ q : Level)
    (y : RowEntrance m × RowRecords m earlierFork₁) :
    Configuration m × Configuration m × RowEntrance m :=
  (spinAt (T := earlierSide₁) () y.2.1,
    earlierRead₂ R z₂ q (advanceRowEntrance R z₁ z₂ (y.1,y.2.2.1),y.2.2.2))

private theorem earlierRead₁_measurable {m : ℕ} (R : CascadeRow m) (z₁ z₂ q : Level) :
    Measurable (earlierRead₁ R z₁ z₂ q) :=
  ((measurable_observationLeafSpin earlierSide₁ ()).comp measurable_snd.fst).prodMk
    ((earlierRead₂_measurable R z₂ q).comp
      (((measurable_advanceRowEntrance R z₁ z₂).comp (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk
        measurable_snd.snd.snd))

private theorem earlierObservedKernel (D : Trial) (z₁ z₂ q : Level) (hz : z₁ ≤ z₂) (hq : z₂ ≤ q) :
    let R := physicalRow D
    let sch := earlierSchedule z₁ z₂ q
    observe R sch (rowScheduleKernel R sch) earlierFork₁ (earlierRead₁ R z₁ z₂ q) =
      rowTerminalFromV3 R z₁ ×ₖ
        ((rowTerminalFromV3 R z₂ ×ₖ rowFieldEndpointV3 R z₂ q) ∘ₖ rowFieldEndpointV3 R z₁ z₂) := by
  intro R sch
  let hR := physicalSourceRow_admissible D
  have hs := earlierSchedule_antitone hz hq
  let edge := rowScheduleKernel R sch
  have hEdge := Subdivision.rowScheduleKernel_markov_admissible R hR sch hs
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  have hEnd (i : ℕ) :
      rowEndpointKernel R (sch (i+1)) (sch i) (edge i) = rowFieldEndpointV3 R (sch (i+1)) (sch i) := rfl
  have h0 : sch 0 = 1 := rfl
  have hStop : observe R sch edge (.advance earlierOldFork)
      (fun y => advanceRowEntrance R z₂ q (y.1,y.2.1)) = rowFieldEndpointV3 R z₂ q := by
    change observe R sch edge (.advance earlierOldFork)
      (fun y => Prod.fst (advanceRowEntrance R (sch 2) (sch 1) (y.1,y.2.1),y.2.2)) = _
    rw [observe_advance R sch edge hEdge _ _ measurable_fst, observe_entry R sch edge hEdge,
      Kernel.id_comp, hEnd]
    rfl
  have hSecond : observe R sch edge earlierFork₂ (earlierRead₂ R z₂ q) =
      rowTerminalFromV3 R z₂ ×ₖ rowFieldEndpointV3 R z₂ q := by
    have hSpin : Measurable (fun y : RowEntrance D.N × RowRecords D.N earlierSide₂ =>
        spinAt (T := earlierSide₂) () y.2) :=
      (measurable_observationLeafSpin earlierSide₂ ()).comp measurable_snd
    have hField : Measurable (fun y : RowEntrance D.N × RowRecords D.N (.advance earlierOldFork) =>
        advanceRowEntrance R z₂ q (y.1,y.2.1)) :=
      (measurable_advanceRowEntrance _ _ _).comp (measurable_fst.prodMk measurable_snd.fst)
    change observe R sch edge (.fork earlierSide₂ (.advance earlierOldFork)) _ = _
    rw [show earlierRead₂ R z₂ q = fun y =>
        ((fun w : RowEntrance D.N × RowRecords D.N earlierSide₂ => spinAt (T := earlierSide₂) () w.2)
          (y.1,y.2.1),
         (fun w : RowEntrance D.N × RowRecords D.N (.advance earlierOldFork) =>
            advanceRowEntrance R z₂ q (w.1,w.2.1)) (y.1,y.2.2)) from rfl,
      observe_fork R sch edge hEdge _ _ _ hSpin _ hField,
      observe_terminal R hR sch h0 hs edge hEdge ha, hStop]
    rfl
  have hNext : observe R sch edge (.advance earlierFork₂) (fun y =>
      earlierRead₂ R z₂ q (advanceRowEntrance R z₁ z₂ (y.1,y.2.1),y.2.2)) =
      (rowTerminalFromV3 R z₂ ×ₖ rowFieldEndpointV3 R z₂ q) ∘ₖ rowFieldEndpointV3 R z₁ z₂ := by
    change observe R sch edge (.advance earlierFork₂) (fun y =>
      earlierRead₂ R z₂ q (advanceRowEntrance R (sch 3) (sch 2) (y.1,y.2.1),y.2.2)) = _
    rw [observe_advance R sch edge hEdge _ _ (earlierRead₂_measurable _ _ _), hSecond, hEnd]
    rfl
  have hSpin : Measurable (fun y : RowEntrance D.N × RowRecords D.N earlierSide₁ =>
      spinAt (T := earlierSide₁) () y.2) :=
    (measurable_observationLeafSpin earlierSide₁ ()).comp measurable_snd
  have hTail : Measurable (fun y : RowEntrance D.N × RowRecords D.N (.advance earlierFork₂) =>
      earlierRead₂ R z₂ q (advanceRowEntrance R z₁ z₂ (y.1,y.2.1),y.2.2)) :=
    (earlierRead₂_measurable _ _ _).comp (((measurable_advanceRowEntrance _ _ _).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  change observe R sch edge (.fork earlierSide₁ (.advance earlierFork₂)) _ = _
  rw [show earlierRead₁ R z₁ z₂ q = fun y =>
      ((fun w : RowEntrance D.N × RowRecords D.N earlierSide₁ => spinAt (T := earlierSide₁) () w.2)
        (y.1,y.2.1),
       (fun w : RowEntrance D.N × RowRecords D.N (.advance earlierFork₂) =>
        earlierRead₂ R z₂ q (advanceRowEntrance R z₁ z₂ (w.1,w.2.1),w.2.2)) (y.1,y.2.2)) from rfl,
    observe_fork R sch edge hEdge _ _ _ hSpin _ hTail,
    observe_terminal R hR sch h0 hs edge hEdge ha, hNext]
  rfl

private theorem observe_rawLaw {m j : ℕ} {B : Type} [MeasurableSpace B] (R : CascadeRow m)
    (q : ℕ → Level) [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i))
    (ha : ∀ i x, edge i x = freshEdge R x.1 (q (i+1)) (q i) x.2)
    (T : FiniteTerminalGenealogy j)
    (f : RowEntrance m × RowRecords m T → B) (hf : Measurable f) :
    (rawLaw R q T).map (fun y => f ((y.1,0), y.2)) =
      observe R q edge T f ∘ₘ (rowRoot R).map (fun g => (g,0)) := by
  let K := rowRecordKernel R q edge T
  let init : Couplings m → RowEntrance m := fun g => (g,0)
  let := rowRecordKernel_markov R q edge he T
  have hi : Measurable init := measurable_id.prodMk measurable_const
  change (rawLaw R q T).map (f ∘ Prod.map init id) = _
  rw [rawLaw_eq_compProd R q edge he ha T, ← Measure.map_map hf (hi.prodMap measurable_id)]
  change ((rowRoot R ⊗ₘ K.comap init hi).map (Prod.map init id)).map f = _
  rw [map_compProd_comap _ K init hi, Measure.compProd_eq_comp_prod, Measure.map_comp _ _ hf]
  rfl

private theorem earlier_rawLaw (D : Trial) (z₁ z₂ q : Level) (hz : z₁ ≤ z₂) (hq : z₂ ≤ q) :
    let R := physicalRow D
    (rawLaw R (earlierSchedule z₁ z₂ q) earlierTree).map (fun y : RawSample D.N earlierTree =>
      MeasurableEquiv.prodAssoc.symm
        (earlierRead₁ R z₁ z₂ q (rowPrefixEntrance R 0 z₁ (y.1,y.2.1),y.2.2))) =
      retainedEntranceLaw D z₂ q (retainedPrefixLaw D z₁ z₂) := by
  intro R
  let hR := physicalSourceRow_admissible D
  let := (normalizedRowLawsV3.1 D.N R hR).1
  let sch := earlierSchedule z₁ z₂ q
  let edge := rowScheduleKernel R sch
  have hs := earlierSchedule_antitone hz hq
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR sch hs
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  let e : Entrance D.N ≃ᵐ Configuration D.N × Configuration D.N × RowEntrance D.N :=
    MeasurableEquiv.prodAssoc
  let f := e.symm ∘ earlierRead₁ R z₁ z₂ q
  have hf : Measurable f := e.symm.measurable.comp (earlierRead₁_measurable R z₁ z₂ q)
  let F := fun y : RowEntrance D.N × RowRecords D.N earlierTree =>
    f (advanceRowEntrance R (sch 4) (sch 3) (y.1,y.2.1),y.2.2)
  have hF : Measurable F := hf.comp
    (((measurable_advanceRowEntrance _ _ _).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd)
  change (rawLaw R sch earlierTree).map (fun y => F ((y.1,0),y.2)) = _
  rw [observe_rawLaw R sch edge he ha earlierTree F hF]
  change observe R sch edge (.advance earlierFork₁)
    (fun y => f (advanceRowEntrance R (sch 4) (sch 3) (y.1,y.2.1),y.2.2)) ∘ₘ
    (rowRoot R).map (fun g => (g,0)) = _
  rw [observe_advance R sch edge he earlierFork₁ f hf, ← Measure.comp_assoc,
    show rowEndpointKernel R (sch 4) (sch 3) (edge 3) = rowFieldEndpointV3 R 0 z₁ from rfl]
  have hMap : observe R sch edge earlierFork₁ f =
      (observe R sch edge earlierFork₁ (earlierRead₁ R z₁ z₂ q)).map e.symm := by
    unfold observe f
    rw [Kernel.map_comp_right _ (earlierRead₁_measurable R z₁ z₂ q) e.symm.measurable]
  rw [hMap, earlierObservedKernel D z₁ z₂ q hz hq, retainedEntrance_expansion D z₁ z₂ q hz hq]
  rfl

private def earlierObservedRead (m : ℕ) (y : ObservedTreeSample m 4 3) : Entrance m :=
  ((y.2.1 1,y.2.1 3),(y.1,y.2.2 0))

private theorem earlierObservedRead_measurable (m : ℕ) : Measurable (earlierObservedRead m) := by
  have hσ (i : Fin 4) : Measurable (fun y : ObservedTreeSample m 4 3 => y.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  exact ((hσ 1).prodMk (hσ 3)).prodMk
    (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin 3)).comp measurable_snd.snd))

private theorem earlier_observedLaw (D : Trial) (z₁ z₂ q : Level)
    (hz : z₁ ≤ z₂) (hq : z₂ < q) (path : Fin 3 → Fin 4) (mark : Fin 3 → Level)
    (hp : path 0 = 0) (hm : mark 0 = q) :
    (observedTreeLaw (physicalRow D) (earlierOriginal z₁ z₂ q hz hq.le) path mark).map
      (earlierObservedRead D.N) = retainedEntranceLaw D z₂ q (retainedPrefixLaw D z₁ z₂) := by
  let G := earlierOriginal z₁ z₂ q hz hq.le
  let R := physicalRow D
  let read : RawSample D.N G.tree → ObservedTreeSample D.N 4 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hRead : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  change ((rawLaw R G.level G.tree).map read).map (earlierObservedRead D.N) = _
  rw [Measure.map_map (earlierObservedRead_measurable _) hRead]
  have hEq (y : RawSample D.N earlierTree) :
      (earlierObservedRead D.N ∘ read) y =
        MeasurableEquiv.prodAssoc.symm (earlierRead₁ R z₁ z₂ q (rowPrefixEntrance R 0 z₁ (y.1,y.2.1),y.2.2)) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change fieldAlong R G.level earlierTree (G.labels (path 0)) 0 y.2 (mark 0) =
        edgeField R z₂ (edgeField R z₁ (edgeField R 0 0 y.2.1 z₁) y.2.2.2.1 z₂)
          y.2.2.2.2.2.1 q
    rw [hp, hm]
    change fieldAlong R (earlierSchedule z₁ z₂ q) earlierTree (.inr (.inr (.inl ()))) 0 y.2 q = _
    simp [fieldAlong, earlierSchedule, observedSegment,
      not_le.mpr hq, not_le.mpr (lt_of_le_of_lt hz hq), hq.le]
  rw [funext hEq]
  exact earlier_rawLaw D z₁ z₂ q hz hq.le

private theorem observedTreeLaw_relabel {m k k' l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (e : Fin k' ≃ Fin k) (path : Fin l → Fin k) (mark : Fin l → Level) :
    let J : OriginalTree k' := {G with labels := e.trans G.labels}
    let select := fun y : ObservedTreeSample m k l => (y.1, y.2.1 ∘ e, y.2.2)
    (observedTreeLaw R G path mark).map select = observedTreeLaw R J (e.symm ∘ path) mark := by
  intro J select
  have hSelect : Measurable select :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp measurable_snd.fst).prodMk measurable_snd.snd)
  let read : RawSample m G.tree → ObservedTreeSample m k l := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hRead : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  change ((rawLaw R G.level G.tree).map read).map select = _
  rw [Measure.map_map hSelect hRead, observedTreeLaw]
  congr 1
  funext y
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i) =
    fieldAlong R G.level G.tree (G.labels (e (e.symm (path i)))) 0 y.2 (mark i)
  rw [Equiv.apply_symm_apply]

def EarlierSideRoles {H : HistoryTree 2} (X : ConnectedSummand H) (z₁ z₂ q : Level) : Prop :=
  ∃ e : Fin 4 ≃ Fin X.arity,
    e 0 = X.original 0 ∧ e 2 = X.original 1 ∧
    (e 0,e 1) = X.first ∧ (e 2,e 3) = X.second ∧
    ∀ i j, pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i = 1 ∨ j = 1 then z₁ else if i = 3 ∨ j = 3 then z₂ else q

theorem retainedSummandRead_map_eq_of_earlierSides {D : Trial} {H : HistoryTree 2}
    (X : ConnectedSummand H) (z₁ z₂ q : Level) (hz : z₁ ≤ z₂) (hq : z₂ < q)
    (roles : EarlierSideRoles X z₁ z₂ q) :
    (physicalSummandLaw D X 0 1).map (retainedSummandRead (D := D) X) =
      retainedEntranceLaw D z₂ q (retainedPrefixLaw D z₁ z₂) := by
  obtain ⟨e,hOld₀,hOld₁,hFirst,hSecond,hMeet⟩ := roles
  let G := X.history.original
  let R := physicalRow D
  let J : OriginalTree 4 := {G with labels := e.trans G.labels}
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 0 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 0, X.original 1)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let paths : Fin 3 → Fin 4 := e.symm ∘ path
  let select := fun y : ObservedTreeSample D.N X.arity 3 => (y.1, y.2.1 ∘ e, y.2.2)
  have hSelect : Measurable select :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hp : paths 0 = 0 := by
    change e.symm (X.original 0) = 0
    rw [← hOld₀,Equiv.symm_apply_apply]
  have hm : mark 0 = q := by
    change pairMeet G (X.original 0, X.original 1) = q
    rw [← hOld₀, ← hOld₁, hMeet]
    rfl
  have hmatch (i j : Fin 4) : meetLevel J.level (J.labels i) (J.labels j) =
      pairMeet (earlierOriginal z₁ z₂ q hz hq.le) (i,j) :=
    (hMeet i j).trans (earlierOriginal_meets z₁ z₂ q hz hq.le i j).symm
  have hObs := observedRecordSubdivisionV3 D.N 4 3 R (physicalSourceRow_admissible D) J
    (earlierOriginal z₁ z₂ q hz hq.le) hmatch paths mark
  have hr : retainedSummandRead (D := D) X = earlierObservedRead D.N ∘ select := by
    funext y
    change ((y.2.1 X.first.2,y.2.1 X.second.2),(y.1,y.2.2 0)) =
      ((y.2.1 (e 1),y.2.1 (e 3)),(y.1,y.2.2 0))
    rw [← hFirst, ← hSecond]
  rw [hr, ← Measure.map_map (earlierObservedRead_measurable _) hSelect]
  change ((observedTreeLaw R G path mark).map select).map (earlierObservedRead D.N) = _
  rw [observedTreeLaw_relabel R G e path mark]
  change (observedTreeLaw R J paths mark).map (earlierObservedRead D.N) = _
  rw [hObs]
  exact earlier_observedLaw D z₁ z₂ q hz hq paths mark hp hm

theorem physicalSummand_earlierSides_transport {D : Trial} {Hₐ H_b : HistoryTree 2}
    (Xₐ : ConnectedSummand Hₐ) (X_b : ConnectedSummand H_b) (z₁ z₂ a b : Level)
    (hz : z₁ ≤ z₂) (ha : z₂ < a) (hab : a ≤ b)
    (rolesₐ : EarlierSideRoles Xₐ z₁ z₂ a) (roles_b : EarlierSideRoles X_b z₁ z₂ b) :
    (physicalSummandLaw D X_b 0 1).map (retainedSummandRead (D := D) X_b) =
      advance D a b ∘ₘ (physicalSummandLaw D Xₐ 0 1).map (retainedSummandRead (D := D) Xₐ) := by
  rw [retainedSummandRead_map_eq_of_earlierSides X_b z₁ z₂ b hz (ha.trans_le hab) roles_b,
    retainedSummandRead_map_eq_of_earlierSides Xₐ z₁ z₂ a hz ha rolesₐ]
  exact retainedEntrance_transport D z₂ a b ha.le hab (retainedPrefixLaw D z₁ z₂)

set_option maxHeartbeats 700000 in

theorem physicalSourceMoment_eq_retainedChildMeans {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    (hne : X.original 0 ≠ X.original 1) (h₁ : X.first.1 = X.original 0)
    (h₂ : X.second.1 = X.original 1)
    (hs : ∀ i, i = X.original 0 ∨ i = X.original 1 → i ≠ X.first.2 ∧
      pairMeet X.history.original (i,X.first.2) ≤ pairMeet X.history.original (X.original 0,X.original 1))
    (ht : ∀ i, i = X.original 0 ∨ i = X.original 1 → i ≠ X.second.2 ∧
      pairMeet X.history.original (i,X.second.2) ≤ pairMeet X.history.original (X.original 0,X.original 1)) :
    let P := physicalSummandLaw D X 0 1
    let q := pairMeet X.history.original (X.original 0,X.original 1)
    let z₁ := pairMeet X.history.original X.first
    let z₂ := pairMeet X.history.original X.second
    physicalSourceMoment D X 0 1 (fun _ => 1) =
      ∫ x, retainedChildMean D q z₁ Prod.fst x * retainedChildMean D q z₂ Prod.snd x
        ∂P.map (retainedSummandRead (D := D) X) := by
  intro P q z₁ z₂
  let R := physicalRow D
  let G := X.history.original
  let K := Kernel.prodMkLeft (SpinPair D.N) (thermalPairFromV3 R q)
  let μ := P.map (retainedSummandRead (D := D) X)
  let W := fun p : SpinPair D.N × SpinPair D.N =>
    defect D z₁ (p.2.1,p.1.1) * defect D z₂ (p.2.2,p.1.2)
  let toSpins : Entrance D.N × SpinPair D.N → SpinPair D.N × SpinPair D.N :=
    fun y => (y.1.1,y.2)
  let F := W ∘ toSpins
  let read := fun y : ObservedTreeSample D.N X.arity 3 =>
    (retainedSummandRead (D := D) X y,(y.2.1 (X.original 0),y.2.1 (X.original 1)))
  let p := fun y : RawSample D.N G.tree => (fun i => spinAt (G.labels i) y.2)
  have hp : Measurable p := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  let _ : IsProbabilityMeasure (rawLaw R G.level G.tree) :=
    (normalizedRowLawsV3.1 D.N R (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hPMap : IsProbabilityMeasure (P.map (fun y => y.2.1)) := by
    change IsProbabilityMeasure ((physicalSummandLaw D X 0 1).map (fun y => y.2.1))
    rw [physicalSummand_map_spins]
    exact (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff measurable_snd.fst.aemeasurable).1 hPMap
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (retainedSummandRead_measurable X).aemeasurable).2 inferInstance
  let := rowTerminalFromV3_markov R (physicalSourceRow_admissible D) q
  let _ : IsMarkovKernel K := by dsimp [K, thermalPairFromV3]; infer_instance
  have hW : Measurable W := measurable_of_finite W
  have hToSpins : Measurable toSpins := measurable_fst.fst.prodMk measurable_snd
  have hF : Measurable F := hW.comp hToSpins
  have hRead : Measurable read := (retainedSummandRead_measurable X).prodMk
    (((measurable_pi_apply (X.original 0)).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply (X.original 1)).comp measurable_snd.fst))
  have hFI : Integrable F (μ ⊗ₘ K) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 4 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    change |defect D z₁ (y.2.1,y.1.1.1) * defect D z₂ (y.2.2,y.1.1.2)| ≤ 4
    rw [abs_mul]
    have h₁ := defect_abs_le D z₁ (y.2.1,y.1.1.1)
    have h₂ := defect_abs_le D z₂ (y.2.2,y.1.1.2)
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hLaw : P.map read = μ ⊗ₘ K := physicalSummand_retained_joint X hne hs ht
  have hPay (y : ObservedTreeSample D.N X.arity 3) :
      physicalRawPair D G X.first y.2.1 * physicalRawPair D G X.second y.2.1 = F (read y) := by
    change (overlap D.N (y.2.1 X.first.1) (y.2.1 X.first.2) - expectedSelfOverlap D z₁) *
      (overlap D.N (y.2.1 X.second.1) (y.2.1 X.second.2) - expectedSelfOverlap D z₂) = F (read y)
    rw [h₁,h₂]
    rfl
  have hPayInt : (∫ y, physicalRawPair D G X.first y.2.1 * physicalRawPair D G X.second y.2.1 ∂P) =
      ∫ y, F (read y) ∂P := integral_congr_ae (ae_of_all _ hPay)
  simp only [physicalSourceMoment, one_mul]
  change (∫ y, physicalRawPair D G X.first y.2.1 * physicalRawPair D G X.second y.2.1 ∂P) = _
  rw [hPayInt, ← integral_map hRead.aemeasurable hF.aestronglyMeasurable, hLaw, Measure.integral_compProd hFI]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ σ, F (x,σ) ∂thermalPairFromV3 R q x.2) = _
  rw [thermalPairFromV3, Kernel.prod_apply]
  exact integral_prod_mul (fun σ => defect D z₁ (σ,x.1.1)) (fun σ => defect D z₂ (σ,x.1.2))

theorem physicalSourceMoment_eq_earlierSideMeans {D : Trial} {H : HistoryTree 2}
    (X : ConnectedSummand H) (z₁ z₂ q : Level) (hz : z₁ ≤ z₂) (hq : z₂ < q)
    (roles : EarlierSideRoles X z₁ z₂ q) :
    physicalSourceMoment D X 0 1 (fun _ => 1) =
      ∫ x, retainedChildMean D q z₁ Prod.fst x * retainedChildMean D q z₂ Prod.snd x
        ∂retainedEntranceLaw D z₂ q (retainedPrefixLaw D z₁ z₂) := by
  have hLaw := retainedSummandRead_map_eq_of_earlierSides (D := D) X z₁ z₂ q hz hq roles
  obtain ⟨e,hOld₀,hOld₁,hFirst,hSecond,hMeet⟩ := roles
  have hOriginal : X.original 0 ≠ X.original 1 := by
    rw [← hOld₀, ← hOld₁]
    exact fun h => (by decide : (0 : Fin 4) ≠ 2) (e.injective h)
  have hLeft : X.first.1 = X.original 0 :=
    (congrArg Prod.fst hFirst).symm.trans hOld₀
  have hRight : X.second.1 = X.original 1 :=
    (congrArg Prod.fst hSecond).symm.trans hOld₁
  have hSide₁ : e 1 = X.first.2 := congrArg Prod.snd hFirst
  have hSide₂ : e 3 = X.second.2 := congrArg Prod.snd hSecond
  have hOriginalMeet : pairMeet X.history.original (X.original 0,X.original 1) = q := by
    rw [← hOld₀, ← hOld₁, hMeet]
    rfl
  have hFirstMeet : pairMeet X.history.original X.first = z₁ := by
    rw [← hFirst, hMeet]
    rfl
  have hSecondMeet : pairMeet X.history.original X.second = z₂ := by
    rw [← hSecond, hMeet]
    rfl
  have hStored (l : Fin 4) (hl : l = 1 ∨ l = 3) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
      e i ≠ e l ∧ pairMeet X.history.original (e i,e l) ≤ q := by
    have hne : i ≠ l := by rcases hl with rfl | rfl <;> rcases hi with rfl | rfl <;> decide
    refine ⟨fun he => hne (e.injective he), ?_⟩
    rcases hl with rfl | rfl <;> rcases hi with rfl | rfl
    all_goals
      rw [hMeet]
      first | exact hz.trans hq.le | exact hq.le
  have hStored₁ (i) (hi : i = X.original 0 ∨ i = X.original 1) :
      i ≠ X.first.2 ∧ pairMeet X.history.original (i,X.first.2) ≤ pairMeet X.history.original (X.original 0,X.original 1) := by
    rcases hi with rfl | rfl
    · simpa only [hOld₀,hSide₁,hOriginalMeet] using hStored 1 (.inl rfl) 0 (.inl rfl)
    · simpa only [hOld₁,hSide₁,hOriginalMeet] using hStored 1 (.inl rfl) 2 (.inr rfl)
  have hStored₂ (i) (hi : i = X.original 0 ∨ i = X.original 1) :
      i ≠ X.second.2 ∧ pairMeet X.history.original (i,X.second.2) ≤ pairMeet X.history.original (X.original 0,X.original 1) := by
    rcases hi with rfl | rfl
    · simpa only [hOld₀,hSide₂,hOriginalMeet] using hStored 3 (.inr rfl) 0 (.inl rfl)
    · simpa only [hOld₁,hSide₂,hOriginalMeet] using hStored 3 (.inr rfl) 2 (.inr rfl)
  simpa only [hOriginalMeet,hFirstMeet,hSecondMeet,hLaw] using
    physicalSourceMoment_eq_retainedChildMeans (D := D) X hOriginal hLeft hRight hStored₁ hStored₂

end RouteSingleForkPhysicalState
end SKUpper
