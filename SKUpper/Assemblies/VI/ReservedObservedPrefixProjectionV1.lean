module
public import SKUpper.Assemblies.VI.ReservedCenteredProjectedPairV1
import all SKUpper.Assemblies.VI.ReservedCenteredProjectedPairV1
import all SKUpper.Assemblies.VI.ReservedNativeTriplePrefixV1
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

namespace SKUpper.Route
open Marked

def reservedObservedPrefixV1 {m : ℕ} (d : Level) (z : ObservedPrefixState m) :
    ObservedPrefixState m := (z.1, fun t => if t ≤ d then z.2 t else 0)

theorem measurable_reservedObservedPrefixV1 {m : ℕ} (d : Level) :
    Measurable (reservedObservedPrefixV1 (m := m) d) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro t
  by_cases h : t ≤ d
  · simpa only [reservedObservedPrefixV1, h, ite_true, Function.comp_def] using
      ((measurable_pi_apply t).comp (measurable_snd : Measurable
        ((Prod.snd) : ObservedPrefixState m → (Level → Fin m → ℝ))))
  · simpa only [reservedObservedPrefixV1, h, ite_false] using
      (measurable_const : Measurable (fun _ : ObservedPrefixState m => (0 : Fin m → ℝ)))

private theorem reservedObservedPrefix_compV1 {m : ℕ} {d e : Level} (h : d ≤ e) :
    reservedObservedPrefixV1 (m := m) d ∘ reservedObservedPrefixV1 e = reservedObservedPrefixV1 d := by
  funext z
  refine Prod.ext ?_ ?_
  · rfl
  · funext t
    by_cases ht : t ≤ d
    · simp [reservedObservedPrefixV1,ht,ht.trans h]
    · simp [reservedObservedPrefixV1,ht]

def reservedObservedPhysicalFiltrationV1 (D : Trial) :
    Filtration Level (inferInstance : MeasurableSpace (Sample D)) where
  seq d := MeasurableSpace.comap (reservedObservedPrefixV1 d ∘ physicalObservedPath D) inferInstance
  mono' := by
    intro d e he
    dsimp only
    rw [← reservedObservedPrefix_compV1 (m := D.N) he, Function.comp_assoc,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_reservedObservedPrefixV1 d).comap_le
  le' d := ((measurable_reservedObservedPrefixV1 d).comp (measurable_physicalObservedPath D)).comap_le

private theorem sampleObservedPrefix_preservesV1 {m : ℕ} (R : CascadeRow m)
    (d : Level) (z : ObservedPrefixState m) (w : VectorBrownianSample m) :
    reservedObservedPrefixV1 d (sampleObservedPrefix R d 1 z w) = reservedObservedPrefixV1 d z := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext t
    by_cases h : t ≤ d
    · simpa only [reservedObservedPrefixV1,h,ite_true] using preserve_observedField R h z w
    · simp only [reservedObservedPrefixV1,h,ite_false]

theorem centeredNativeSpineLaw_continuation_sndV1 (D : Trial) (d : Level) :
    ((centeredNativeSpineLawV1 D) ⊗ₘ rowObservedPrefixKernel (physicalRow D) d 1).snd =
      centeredNativeSpineLawV1 D := by
  let R := physicalRow D
  have hR := physicalSourceRow_admissible D
  let T : FiniteTerminalGenealogy 2 := .advance (.fork (.advance .leaf) (.advance .leaf))
  let sch (n : ℕ) : Level := if n = 0 then 1 else if n = 1 then d else 0
  have mono : Antitone sch := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [sch] at hij ⊢
    exact d.property.2
  let i : SpinAddress T := Sum.inl PUnit.unit
  let j : SpinAddress T := Sum.inr PUnit.unit
  let read (a : SpinAddress T) : RawSample D.N T → ObservedPrefixState D.N :=
    fun z => (z.1,fieldAlong R sch T a 0 z.2)
  have hMeas (a : SpinAddress T) : Measurable (read a) :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fieldAlong R sch T a t).comp (measurable_const.prodMk measurable_snd))
  let pair := fun z => (read i z,read j z)
  have hPair : Measurable pair := (hMeas i).prodMk (hMeas j)
  have hTwo := rawLaw_map_twoObservedSpines R hR sch (by rfl) mono (by rfl) T i j
  change (rawLaw R sch T).map pair =
    centeredNativeSpineLawV1 D ⊗ₘ rowObservedPrefixKernel R d 1 at hTwo
  change ((centeredNativeSpineLawV1 D ⊗ₘ rowObservedPrefixKernel R d 1).map Prod.snd) = _
  rw [← hTwo, Measure.map_map measurable_snd hPair]
  change (rawLaw R sch T).map (read j) = _
  exact rawLaw_map_observedSpine R hR sch (by rfl) mono (by rfl) T j

private def centeredObservedTestV1 (D : Trial) (f : Level) (z : ObservedPrefixState D.N) : ℝ :=
  enteringSelf D f z.1 (z.2 f) - expectedSelfOverlap D f

private theorem measurable_centeredObservedTestV1 (D : Trial) (f : Level) :
    Measurable (centeredObservedTestV1 D f) :=
  ((measurable_enteringSelf_uncurry D f).comp
    (measurable_fst.prodMk ((measurable_pi_apply f).comp measurable_snd))).sub_const _

private theorem centeredObservedTest_physicalV1 (D : Trial) (f : Level) (x : Sample D) :
    centeredObservedTestV1 D f (physicalObservedPath D x) = centeredSelf D f x := by
  change enteringSelf D f (physicalLawForkEntrance D f x).1 (physicalLawForkEntrance D f x).2 -
    expectedSelfOverlap D f = centeredSelf D f x
  rw [enteringSelf_physicalLawForkEntrance]
  rfl

private theorem observedContinuation_indicatorV1 (D : Trial) (d f : Level) (hdf : d ≤ f)
    (S : Set (ObservedPrefixState D.N)) (hS : MeasurableSet S) (x : ObservedPrefixState D.N) :
    (∫ y, (reservedObservedPrefixV1 d ⁻¹' S).indicator
      (centeredObservedTestV1 D f) y ∂rowObservedPrefixKernel (physicalRow D) d 1 x) =
      (reservedObservedPrefixV1 d ⁻¹' S).indicator
        (fun z => centeredFreshContinuationV1 D d f (z.1,z.2 d)) x := by
  let R := physicalRow D
  let obs := reservedObservedPrefixV1 (m := D.N) d
  let test := centeredObservedTestV1 D f
  let read := fun y : ObservedPrefixState D.N => enteringSelf D f x.1 (y.2 f) - expectedSelfOverlap D f
  let κ := rowObservedPrefixKernel R d 1
  let μ := freshEdge R x.1 d 1 (x.2 d)
  let Smp := sampleObservedPrefix R d 1 x
  have hSmp : Measurable Smp := (measurable_sampleObservedPrefix R d 1).comp measurable_prodMk_left
  have hObs : Measurable obs := measurable_reservedObservedPrefixV1 d
  have hRead : Measurable read :=
    ((measurable_enteringSelf_uncurry D f).comp
      (measurable_const.prodMk ((measurable_pi_apply f).comp measurable_snd))).sub_const _
  have hTest : Measurable test := measurable_centeredObservedTestV1 D f
  have hP : κ x = μ.map Smp := rowObservedPrefixKernel_apply R (physicalSourceRow_admissible D) d 1 x
  change (∫ y, (obs ⁻¹' S).indicator test y ∂κ x) = _
  rw [hP, integral_map hSmp.aemeasurable (hTest.indicator (hObs hS)).aestronglyMeasurable]
  by_cases hs : obs x ∈ S
  · have hEq (w : VectorBrownianSample D.N) : (obs ⁻¹' S).indicator test (Smp w) = read (Smp w) := by
      have hMem : Smp w ∈ obs ⁻¹' S := by
        change obs (Smp w) ∈ S
        rw [show obs (Smp w) = obs x from sampleObservedPrefix_preservesV1 R d x w]
        exact hs
      exact Set.indicator_of_mem hMem _
    simp_rw [hEq]
    rw [← integral_map hSmp.aemeasurable hRead.aestronglyMeasurable, ← hP,
      show (∫ y, read y ∂κ x) = centeredFreshContinuationV1 D d f (x.1,x.2 d) from
        centeredFreshContinuation_eq_observedV1 D d f hdf x]
    rw [Set.indicator_of_mem (show x ∈ reservedObservedPrefixV1 d ⁻¹' S from hs)]
  · have hEq (w : VectorBrownianSample D.N) : (obs ⁻¹' S).indicator test (Smp w) = 0 := by
      have hMem : Smp w ∉ obs ⁻¹' S := by
        change obs (Smp w) ∉ S
        rw [show obs (Smp w) = obs x from sampleObservedPrefix_preservesV1 R d x w]
        exact hs
      exact Set.indicator_of_notMem hMem _
    simp_rw [hEq, integral_zero]
    rw [Set.indicator_of_notMem (show x ∉ reservedObservedPrefixV1 d ⁻¹' S from hs)]

private theorem observedContinuation_indicator_integralV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (d f : Level) (hdf : d ≤ f) (S : Set (ObservedPrefixState D.N)) (hS : MeasurableSet S) :
    let μ := centeredNativeSpineLawV1 D
    let E := reservedObservedPrefixV1 d ⁻¹' S
    (∫ x, E.indicator (fun z => centeredFreshContinuationV1 D d f (z.1,z.2 d)) x ∂μ) =
      ∫ x, E.indicator (centeredObservedTestV1 D f) x ∂μ := by
  let μ := centeredNativeSpineLawV1 D
  let κ := rowObservedPrefixKernel (physicalRow D) d 1
  let E := reservedObservedPrefixV1 d ⁻¹' S
  let F := E.indicator (centeredObservedTestV1 D f)
  let G := E.indicator (fun z : ObservedPrefixState D.N =>
    centeredFreshContinuationV1 D d f (z.1,z.2 d))
  have hμ : (physicalLaw D).map (physicalObservedPath D) = μ := physicalLaw_map_observedPath dom
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure μ := hμ ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_physicalObservedPath D).aemeasurable).2 inferInstance
  let _ : IsMarkovKernel κ := rowObservedPrefixKernel_markov _ (physicalSourceRow_admissible D) d 1 d.property.2
  have meas : Measurable F := (measurable_centeredObservedTestV1 D f).indicator
    (measurable_reservedObservedPrefixV1 d hS)
  have hInt : Integrable (F ∘ Prod.snd) (μ ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).mono' (meas.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        change |E.indicator (centeredObservedTestV1 D f) z.2| ≤ 1
        by_cases h : z.2 ∈ E
        · rw [Set.indicator_of_mem h]
          exact centeredEntering_abs_le_oneV1 D f z.2.1 (z.2.2 f)
        · simp only [Set.indicator_of_notMem h,abs_zero,zero_le_one])
  change (∫ x, G x ∂μ) = ∫ x, F x ∂μ
  calc
    _ = ∫ x, ∫ y, (F ∘ Prod.snd) (x,y) ∂κ x ∂μ := by
      congr 1
      funext x
      exact (observedContinuation_indicatorV1 D d f hdf S hS x).symm
    _ = ∫ z, (F ∘ Prod.snd) z ∂μ ⊗ₘ κ :=
      (MeasureTheory.Measure.integral_compProd hInt).symm
    _ = _ := by
      have hMap : (∫ z, F z ∂(μ ⊗ₘ κ).map Prod.snd) =
          ∫ z, (F ∘ Prod.snd) z ∂μ ⊗ₘ κ :=
        integral_map measurable_snd.aemeasurable meas.aestronglyMeasurable
      rw [← hMap]
      change (∫ z, F z ∂(μ ⊗ₘ κ).snd) = _
      rw [centeredNativeSpineLaw_continuation_sndV1 D d]

theorem centeredFreshContinuation_ae_condExpV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (d f : Level) (hdf : d ≤ f) :
    (fun x => centeredFreshContinuationV1 D d f (physicalLawForkEntrance D d x)) =ᵐ[physicalLaw D]
      (physicalLaw D)[centeredSelf D f | reservedObservedPhysicalFiltrationV1 D d] := by
  let ambient : MeasurableSpace (Sample D) := inferInstance
  let μ := physicalLaw D
  let H := reservedObservedPhysicalFiltrationV1 D d
  let _ : MeasurableSpace (Sample D) := ambient
  let path := physicalObservedPath D
  let cap := reservedObservedPrefixV1 d ∘ path
  let pred := fun x : ObservedPrefixState D.N =>
    centeredFreshContinuationV1 D d f (x.1,x.2 d)
  let fresh := centeredObservedTestV1 D f
  have hp : Measurable path := measurable_physicalObservedPath D
  have hRaw : μ.map path = centeredNativeSpineLawV1 D := physicalLaw_map_observedPath dom
  have hCap : Measurable[H] cap := Measurable.of_comap_le le_rfl
  have hPred : Measurable pred :=
    (measurable_centeredFreshContinuationV1 D).comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_const.prodMk ((measurable_pi_apply d).comp measurable_snd))))
  have hPrefixPred (x : ObservedPrefixState D.N) : pred (reservedObservedPrefixV1 d x) = pred x := by
    simp [pred,reservedObservedPrefixV1]
  have hMeas : Measurable[H] (pred ∘ path) := by
    have he : pred ∘ cap = pred ∘ path := funext fun x => hPrefixPred (path x)
    rw [← he]
    exact hPred.comp hCap
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hF : Integrable (centeredSelf D f) μ := (integrable_const (1 : ℝ)).mono'
    ((centeredSelf_joint_measurable D).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact centeredSelf_abs_le_one D f x)
  have hPredInt : Integrable (pred ∘ path) μ := (integrable_const (1 : ℝ)).mono'
    (hPred.comp hp).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]
      let z := path x
      change |centeredFreshContinuationV1 D d f (z.1,z.2 d)| ≤ 1
      rw [centeredFreshContinuationV1,ite_eq_left hdf]
      let _ := (((restartKernel_of_rowKernel normalizedRowLawsV3.1) D.N
        (physicalRow D) (physicalSourceRow_admissible D)).2 z.1 d f (z.2 d) hdf).1
      exact realIntegral_abs_le_of_prob (fun u => centeredEntering_abs_le_oneV1 D f z.1 u))
  change (pred ∘ path) =ᵐ[μ] μ[centeredSelf D f | H]
  refine ae_eq_condExp_of_forall_setIntegral_eq ((reservedObservedPhysicalFiltrationV1 D).le d) hF
    (fun _ _ _ => hPredInt.integrableOn) ?_ hMeas.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  change MeasurableSet[MeasurableSpace.comap cap inferInstance] s at hs
  obtain ⟨S,hS,rfl⟩ := hs
  have mCap : Measurable cap := (measurable_reservedObservedPrefixV1 d).comp hp
  rw [← integral_indicator (mCap hS), ← integral_indicator (mCap hS)]
  have hLeft : (cap ⁻¹' S).indicator (pred ∘ path) =
      ((reservedObservedPrefixV1 d ⁻¹' S).indicator pred) ∘ path := by
    funext x
    rfl
  have hRight : (cap ⁻¹' S).indicator (centeredSelf D f) =
      ((reservedObservedPrefixV1 d ⁻¹' S).indicator fresh) ∘ path := by
    funext x
    change (cap ⁻¹' S).indicator (centeredSelf D f) x =
      (cap ⁻¹' S).indicator (fresh ∘ path) x
    rw [show fresh ∘ path = centeredSelf D f from funext (centeredObservedTest_physicalV1 D f)]
  rw [hLeft,hRight]
  have hm : MeasurableSet (reservedObservedPrefixV1 d ⁻¹' S) := measurable_reservedObservedPrefixV1 d hS
  have left : (∫ z, ((reservedObservedPrefixV1 d ⁻¹' S).indicator pred) z ∂μ.map path) =
      ∫ x, (((reservedObservedPrefixV1 d ⁻¹' S).indicator pred) ∘ path) x ∂μ :=
    integral_map hp.aemeasurable (hPred.indicator hm).aestronglyMeasurable
  have right : (∫ z, ((reservedObservedPrefixV1 d ⁻¹' S).indicator fresh) z ∂μ.map path) =
      ∫ x, (((reservedObservedPrefixV1 d ⁻¹' S).indicator fresh) ∘ path) x ∂μ :=
    integral_map hp.aemeasurable ((measurable_centeredObservedTestV1 D f).indicator hm).aestronglyMeasurable
  rw [← left, ← right, hRaw]
  exact observedContinuation_indicator_integralV1 dom d f hdf S hS

theorem selectedCenteredPrefix_product_condExpV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false paired key) (hPrefix : key.freshPart = .prefix) (ha : 0 ≤ a)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let M := P.native.source y
    let X := M.reservedSummand
    let f := if key.originalFirst then X.second else X.first
    let d := pairMeet X.history.original (X.original 0,f.1)
    let r := freeQuantile D (y.2 P.native.slot)
    d ≤ r →
    (∫ z, z.2.1*z.2.2 ∂P.native.paying.testLaw y) =
      ∫ x, reservedCenteredExterior D a y.1.2 (reservedOriginalMeetV2 key M) x *
        ((physicalLaw D)[centeredSelf D r | reservedObservedPhysicalFiltrationV1 D d]) x ∂physicalLaw D := by
  intro M X f d r hd
  rw [selectedCenteredPrefix_product_nativeProjectionV1 dom P hPrefix ha hy hd]
  apply integral_congr_ae
  filter_upwards [centeredFreshContinuation_ae_condExpV1 dom d r hd] with x hx
  rw [hx]

end SKUpper.Route
