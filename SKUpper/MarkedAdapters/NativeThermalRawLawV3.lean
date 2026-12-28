module
public import SKUpper.MarkedAdapters.NativeThermalIntegralV3
public import SKUpper.Marked.SubdivisionObservedRecords

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def rawThermalRetainedV3 {m d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (z : RawSample m T) : RawSample m T :=
  (z.1,retainedThermalRecordV3 q (meetLevel q a b) T (fun c => c = a ∨ c = b) z.2)

theorem measurable_rawThermalRetainedV3 {m d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : Measurable (rawThermalRetainedV3 (m := m) q T a b) :=
  measurable_fst.prodMk ((measurable_retainedThermalRecordV3 _ _ _ _).comp measurable_snd)

def rawThermalDrawV3 {m d : ℕ} {T : FiniteTerminalGenealogy d} (a b : SpinAddress T)
    (z : RawSample m T) : Configuration m × Configuration m := (spinAt a z.2,spinAt b z.2)

theorem measurable_rawThermalDrawV3 {m d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : Measurable (rawThermalDrawV3 (m := m) a b) :=
  (((measurable_observationLeafSpin T a).prodMk (measurable_observationLeafSpin T b))).comp measurable_snd

def rawThermalEntryV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (z : RawSample m T) : RowEntrance m := thermalForkEntryV3 R q T a b (z.1,0) z.2

theorem measurable_rawThermalEntryV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) : Measurable (rawThermalEntryV3 R q T a b) :=
  measurable_fst.prodMk ((measurable_fieldAlong R q T a (meetLevel q a b)).comp
    (measurable_const.prodMk measurable_snd))

theorem rawThermalEntryV3_retained {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (z : RawSample m T) :
    rawThermalEntryV3 R q T a b (rawThermalRetainedV3 q T a b z) = rawThermalEntryV3 R q T a b z := by
  refine Prod.ext rfl ?_
  exact fieldAlong_retainedThermalRecordV3 R q hq _ T _ a 0 z.2 _ (.inl le_rfl)

def rawThermalContinuationV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : Kernel (RawSample m T) (Configuration m × Configuration m) :=
  (thermalPairFromV3 R (meetLevel q a b)).comap (rawThermalEntryV3 R q T a b)
    (measurable_rawThermalEntryV3 R q T a b)

theorem rawThermalContinuationV3_markov {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) : IsMarkovKernel (rawThermalContinuationV3 R q T a b) := by
  unfold rawThermalContinuationV3 thermalPairFromV3
  let := rowTerminalFromV3_markov R hR (meetLevel q a b)
  infer_instance

private theorem rawThermalProductIntegralsV3 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (hab : a ≠ b)
    (φ : Configuration m × Configuration m → ENNReal) (hφ : Measurable φ)
    (F : RawSample m T → ENNReal) (hF : Measurable F) :
    let μ := rawLaw R q T
    let keep := rawThermalRetainedV3 q T a b
    let κ := rawThermalContinuationV3 R q T a b
    (∫⁻ y, F (keep y) * φ (rawThermalDrawV3 a b y) ∂μ) =
      ∫⁻ y, F (keep y) * (∫⁻ s, φ s ∂κ y) ∂μ := by
  intro μ keep κ
  let := (normalizedRowLawsV3.1 m R hR).1
  let edge := rowScheduleKernel R q
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR q hq
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR q
  let := rowRecordKernel_markov R q edge he T
  let hRoot : IsMarkovKernel (rowRootRecordKernel R q edge T) := Kernel.IsMarkovKernel.comap _ _
  have hLeft : Measurable (fun y => F (keep y) * φ (rawThermalDrawV3 a b y)) :=
    (hF.comp (measurable_rawThermalRetainedV3 _ _ _ _)).mul
      (hφ.comp (measurable_rawThermalDrawV3 _ _ _))
  have hRight : Measurable (fun y => F (keep y) * (∫⁻ s, φ s ∂κ y)) :=
    (hF.comp (measurable_rawThermalRetainedV3 _ _ _ _)).mul hφ.lintegral_kernel
  change (∫⁻ y, F (keep y) * φ (rawThermalDrawV3 a b y) ∂rawLaw R q T) =
    ∫⁻ y, F (keep y) * (∫⁻ s, φ s ∂κ y) ∂rawLaw R q T
  rw [rawLaw_eq_compProd R q edge he ha T, Measure.lintegral_compProd hLeft, Measure.lintegral_compProd hRight]
  apply lintegral_congr
  intro g
  simp only [rowRootRecordKernel, Kernel.comap_apply, κ, rawThermalContinuationV3]
  exact rowThermalProductIntegralsV3 R hR q h0 hq edge he ha T a b hab (g,0) φ hφ
    (fun y => F (g,y)) (hF.comp (measurable_const.prodMk measurable_id))

theorem rawLaw_retainedThermalPairV3 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (hab : a ≠ b) :
    let μ := rawLaw R q T
    let keep := rawThermalRetainedV3 q T a b
    μ.map (fun y => (keep y,rawThermalDrawV3 a b y)) = (μ.map keep) ⊗ₘ rawThermalContinuationV3 R q T a b := by
  intro μ keep
  let κ := rawThermalContinuationV3 R q T a b
  let := (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.2 d q T h0 hq hd
  let := rawThermalContinuationV3_markov R hR q T a b
  have hKeep : Measurable keep := measurable_rawThermalRetainedV3 _ _ _ _
  have hDraw := measurable_rawThermalDrawV3 (m := m) T a b
  let _ : IsProbabilityMeasure (μ.map (fun y => (keep y,rawThermalDrawV3 a b y))) :=
    (Measure.isProbabilityMeasure_map_iff (hKeep.prodMk hDraw).aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro S H hS hH
  let F := S.indicator (fun _ : RawSample m T => (1 : ENNReal))
  let φ := H.indicator (fun _ : Configuration m × Configuration m => (1 : ENNReal))
  have hF : Measurable F := measurable_const.indicator hS
  have hφ : Measurable φ := measurable_const.indicator hH
  have hCoeff : Measurable (fun z => κ z H) := κ.measurable_coe hH
  rw [Measure.map_apply (hKeep.prodMk hDraw) (hS.prod hH),
    ← lintegral_indicator_one ((hKeep.prodMk hDraw) (hS.prod hH)), Measure.compProd_apply_prod hS hH]
  rw [← lintegral_indicator hS, lintegral_map (hCoeff.indicator hS) hKeep]
  calc
    _ = ∫⁻ y, F (keep y) * φ (rawThermalDrawV3 a b y) ∂μ := by
      apply lintegral_congr
      intro y
      by_cases hs : keep y ∈ S <;> by_cases hh : rawThermalDrawV3 a b y ∈ H <;>
        simp [F,φ,hs,hh]
    _ = ∫⁻ y, F (keep y) * (∫⁻ s, φ s ∂κ y) ∂μ :=
      rawThermalProductIntegralsV3 R hR q h0 hq T a b hab φ hφ F hF
    _ = _ := by
      apply lintegral_congr
      intro y
      have hState : κ (keep y) = κ y := by
        simp only [κ, rawThermalContinuationV3, Kernel.comap_apply]
        exact congrArg _ (rawThermalEntryV3_retained R q hq T a b y)
      rw [show (∫⁻ s, φ s ∂κ y) = κ y H from lintegral_indicator_one hH]
      by_cases hs : keep y ∈ S <;> simp [F, hs, hState]

end SKUpper.Marked
