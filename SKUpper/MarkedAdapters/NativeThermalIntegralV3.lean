module
public import SKUpper.MarkedAdapters.NativeThermalForkProductV3
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def thermalForkEntryV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (z : RowEntrance m) (y : RowRecords m T) :
    RowEntrance m :=
  (z.1,fieldAlong R q T a z.2 y (meetLevel q a b))

theorem measurable_thermalForkEntryV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (z : RowEntrance m) :
    Measurable (thermalForkEntryV3 R q T a b z) :=
  measurable_const.prodMk ((measurable_fieldAlong R q T a (meetLevel q a b)).comp
    (measurable_const.prodMk measurable_id))

def thermalPairFromV3 {m : ℕ} (R : CascadeRow m) (c : Level) :
    Kernel (RowEntrance m) (Configuration m × Configuration m) :=
  rowTerminalFromV3 R c ×ₖ rowTerminalFromV3 R c

private theorem observationCommonLevel_le_index {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : observationCommonLevel T a b ≤ d :=
  fieldNodeDepth_le T _ (fieldNodeDepth_commonFieldPathV3 T a b)

private theorem lintegral_of_retained_product {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (κ : Measure C) [SFinite κ]
    (keep : A → B) (draw : A → C) (hKeep : Measurable keep) (hDraw : Measurable draw)
    (h : μ.map (fun y => (keep y,draw y)) = (μ.map keep).prod κ)
    (F : B → ENNReal) (φ : C → ENNReal) (hF : Measurable F) (hφ : Measurable φ) :
    (∫⁻ y, F (keep y) * φ (draw y) ∂μ) = ∫⁻ y, F (keep y) * (∫⁻ s, φ s ∂κ) ∂μ := by
  have hTest : Measurable (fun yz : B × C => F yz.1 * φ yz.2) :=
    (hF.comp measurable_fst).mul (hφ.comp measurable_snd)
  have hMarginal : Measurable (fun y => F y * (∫⁻ s, φ s ∂κ)) := hF.mul measurable_const
  rw [← lintegral_map hTest (hKeep.prodMk hDraw), h,
    lintegral_prod _ hTest.aemeasurable, ← lintegral_map hMarginal hKeep]
  exact lintegral_congr fun y => lintegral_const_mul (μ := κ) (F y) hφ

private theorem thermalPair_from_fork {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i))
    (ha : ∀ i s, edge i s = freshEdge R s.1 (q (i+1)) (q i) s.2)
    (U V : FiniteTerminalGenealogy d) (a : SpinAddress U) (b : SpinAddress V) (z : RowEntrance m)
    (φ : Configuration m × Configuration m → ENNReal) (hφ : Measurable φ)
    (F : RowRecords m (.fork U V) → ENNReal) (hF : Measurable F) :
    let T := FiniteTerminalGenealogy.fork U V
    let keep := retainedThermalRecordV3 (m := m) q (q d) T (fun c => c = .inl a ∨ c = .inr b)
    let μ := rowRecordKernel R q edge T z
    (∫⁻ y, F (keep y) * φ (spinAt a y.1,spinAt b y.2) ∂μ) =
      ∫⁻ y, F (keep y) * (∫⁻ s, φ s ∂thermalPairFromV3 R (q d) z) ∂μ := by
  dsimp only
  have hSingle : IsMarkovKernel (rowTerminalFromV3 R (q d)) := by
    rw [← rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha U a]
    let := rowRecordKernel_markov R q edge he U
    exact Kernel.IsMarkovKernel.map _ (measurable_observationLeafSpin U a)
  let := hSingle
  rw [thermalPairFromV3, Kernel.prod_apply]
  have hProd := rowRecordKernel_map_retainedOppositeSpinsAtCutV3 R hR q h0 hq edge he ha U V a b z
  have hkeep := measurable_retainedThermalRecordV3 (m := m) q (q d) (.fork U V) (fun c => c = .inl a ∨ c = .inr b)
  have hdraw : Measurable (fun y : RowRecords m (.fork U V) => (spinAt a y.1,spinAt b y.2)) :=
    ((measurable_observationLeafSpin U a).comp measurable_fst).prodMk
      ((measurable_observationLeafSpin V b).comp measurable_snd)
  exact lintegral_of_retained_product _ _ _ _ hkeep hdraw hProd F φ hF hφ

theorem rowThermalProductIntegralsV3 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i))
    (ha : ∀ i s, edge i s = freshEdge R s.1 (q (i+1)) (q i) s.2)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (hab : a ≠ b) (z : RowEntrance m)
    (φ : Configuration m × Configuration m → ENNReal) (hφ : Measurable φ)
    (F : RowRecords m T → ENNReal) (hF : Measurable F) :
    let c := meetLevel q a b
    let keep := retainedThermalRecordV3 (m := m) q c T (fun s => s = a ∨ s = b)
    let μ := rowRecordKernel R q edge T z
    (∫⁻ y, F (keep y) * φ (spinAt a y,spinAt b y) ∂μ) =
      ∫⁻ y, F (keep y) * (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q T a b z y)) ∂μ := by
  dsimp only
  induction T generalizing z with
  | leaf => exact (hab (Subsingleton.elim a b)).elim
  | @advance d U ih =>
    let c := meetLevel q (T := U) a b
    have hc : q d ≤ c := hq (observationCommonLevel_le_index U a b)
    let keep := retainedThermalRecordV3 (m := m) q c U (fun s => s = a ∨ s = b)
    have hKeep : retainedThermalRecordV3 (m := m) q c (.advance U) (fun s => s = a ∨ s = b) = Prod.map id keep := by
      funext y
      simp [retainedThermalRecordV3, keep, hc.not_gt, Prod.map]
    have hent (w : VectorBrownianSample m) (y : RowRecords m U) :
        thermalForkEntryV3 R q (.advance U) a b z (w,y) =
          thermalForkEntryV3 R q U a b (advanceRowEntrance R (q (d+1)) (q d) (z,w)) y := by
      change (z.1,fieldAlong R q (.advance U) a z.2 (w,y) c) =
        (z.1,fieldAlong R q U a (edgeField R (q (d+1)) z.2 w (q d)) y c)
      obtain h | h := hc.lt_or_eq
      · simp only [fieldAlong, h.not_ge, ite_false]
      · simp only [fieldAlong, h.ge, ite_true, fieldAlong_before_entry R q hq U a _ y c h.ge]
        unfold observedSegment
        rw [min_eq_left h.le, max_eq_right (hq (Nat.le_succ d))]
    have hLeft : Measurable (fun y : RowRecords m (.advance U) =>
        F (retainedThermalRecordV3 q c (.advance U) (fun s => s = a ∨ s = b) y) * φ (spinAt a y,spinAt b y)) :=
      (hF.comp (measurable_retainedThermalRecordV3 _ _ _ _)).mul (hφ.comp
        ((measurable_observationLeafSpin (.advance U) a).prodMk (measurable_observationLeafSpin (.advance U) b)))
    have hRight : Measurable (fun y : RowRecords m (.advance U) =>
        F (retainedThermalRecordV3 q c (.advance U) (fun s => s = a ∨ s = b) y) *
          (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q (.advance U) a b z y))) :=
      (hF.comp (measurable_retainedThermalRecordV3 _ _ _ _)).mul
        (hφ.lintegral_kernel.comp (measurable_thermalForkEntryV3 _ _ _ _ _ _))
    change (∫⁻ y, F (retainedThermalRecordV3 q c (.advance U) (fun s => s = a ∨ s = b) y) *
      φ (spinAt a y,spinAt b y) ∂rowRecordKernel R q edge (.advance U) z) =
      ∫⁻ y, F (retainedThermalRecordV3 q c (.advance U) (fun s => s = a ∨ s = b) y) *
        (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q (.advance U) a b z y)) ∂
        rowRecordKernel R q edge (.advance U) z
    rw [lintegral_rowRecordKernel_advance R q edge he U z _ hLeft,
      lintegral_rowRecordKernel_advance R q edge he U z _ hRight]
    apply lintegral_congr
    intro w
    simp only [hent, hKeep, Prod.map, id_eq]
    exact ih a b hab _ (fun y => F (w,y)) (hF.comp (measurable_const.prodMk measurable_id))
  | @fork d U V ihU ihV =>
    let := rowRecordKernel_markov R q edge he U
    let := rowRecordKernel_markov R q edge he V
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        let c := meetLevel q (T := U) a b
        let keep := retainedThermalRecordV3 (m := m) q c U (fun s => s = a ∨ s = b)
        have hKeep : retainedThermalRecordV3 (m := m) q c (.fork U V) (fun s => s = .inl a ∨ s = .inl b) = Prod.map keep id := by
          funext y
          simp [retainedThermalRecordV3, keep, Function.comp_def, retainedThermalRecordV3_eq_self, Prod.map]
        have measKeep := measurable_retainedThermalRecordV3 (m := m) q c U (fun s => s = a ∨ s = b)
        have hKeepF : Measurable (fun y : RowRecords m U × RowRecords m V => F (keep y.1,y.2)) :=
          hF.comp ((measKeep.comp measurable_fst).prodMk measurable_snd)
        have hTest : Measurable (fun y : RowRecords m U × RowRecords m V => φ (spinAt a y.1,spinAt b y.1)) :=
          (hφ.comp ((measurable_observationLeafSpin U a).prodMk (measurable_observationLeafSpin U b))).comp measurable_fst
        have hMean : Measurable (fun y : RowRecords m U × RowRecords m V =>
            ∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q U a b z y.1)) :=
          (hφ.lintegral_kernel.comp (measurable_thermalForkEntryV3 _ _ _ _ _ _)).comp measurable_fst
        have hab' : a ≠ b := fun eq => hab (congrArg Sum.inl eq)
        change (∫⁻ y, F (retainedThermalRecordV3 q c (.fork U V)
            (fun s => s = .inl a ∨ s = .inl b) y) * φ (spinAt a y.1,spinAt b y.1) ∂
            rowRecordKernel R q edge (.fork U V) z) =
          ∫⁻ y, F (retainedThermalRecordV3 q c (.fork U V) (fun s => s = .inl a ∨ s = .inl b) y) *
            (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q U a b z y.1)) ∂
            rowRecordKernel R q edge (.fork U V) z
        rw [rowRecordKernel, Kernel.prod_apply, hKeep]
        change (∫⁻ y, F (keep y.1,y.2) * φ (spinAt a y.1,spinAt b y.1) ∂
              (rowRecordKernel R q edge U z).prod (rowRecordKernel R q edge V z)) =
            ∫⁻ y, F (keep y.1,y.2) * (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q U a b z y.1)) ∂
              (rowRecordKernel R q edge U z).prod (rowRecordKernel R q edge V z)
        have hLeft : Measurable (fun y : RowRecords m U × RowRecords m V =>
            F (keep y.1,y.2) * φ (spinAt a y.1,spinAt b y.1)) := hKeepF.mul hTest
        have hRight : Measurable (fun y : RowRecords m U × RowRecords m V =>
            F (keep y.1,y.2) * (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q U a b z y.1))) :=
          hKeepF.mul hMean
        rw [lintegral_prod_symm _ hLeft.aemeasurable, lintegral_prod_symm _ hRight.aemeasurable]
        exact lintegral_congr fun v => ihU a b hab' z (fun u => F (u,v))
          (hF.comp (measurable_id.prodMk measurable_const))
      | inr b =>
        have hEntry (y : RowRecords m (.fork U V)) :
            thermalForkEntryV3 R q (.fork U V) (.inl a) (.inr b) z y = z := by
          change (z.1, fieldAlong R q U a z.2 y.1 (q d)) = z
          rw [fieldAlong_before_entry R q hq U a _ y.1 _ le_rfl]
        simpa only [hEntry, meetLevel, observationCommonLevel, spinAt, observationLeafSpin, Sum.elim_inl,
          Sum.elim_inr] using thermalPair_from_fork R hR q h0 hq edge he ha U V a b z φ hφ F hF
    | inr a =>
      cases b with
      | inl b =>
        have hEntry (y : RowRecords m (.fork U V)) :
            thermalForkEntryV3 R q (.fork U V) (.inr a) (.inl b) z y = z := by
          change (z.1, fieldAlong R q V a z.2 y.2 (q d)) = z
          rw [fieldAlong_before_entry R q hq V a _ y.2 _ le_rfl]
        have hSingle : IsMarkovKernel (rowTerminalFromV3 R (q d)) := by
          rw [← rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha U b]
          exact Kernel.IsMarkovKernel.map _ (measurable_observationLeafSpin U b)
        have hTest : φ ∘ Prod.swap = fun r => φ (r.2,r.1) := rfl
        have hMeasure : ((thermalPairFromV3 R (q d) z).map Prod.swap) = thermalPairFromV3 R (q d) z := by
          unfold thermalPairFromV3
          rw [← Kernel.map_apply _ measurable_swap, Kernel.map_prod_swap]
        have hInt : (∫⁻ s, φ (s.2,s.1) ∂thermalPairFromV3 R (q d) z) =
            ∫⁻ s, φ s ∂thermalPairFromV3 R (q d) z := by
          change (∫⁻ s, φ (Prod.swap s) ∂thermalPairFromV3 R (q d) z) = _
          rw [← lintegral_map hφ measurable_swap, hMeasure]
        have hk : (fun s : SpinAddress (.fork U V) => s = .inl b ∨ s = .inr a) =
            (fun s => s = .inr a ∨ s = .inl b) := by
          funext s
          exact propext or_comm
        simpa only [hEntry, meetLevel, observationCommonLevel, spinAt, observationLeafSpin, Sum.elim_inl,
          Sum.elim_inr, hk, hInt, hTest] using
          thermalPair_from_fork R hR q h0 hq edge he ha U V b a z (φ ∘ Prod.swap)
            (hφ.comp measurable_swap) F hF
      | inr b =>
        let c := meetLevel q (T := V) a b
        let keep := retainedThermalRecordV3 (m := m) q c V (fun s => s = a ∨ s = b)
        have hKeep : retainedThermalRecordV3 (m := m) q c (.fork U V) (fun s => s = .inr a ∨ s = .inr b) = Prod.map id keep := by
          funext y
          simp [retainedThermalRecordV3, keep, Function.comp_def, retainedThermalRecordV3_eq_self, Prod.map]
        have measKeep := measurable_retainedThermalRecordV3 (m := m) q c V (fun s => s = a ∨ s = b)
        have hKeepF : Measurable (fun y : RowRecords m U × RowRecords m V => F (y.1,keep y.2)) :=
          hF.comp (measurable_fst.prodMk (measKeep.comp measurable_snd))
        have hTest : Measurable (fun y : RowRecords m U × RowRecords m V => φ (spinAt a y.2,spinAt b y.2)) :=
          (hφ.comp ((measurable_observationLeafSpin V a).prodMk (measurable_observationLeafSpin V b))).comp measurable_snd
        have hMean : Measurable (fun y : RowRecords m U × RowRecords m V =>
            ∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q V a b z y.2)) :=
          (hφ.lintegral_kernel.comp (measurable_thermalForkEntryV3 _ _ _ _ _ _)).comp measurable_snd
        have hab' : a ≠ b := fun eq => hab (congrArg Sum.inr eq)
        change (∫⁻ y, F (retainedThermalRecordV3 q c (.fork U V)
            (fun s => s = .inr a ∨ s = .inr b) y) * φ (spinAt a y.2,spinAt b y.2) ∂
            rowRecordKernel R q edge (.fork U V) z) =
          ∫⁻ y, F (retainedThermalRecordV3 q c (.fork U V) (fun s => s = .inr a ∨ s = .inr b) y) *
            (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q V a b z y.2)) ∂
            rowRecordKernel R q edge (.fork U V) z
        rw [rowRecordKernel, Kernel.prod_apply, hKeep]
        change (∫⁻ y, F (y.1,keep y.2) * φ (spinAt a y.2,spinAt b y.2) ∂
              (rowRecordKernel R q edge U z).prod (rowRecordKernel R q edge V z)) =
            ∫⁻ y, F (y.1,keep y.2) * (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q V a b z y.2)) ∂
              (rowRecordKernel R q edge U z).prod (rowRecordKernel R q edge V z)
        have hLeft : Measurable (fun y : RowRecords m U × RowRecords m V =>
            F (y.1,keep y.2) * φ (spinAt a y.2,spinAt b y.2)) := hKeepF.mul hTest
        have hRight : Measurable (fun y : RowRecords m U × RowRecords m V =>
            F (y.1,keep y.2) * (∫⁻ s, φ s ∂thermalPairFromV3 R c (thermalForkEntryV3 R q V a b z y.2))) :=
          hKeepF.mul hMean
        rw [lintegral_prod _ hLeft.aemeasurable, lintegral_prod _ hRight.aemeasurable]
        exact lintegral_congr fun u => ihV a b hab' z (fun v => F (u,v))
          (hF.comp (measurable_const.prodMk measurable_id))

end SKUpper.Marked
