module
public import SKUpper.Assemblies.II.RestartTerminalPairingConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

private theorem memLp_endpointFree_fieldIncrement_coordinate (n : ℕ) (v : ℝ≥0) (i : Fin n) :
    MemLp (fun z : Field n => z i) 2 (fieldIncrementLaw n v) := by
  let L : Field n →L[ℝ] ℝ := PiLp.proj _ _ i
  have h : MemLp (id : Field n → Field n) 2 (fieldGaussian n) :=
    IsGaussian.memLp_id _ _ (by norm_num)
  have hL := L.comp_memLp' h
  unfold fieldIncrementLaw
  have hm : Measurable (fun z : Field n => Real.sqrt (v : ℝ) • z) := by fun_prop
  apply (memLp_map_measure_iff L.continuous.aestronglyMeasurable hm.aemeasurable).2
  have hEq : (fun z : Field n => L (Real.sqrt (v : ℝ) • z)) =
      fun z => Real.sqrt (v : ℝ) • L z := by
    funext z
    rw [map_smul]
  change MemLp (fun z : Field n => L (Real.sqrt (v : ℝ) • z)) 2 _
  rw [hEq]
  exact hL.const_smul (Real.sqrt (v : ℝ))

theorem restartedEventProbability_tendsto_terminal_pairing_of_sq_limit
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    {a b s : Level}
    (has : a ≤ s) (hsb : s ≤ b) (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    {p : Level → Ω → ℝ} {ζ : Level → Ω → Field D.N} (hζ : X.HasEventInnovation a E p ζ)
    {fixed : Set Level} (M : RetainedMesh fixed)
    (hLim : Tendsto (fun n => ∫ x,
      (X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E x -
        X.project a b (X.eventIndicator E) x)^2 ∂(X.law : Measure Ω)) atTop (𝓝 0))
    (hPn : ∀ n, MemLp (X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E)
      2 (X.law : Measure Ω))
    (i : Fin D.N) (A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)))
    (hA : MeasurableSet[X.past a s] A) :
    Tendsto (fun n => ∫ x in A, (X.innovation a b x i - X.innovation a s x i) *
      X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E x ∂(X.law : Measure Ω).completion)
      atTop (𝓝 (∫ x in A, (X.innovation a b x i - X.innovation a s x i) *
        X.eventIndicator E x ∂(X.law : Measure Ω).completion)) := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let : IsFiniteMeasure Q := ⟨show P univ < ⊤ from measure_lt_top P _⟩
  let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
  let W (x : Ωc) := X.innovation a b x i - X.innovation a s x i
  let Y : Ωc → ℝ := X.eventIndicator E
  let c : Ω → ℝ := X.project a b (X.eventIndicator E)
  let cn (n : ℕ) := X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E
  obtain ⟨_, _, F, hF, hFW, hLaw, _, _, _, _, _⟩ := hζ
  have hab' : a ≤ b := has.trans hsb
  have hAb : MeasurableSet[F b] A := by
    apply F.mono hsb A
    exact (congrArg (fun G : MeasurableSpace Ω => MeasurableSet[G] A)
      ((hF s).trans (congrArg (X.past a) (max_eq_right has)))).mpr hA
  have hBm : MeasurableSet A := F.le b A hAb
  have hwA : StronglyMeasurable[F b] W := by
    have hl := (hFW b).sub ((hFW s).mono (F.mono hsb))
    exact L.continuous.comp_stronglyMeasurable hl
  let v := (b : ℝ).toNNReal - (s : ℝ).toNNReal
  have hw2 : MemLp W 2 Q := (hLaw s b has hsb).1.memLp_comp
    (memLp_endpointFree_fieldIncrement_coordinate D.N v i)
  have hYm : Measurable Y := by
    have hE' : Measurable (fun ω σ => E ω σ) :=
      Measurable.of_eval fun σ => (hE σ).mono hX.2.2.2.1 le_rfl
    let f (u : (Configuration D.N → Bool) × Configuration D.N) : ℝ :=
      if u.1 u.2 then 1 else 0
    have hf : Measurable f := measurable_of_finite f
    exact (hf.comp (hE'.prodMk (measurable_snd.comp hX.1))).nullMeasurable.measurable'
  have hYbd : ∀ᵐ x ∂Q, ‖Y x‖ ≤ 1 := .of_forall fun x => by
    dsimp only [Y, ElapsedExperiment.eventIndicator]
    split <;> norm_num
  have hYi : MemLp Y 2 Q := .of_bound hYm.aestronglyMeasurable 1 hYbd
  have hc : (c : Ωc → ℝ) = Q[Y | F b] := by
    rw [hF b, max_eq_right hab']
    rfl
  have hcm : AEMeasurable c P := by
    have hf := ((stronglyMeasurable_condExp (μ := Q) (m := F b) (f := Y)).mono (F.le b)).measurable
    rw [← hc] at hf
    exact (show NullMeasurable c P from hf).aemeasurable
  have hcb : ∀ᵐ x ∂P, ‖c x‖ ≤ 1 := by
    change ∀ᵐ x ∂Q, ‖c x‖ ≤ 1
    rw [hc]
    exact ae_bdd_norm_condExp_of_ae_bdd_norm hYbd
  have hc2 : MemLp c 2 P := .of_bound hcm.aestronglyMeasurable 1 hcb
  have hlim : Tendsto (fun n => ∫ x, (cn n x - c x)^2 ∂P) atTop (𝓝 0) :=
    hLim
  have htest : (∫ x in A, W x * c x ∂Q) = ∫ x in A, W x * Y x ∂Q := by
    let U := A.indicator W
    have hU : StronglyMeasurable[F b] U := hwA.indicator hAb
    have hU2 : MemLp U 2 Q := hw2.indicator hBm
    have hUY : Integrable (U * Y) Q := hU2.integrable_mul hYi
    have hPull := condExp_mul_of_stronglyMeasurable_left hU hUY (hYi.integrable (by norm_num))
    have hi (f : Ωc → ℝ) : (fun x => U x * f x) = A.indicator (fun x => W x * f x) := by
      funext x
      by_cases hx : x ∈ A <;> simp [U, hx]
    calc
      _ = MeasureTheory.integral Q (fun x => U x * c x) := by
        rw [hi (fun x => c x), integral_indicator hBm]
      _ = MeasureTheory.integral Q (fun x => U x * (Q[Y | F b]) x) :=
        integral_congr_ae (.of_forall fun x => congrArg (fun y => U x * y) (congrFun hc x))
      _ = ∫ x, Q[U * Y | F b] x ∂Q := integral_congr_ae hPull.symm
      _ = MeasureTheory.integral Q (fun x => U x * Y x) := integral_condExp (F.le b)
      _ = _ := by rw [hi Y, integral_indicator hBm]
  change Tendsto (fun n => ∫ x in A, W x * cn n x ∂Q) atTop (𝓝 (∫ x in A, W x * Y x ∂Q))
  rw [← htest]
  exact tendsto_completed_setIntegral_mul_of_integral_sq_sub_tendsto_zero P A W c cn hw2 hc2 hPn hlim

theorem completed_setIntegral_eq_of_raw {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ x in A, f x ∂P.completion) = ∫ x in A, f x ∂P := by
  let idc : NullMeasurableSpace Ω P → Ω := fun x => x
  have hid : Measurable idc := fun _ hs => hs.nullMeasurableSet
  have hp : P.completion.map idc = P := by
    apply Measure.ext
    intro B hB
    exact (Measure.map_apply hid hB).trans rfl
  have hf' : AEStronglyMeasurable f (P.completion.map idc) := hp.symm ▸ hf.aestronglyMeasurable
  calc
    _ = ∫ x in A, f x ∂P.completion.map idc := (setIntegral_map hA hf' hid.aemeasurable).symm
    _ = _ := by rw [hp]

theorem restartedEventProbability_tendsto_terminal_pairing_on_raw
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    {a b s : Level} (has : a ≤ s) (hsb : s ≤ b) (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    {p : Level → Ω → ℝ} {ζ : Level → Ω → Field D.N} (hζ : X.HasEventInnovation a E p ζ)
    {fixed : Set Level} (M : RetainedMesh fixed)
    (hLim : Tendsto (fun n => ∫ x,
      (X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E x -
        X.project a b (X.eventIndicator E) x)^2 ∂(X.law : Measure Ω)) atTop (𝓝 0))
    (hPn : ∀ n, MemLp (X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E)
      2 (X.law : Measure Ω))
    (hPnm : ∀ n, Measurable (X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E))
    (i : Fin D.N) (A : Set Ω) (hA₀ : MeasurableSet A) (hA : MeasurableSet[X.past a s] A) :
    Tendsto (fun n => ∫ x in A, (X.innovation a b x i - X.innovation a s x i) *
      X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E x ∂(X.law : Measure Ω))
      atTop (𝓝 (∫ x in A, (X.innovation a b x i - X.innovation a s x i) *
        X.eventIndicator E x ∂(X.law : Measure Ω))) := by
  let P := (X.law : Measure Ω)
  let W (x : Ω) := X.innovation a b x i - X.innovation a s x i
  let Y := X.eventIndicator E
  let f (n : ℕ) := X.restartedEventProbability (pinRoundedTrial D M n) rfl a b E
  have hWq (q : Level) : Measurable (X.innovation a q) :=
    ((measurable_disorderVectorBrownian (((max a q : Level) : ℝ).toNNReal)).sub
      (measurable_disorderVectorBrownian (a : ℝ).toNNReal)).comp hX.1.fst
  have hW : Measurable W := ((EuclideanSpace.proj i).continuous.measurable.comp (hWq b)).sub
    ((EuclideanSpace.proj i).continuous.measurable.comp (hWq s))
  have hYm : Measurable Y := by
    have hE' : Measurable (Function.uncurry E) :=
      measurable_from_prod_countable_left fun σ => (hE σ).mono hX.2.2.2.1 le_rfl
    exact (measurable_of_finite (fun u : Bool => if u then (1 : ℝ) else 0)).comp
      (hE'.comp (measurable_id.prodMk hX.1.snd))
  have h := restartedEventProbability_tendsto_terminal_pairing_of_sq_limit
    X has hsb hX hE hζ M hLim hPn i A hA
  have hEq (n : ℕ) : (∫ x in A, W x * f n x ∂P.completion) = ∫ x in A, W x * f n x ∂P :=
    completed_setIntegral_eq_of_raw P hA₀ (hW.mul (hPnm n))
  have hYeq : (∫ x in A, W x * Y x ∂P.completion) = ∫ x in A, W x * Y x ∂P :=
    completed_setIntegral_eq_of_raw P hA₀ (hW.mul hYm)
  change Tendsto (fun n => ∫ x in A, W x * f n x ∂P.completion) atTop
    (𝓝 (∫ x in A, W x * Y x ∂P.completion)) at h
  rw [hYeq] at h
  exact h.congr hEq

end SKUpper
