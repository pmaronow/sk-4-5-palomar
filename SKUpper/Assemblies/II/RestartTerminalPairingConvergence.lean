module
public import SKUpper.Assemblies.II.RestartFixedLawPairingLimits
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import QuantitativePaper.VectorBrownianMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

private theorem completion_identity_hasLaw {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) : HasLaw (fun x : NullMeasurableSpace Ω P => (x : Ω)) P P.completion := by
  have hi : @Measurable (NullMeasurableSpace Ω P) Ω
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) m (fun x => x) :=
    fun _ hs => hs.nullMeasurableSet
  refine ⟨hi.aemeasurable, @Measure.ext Ω m _ _ fun S hS => ?_⟩
  exact (@Measure.map_apply (NullMeasurableSpace Ω P) Ω
    (@NullMeasurableSpace.instMeasurableSpace Ω m P) m P.completion
    (fun x => x) hi S hS).trans rfl

theorem tendsto_completed_setIntegral_mul_of_integral_sq_sub_tendsto_zero
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (A : Set (NullMeasurableSpace Ω P))
    (w : NullMeasurableSpace Ω P → ℝ) (p : Ω → ℝ) (pn : ℕ → Ω → ℝ)
    (hw : MemLp w 2 P.completion) (hp : MemLp p 2 P) (hpn : ∀ n, MemLp (pn n) 2 P)
    (hlim : Tendsto (fun n => ∫ x, (pn n x - p x)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in A, w x * pn n x ∂P.completion) atTop
      (𝓝 (∫ x in A, w x * p x ∂P.completion)) := by
  let Q := P.completion
  let K : NullMeasurableSpace Ω P → Ω := fun x => x
  have hK : HasLaw K P Q := completion_identity_hasLaw P
  have hEq (n : ℕ) : (∫ x, (pn n x - p x)^2 ∂Q) = ∫ x, (pn n x - p x)^2 ∂P :=
    hK.integral_comp (((hpn n).sub hp).integrable_sq.aestronglyMeasurable)
  exact tendsto_setIntegral_mul_of_integral_sq_sub_tendsto_zero Q A w (p ∘ K)
    (fun n => pn n ∘ K) hw (hK.memLp_comp hp) (fun n => hK.memLp_comp (hpn n))
    (hlim.congr (fun n => (hEq n).symm))

private theorem memLp_fieldIncrement_coordinate (n : ℕ) (v : ℝ≥0) (i : Fin n) :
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

theorem restartedEventProbability_tendsto_terminal_pairing
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b s : Level} (hab : a < b)
    (has : a ≤ s) (hsb : s ≤ b) (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    {p : Level → Ω → ℝ} {ζ : Level → Ω → Field D.N} (hζ : X.HasEventInnovation a E p ζ)
    (hRestart : RestartInnovationRestartLimitStatement)
    {fixed : Set Level} (M : RetainedMesh fixed) (hM : NestedRightRounding M)
    (haf : a ∈ fixed) (hbf : b ∈ fixed)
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
    (memLp_fieldIncrement_coordinate D.N v i)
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
    (hRestart D hN hρ Ω X a b hab hX).2 fixed M hM haf hbf E hE b hab' false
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

end SKUpper
