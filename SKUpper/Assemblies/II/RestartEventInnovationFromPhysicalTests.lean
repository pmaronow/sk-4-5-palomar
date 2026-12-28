module
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import QuantitativePaper.VectorTiltedBrownian
public import QuantitativePaper.VectorStochasticGrid
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology BigOperators

namespace SKUpper

section

variable {Y : Type} [mY : MeasurableSpace Y] {μ : Measure Y}
  {F : Filtration Level mY} {a : Level}

private theorem elapsed_preimage {a s t : Level} (has : a ≤ s) :
    projIcc 0 1 zero_le_one ⁻¹' Ioc s t ∩ Icc (a : ℝ) ((1 : Level) : ℝ) =
      Ioc (s : ℝ) (t : ℝ) := by
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hz.1, hz.2⟩
    change s < projIcc 0 1 zero_le_one x ∧ projIcc 0 1 zero_le_one x ≤ t at hx
    rw [projIcc_of_mem zero_le_one hx01] at hx
    exact hx
  · intro hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hx.1.le, hx.2.trans t.property.2⟩
    refine ⟨?_, (show (a : ℝ) ≤ s from has).trans hx.1.le, hx01.2⟩
    change s < projIcc 0 1 zero_le_one x ∧ projIcc 0 1 zero_le_one x ≤ t
    rw [projIcc_of_mem zero_le_one hx01]
    exact hx

private instance elapsedMeasure_finite (a : Level) : IsFiniteMeasure (elapsedMeasure a 1) := by
  have : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) ((1 : Level) : ℝ))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  unfold elapsedMeasure
  infer_instance

private theorem predictable_le_product (F : Filtration Level mY) :
    F.predictable ≤ (inferInstance : MeasurableSpace (Level × Y)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
  · exact (measurableSet_singleton _).prod (F.le _ _ hA)
  · exact measurableSet_Ioi.prod (F.le _ _ hA)

private def elapsedIntegral (a s t : Level) (g : Level → Y → ℝ) (ω : Y) : ℝ :=
  ∫ r in Ioc s t, g r ω ∂elapsedMeasure a 1

private theorem elapsedIntegral_eq_interval {s t : Level} (has : a ≤ s) (hst : s ≤ t)
    {g : Level → Y → ℝ} (hg : IsStronglyPredictable F g) (ω : Y) :
    elapsedIntegral a s t g ω = ∫ r in (s : ℝ)..(t : ℝ), g (projIcc 0 1 zero_le_one r) ω := by
  have hm : StronglyMeasurable (Function.uncurry g) := hg.mono (predictable_le_product F)
  have hs : StronglyMeasurable (fun r => g r ω) :=
    hm.comp_measurable (measurable_id.prodMk measurable_const)
  unfold elapsedIntegral elapsedMeasure
  rw [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst),
    setIntegral_map measurableSet_Ioc hs.aestronglyMeasurable continuous_projIcc.measurable.aemeasurable,
    Measure.restrict_restrict (continuous_projIcc.measurable measurableSet_Ioc), elapsed_preimage has]

private theorem elapsedIntegral_known {g : Level → Y → ℝ} (hg : IsStronglyPredictable F g)
    (s t : Level) : StronglyMeasurable[F t] (elapsedIntegral a s t g) := by
  let c (u : Level) : Iic t := ⟨min u t, min_le_right _ _⟩
  have hc : Measurable c := (measurable_id.min measurable_const).subtype_mk
  let clip (x : Level × Y) : Iic t × Y := (c x.1, x.2)
  have hm : @Measurable _ _ ((inferInstance : MeasurableSpace Level).prod (F t))
      (Subtype.instMeasurableSpace.prod (F t)) clip :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have known : StronglyMeasurable[F t] (fun ω : Y =>
      ∫ r in Ioc s t, g (min r t) ω ∂elapsedMeasure a 1) := by
    let : MeasurableSpace Y := F t
    exact ((hg.isStronglyProgressive t).comp_measurable hm).integral_prod_left'
  convert known using 1
  funext ω
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [min_eq_left hr.2]

private theorem elapsedIntegral_integrable [IsFiniteMeasure μ] {g : Level → Y → ℝ}
    (hint : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ)) (s t : Level) :
    Integrable (elapsedIntegral a s t g) μ := by
  have hi : Integrable (Function.uncurry g) (((elapsedMeasure a 1).restrict (Ioc s t)).prod μ) :=
    hint.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  exact hi.integral_prod_right

private theorem elapsedIntegral_rectangle [IsFiniteMeasure μ] {g : Level → Y → ℝ}
    (hint : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ)) (s t : Level) (A : Set Y) :
    (∫ ω in A, elapsedIntegral a s t g ω ∂μ) =
      ∫ x in Ioc s t ×ˢ A, g x.1 x.2 ∂(elapsedMeasure a 1).prod μ := by
  have h := hint.swap.integrableOn (s := A ×ˢ Ioc s t)
  rw [← setIntegral_prod_swap]
  exact (setIntegral_prod _ h).symm

private theorem elapsedIntegral_add [IsFiniteMeasure μ] {g : Level → Y → ℝ}
    (hint : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ))
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) :
    elapsedIntegral a a t g =ᵐ[μ] elapsedIntegral a a s g + elapsedIntegral a s t g := by
  filter_upwards [hint.prod_left_ae] with ω hω
  change Integrable (fun r => g r ω) (elapsedMeasure a 1) at hω
  change (∫ r in Ioc a t, g r ω ∂_) = _ + _
  rw [← Ioc_union_Ioc_eq_Ioc has hst,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hω.integrableOn hω.integrableOn]
  rfl

private theorem martingale_of_integral_tests [IsFiniteMeasure μ] {p : Level → Y → ℝ}
    (ha : StronglyAdapted F p) (hi : ∀ q, Integrable (p q) μ)
    (ht : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A →
      (∫ ω in A, p s ω ∂μ) = ∫ ω in A, p t ω ∂μ) : Martingale p F μ := by
  refine ⟨ha, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ht s t hst A hA)
    (ha s).aestronglyMeasurable).symm

private theorem martingale_of_elapsed_rectangle_tests [IsFiniteMeasure μ]
    (hF : ∀ q, F (max a q) = F q) {L g : Level → Y → ℝ}
    (hL : StronglyAdapted F L) (hLI : ∀ q, Integrable (L q) μ)
    (hLmax : ∀ q, L q =ᵐ[μ] L (max a q))
    (hg : IsStronglyPredictable F g)
    (hgi : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ))
    (htest : ∀ s t : Level, a ≤ s → s ≤ t → ∀ A : Set Y, MeasurableSet[F s] A →
      (∫ ω in A, L t ω-L s ω ∂μ) =
        ∫ z in Ioc s t ×ˢ A, g z.1 z.2 ∂(elapsedMeasure a 1).prod μ) :
    Martingale (fun q ω => L q ω -
      ∫ r in (a:ℝ)..(max a q : Level), g (projIcc 0 1 zero_le_one r) ω) F μ := by
  let C (t : Level) := elapsedIntegral a a t g
  let Z (t : Level) (ω : Y) := L t ω-C t ω
  have hC (t : Level) : Integrable (C t) μ := elapsedIntegral_integrable hgi a t
  have hCdiff {s t : Level} (has : a ≤ s) (hst : s ≤ t) (A : Set Y) :
      (∫ ω in A, C t ω ∂μ) - (∫ ω in A, C s ω ∂μ) =
        ∫ z in Ioc s t ×ˢ A, g z.1 z.2 ∂(elapsedMeasure a 1).prod μ := by
    have he := (integral_congr_ae (ae_restrict_of_ae (s := A) (elapsedIntegral_add hgi has hst))).trans
      (integral_add (hC s).integrableOn (elapsedIntegral_integrable hgi s t).integrableOn)
    rw [← elapsedIntegral_rectangle hgi s t A]
    change (∫ ω in A, C t ω ∂μ) = (∫ ω in A, C s ω ∂μ) + _ at he
    linarith only [he]
  have hZtest {s t : Level} (has : a ≤ s) (hst : s ≤ t) {A : Set Y}
      (hA : MeasurableSet[F s] A) : (∫ ω in A, Z s ω ∂μ) = ∫ ω in A, Z t ω ∂μ := by
    have he := htest s t has hst A hA
    rw [integral_sub (hLI t).integrableOn (hLI s).integrableOn, ← hCdiff has hst A] at he
    unfold Z
    rw [integral_sub (hLI s).integrableOn (hC s).integrableOn,
      integral_sub (hLI t).integrableOn (hC t).integrableOn]
    linarith only [he]
  have hM : Martingale (fun q => Z (max a q)) F μ := by
    apply martingale_of_integral_tests
    · intro q
      rw [← hF q]
      exact (hL _).sub (elapsedIntegral_known hg a _)
    · intro q
      exact (hLI _).sub (hC _)
    · intro s t hst A hA
      exact hZtest (le_max_left _ _) (max_le_max_left _ hst) (hF s ▸ hA)
  refine hM.congr ?_ ?_
  · intro q
    have hCa : StronglyMeasurable[F q] (C (max a q)) := by
      rw [← hF q]
      exact elapsedIntegral_known hg a _
    convert (hL q).sub hCa using 1
    funext ω
    exact congrArg (fun I => L q ω-I)
      (elapsedIntegral_eq_interval (le_refl a) (le_max_left a q) hg ω).symm
  · intro q
    filter_upwards [hLmax q] with ω hω
    change L (max a q) ω - C (max a q) ω = _
    rw [← hω, show C (max a q) ω = _ from
      elapsedIntegral_eq_interval (le_refl a) (le_max_left a q) hg ω]

end

theorem eventInnovation_of_physical_bracket_tests {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (E : Ω → Configuration D.N → Bool)
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q))
    (hP : ∀ q, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator E))
    (hCont : ∀ᵐ ω ∂(X.law : Measure Ω), Continuous (fun q => p q ω))
    (hY2 : MemLp (X.eventIndicator E) 2 (X.law : Measure Ω).completion)
    (hPM : Martingale p F (X.law : Measure Ω).completion)
    (hW : StronglyAdapted F (X.innovation a))
    (hInc : ∀ s t : Level, a ≤ s → s ≤ t →
      HasLaw (fun ω => X.innovation a t ω - X.innovation a s ω)
        (fieldIncrementLaw D.N ((t:ℝ).toNNReal-(s:ℝ).toNNReal)) (X.law : Measure Ω).completion ∧
      Indep (MeasurableSpace.comap (fun ω => X.innovation a t ω-X.innovation a s ω) inferInstance)
        (F s) (X.law : Measure Ω).completion)
    (hζP : IsStronglyPredictable F ζ)
    (hζ2 : MemLp (α := Level × NullMeasurableSpace Ω (X.law : Measure Ω))
      (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod (X.law : Measure Ω).completion))
    (hSq : ∀ s t : Level, a ≤ s → s ≤ t →
      ∀ A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)), MeasurableSet[F s] A →
      (∫ ω in A, (p t ω)^2-(p s ω)^2 ∂(X.law : Measure Ω).completion) =
        ∫ z in Ioc s t ×ˢ A, ‖ζ z.1 z.2‖^2 ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion)
    (hCr : ∀ s t : Level, a ≤ s → s ≤ t →
      ∀ A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)), MeasurableSet[F s] A → ∀ i : Fin D.N,
      (∫ ω in A, (X.innovation a t ω i-X.innovation a s ω i)*X.eventIndicator E ω
        ∂(X.law : Measure Ω).completion) =
        ∫ z in Ioc s t ×ˢ A, ζ z.1 z.2 i ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion) :
    X.HasEventInnovation a E p ζ := by
  let P := (X.law : Measure Ω)
  let Y := NullMeasurableSpace Ω P
  let μ : Measure Y := P.completion
  let W : Level → Y → Field D.N := X.innovation a
  let p' : Level → Y → ℝ := p
  let ζ' : Level → Y → Field D.N := ζ
  let event : Y → ℝ := X.eventIndicator E
  have hPM' : Martingale p' F μ := hPM
  have hW' : StronglyAdapted F W := hW
  have hY2' : MemLp event 2 μ := hY2
  have hζP' : IsStronglyPredictable F ζ' := hζP
  have hζ2' : MemLp (Function.uncurry ζ') 2 ((elapsedMeasure a 1).prod μ) := hζ2
  let : IsProbabilityMeasure μ := ⟨X.law.prop.measure_univ⟩
  have hFmax (q : Level) : F (max a q) = F q := by
    rw [hF (max a q), hF q, max_eq_right (le_max_left _ _)]
  have hPmax (q : Level) : p' q =ᵐ[μ] p' (max a q) := by
    have hsm : StronglyMeasurable[F q] (p' (max a q)) := hFmax q ▸ hPM'.stronglyMeasurable (max a q)
    have hm := hPM'.condExp_ae_eq (le_max_right a q)
    rw [condExp_of_stronglyMeasurable (F.le q) hsm (hPM'.integrable _)] at hm
    exact hm.symm
  have hWmax (q : Level) : W (max a q) = W q := by
    funext ω
    simp only [W,ElapsedExperiment.innovation,max_eq_right (le_max_left a q)]
  have hProj (q : Level) (hq : a ≤ q) : p' q =ᵐ[μ] μ[event | F q] := by
    rw [hF, max_eq_right hq]
    exact hP q hq
  have hP2 (q : Level) : MemLp (p' q) 2 μ := by
    have h := (hY2'.condExp (m := F (max a q)) (by norm_num)).ae_eq (hProj _ (le_max_left a q)).symm
    exact h.ae_eq (hPmax q).symm
  have hW2 (q : Level) (i : Fin D.N) : MemLp (fun ω => W q ω i) 2 μ := by
    let u := (a:ℝ).toNNReal
    let v := ((max a q : Level):ℝ).toNNReal
    have huv : u ≤ v := Real.toNNReal_mono (le_max_left a q)
    let pr : Field D.N →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := HasLaw.comp_of_hasLaw_comp pr.measurable.aemeasurable
      (hasLaw_disorderVectorBrownianIncrement (n := D.N) u v huv)
      (hInc a (max a q) le_rfl (le_max_left a q)).1
      (hasLaw_disorderVectorBrownianIncrement_coordinate u v huv i)
    have h2 := h.memLp (memLp_id_gaussianReal' 2 (by norm_num))
    refine h2.ae_eq (.of_forall fun ω => ?_)
    change W (max a q) ω i - W a ω i = W q ω i
    rw [hWmax q]
    simp [W,ElapsedExperiment.innovation]
  refine ⟨hP,hCont,F,hF,hW',hInc,hζP',hζ2',hPM',?_,?_⟩
  · exact martingale_of_elapsed_rectangle_tests (a := a) (L := fun q ω => (p' q ω)^2)
      (g := fun q ω => ‖ζ' q ω‖^2) hFmax
      (fun q => (hPM'.stronglyMeasurable q).pow 2) (fun q => (hP2 q).integrable_sq)
      (fun q => (hPmax q).mono fun _ he => congrArg (fun z : ℝ => z^2) he)
      (hζP'.norm.pow 2) hζ2'.norm.integrable_sq hSq
  · intro i
    let pr : Field D.N →L[ℝ] ℝ := EuclideanSpace.proj i
    let G (q : Level) (ω : Y) := pr (ζ' q ω)
    let B (q : Level) (ω : Y) : ℝ := W q ω i
    have hBP (q : Level) : StronglyMeasurable[F q] (B q) := pr.continuous.comp_stronglyMeasurable (hW' q)
    have hBmax (q : Level) : B q = B (max a q) := by
      funext ω
      exact congrArg (fun z : Field D.N => z i) (congrFun (hWmax q).symm ω)
    have hProdI (q : Level) : Integrable (p' q * B q) μ := (hP2 q).integrable_mul (hW2 q i)
    have hG : IsStronglyPredictable F G := pr.continuous.comp_stronglyMeasurable hζP'
    have hGi : Integrable (Function.uncurry G) ((elapsedMeasure a 1).prod μ) :=
      (pr.comp_memLp' hζ2').integrable (by norm_num)
    apply martingale_of_elapsed_rectangle_tests (a := a) hFmax
      (fun q => (hPM'.stronglyMeasurable q).mul (hBP q)) hProdI
      (fun q => (hPmax q).mul (.of_eq (hBmax q))) hG hGi
    intro s t has hst A hA
    have hTY (q : Level) : Integrable (B q * event) μ :=
      (hW2 q i).integrable_mul hY2'
    have hInt (q : Level) (hsq : s ≤ q) :
        (∫ ω in A, p' q ω * B q ω ∂μ) = ∫ ω in A, B q ω * event ω ∂μ := by
      have he : μ[B q * event | F q] =ᵐ[μ] p' q * B q := by
        refine (condExp_mul_of_stronglyMeasurable_left (hBP q) (hTY q)
          (hY2'.integrable (by norm_num))).trans ?_
        filter_upwards [hProj q (has.trans hsq)] with ω hω
        rw [Pi.mul_apply, Pi.mul_apply, ← hω, mul_comm]
      exact (integral_congr_ae (ae_restrict_of_ae (s := A) he.symm)).trans
        (setIntegral_condExp (F.le q) (hTY q) (F.mono hsq _ hA))
    change (∫ ω in A, p' t ω*B t ω-p' s ω*B s ω ∂μ) = _
    rw [integral_sub (f := fun ω => p' t ω*B t ω) (g := fun ω => p' s ω*B s ω)
      (hProdI t).integrableOn (hProdI s).integrableOn, hInt t hst, hInt s le_rfl,
      ← integral_sub (f := fun ω => B t ω*event ω) (g := fun ω => B s ω*event ω)
        (hTY t).integrableOn (hTY s).integrableOn]
    simp_rw [← sub_mul]
    exact hCr s t has hst A hA i

end SKUpper
