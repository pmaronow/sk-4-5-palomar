module
public import SX.Short.Statements.Mixed
import ShortMixedAnchorPriceRead
import ShortMixedAnchorForkRead
import ShortMixedLaterAverage
import ShortMixedJointFork
import ShortMixedResidualPayoff
import EnergyDrawThermalLaw
import PlacementInnerSlots
import PlacementRoutePrune
import ShortMixedTrimAnchorPick

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites Heat.Placement
open FourPapersCommon Thermal Scalar
open scoped Classical Topology ENNReal

noncomputable section

section

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

private theorem integral_real_comp {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} {f : U → V} (hf : MeasurePreserving f P Q)
    {g : V → ℝ} (hg : Measurable g) :
    (∫ u, g (f u) ∂P) = ∫ v, g v ∂Q := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

private theorem signedProductBound {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} {f : U → V} (hf : MeasurePreserving f P Q)
    {g : V → ℝ} (hg : Measurable g) (hi : Integrable (fun v => (g v)^2) Q)
    {Z : U → ℝ} (hZ : MemLp Z 2 P) {L : ℝ} (hL : (∫ v, (g v)^2 ∂Q) ≤ L) :
    |∫ u, Z u * g (f u) ∂P| ≤ Real.sqrt (∫ u, (Z u)^2 ∂P) * Real.sqrt L := by
  have hF := ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hi).comp_measurePreserving hf
  calc
    _ ≤ Real.sqrt (∫ u, (Z u)^2 ∂P) * Real.sqrt (∫ u, (g (f u))^2 ∂P) :=
      Thermal.abs_product_integral hZ hF
    _ ≤ _ := by
      rw [integral_real_comp hf (hg.pow_const 2)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (Real.sqrt_nonneg _)

private theorem signedPathFubini {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {path : Ω → Sample D} (hp : Measurable path)
    {Z : Ω → ℝ} (hZ : Integrable Z P) {g : Level → ℝ} (hg : Measurable g) (hgb : ∀ q, |g q| ≤ 1) :
    (∫ q, g q * (∫ ω, Z ω * centeredSelf D q (path ω) ∂P) ∂ν) =
      ∫ ω, Z ω * Moving.signedConditionalOverlap D ν g (path ω) ∂P := by
  have hm : Measurable (fun z : Level × Ω => centeredSelf D z.1 (path z.2)) :=
    by
      have hLift : Measurable (fun z : Level × Ω => (z.1, path z.2)) :=
        measurable_fst.prodMk (hp.comp measurable_snd)
      have hField : Measurable (fun z : Level × Sample D => Moving.fluctuation D z.1 z.2) :=
        Moving.fluctuation_measurable_physical hN ht
      simpa only [Function.comp_def, Moving.fluctuation] using hField.comp hLift
  refine Heat.integral_weighted_pair_swap_bound g Z (fun q ω => centeredSelf D q (path ω)) hg hZ hm
    (B := 1) (C := 1) ?_ ?_
  · exact fun q => by simpa only [Real.norm_eq_abs] using hgb q
  · exact fun q ω => by
      simpa only [Real.norm_eq_abs, Moving.fluctuation] using Moving.fluctuation_bound D q (path ω)

private theorem signedPathBound {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p : Level} {L : ℝ} (hL : ShortLaterPath D p L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {path : Ω → Sample D} (hp : MeasurePreserving path P (physicalLaw D))
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {g : Level → ℝ}
    (hg : Measurable g) (hgb : ∀ q, |g q| ≤ 1) :
    |∫ q in Ioi p, g q * (∫ ω, Z ω * centeredSelf D q (path ω) ∂P) ∂freeMeasure D| ≤
      Real.sqrt (∫ ω, (Z ω)^2 ∂P) * Real.sqrt L := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  let ν := (freeMeasure D).restrict (Ioi p)
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (Ioi p)))
  let F := Moving.signedConditionalOverlap D ν g
  have hF : Measurable F := Moving.signedConditionalOverlap_measurable (ν := ν) hN ht hg
  obtain ⟨_, hi, hb⟩ := hL g hg hgb
  calc
    _ = |∫ ω, Z ω * F (path ω) ∂P| :=
      congrArg abs (signedPathFubini hN ht ν hp.measurable (hZ.integrable (by norm_num)) hg hgb)
    _ ≤ _ := signedProductBound hp hF hi hZ hb

private theorem thermalRootIntegrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) :
    IntegrableOn (fun q => Real.sqrt (physicalThermalSquare D q)) (Ioi p) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  apply Integrable.integrableOn
  refine Integrable.of_bound ((Energy.physicalThermalSquare_measurable D hN ht).sqrt).aestronglyMeasurable 2
    (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (Energy.physicalThermalSquare_mem D q).2).trans_eq (by norm_num)

private theorem thermalErrorBound {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {g e : Level → ℝ} (hg : ∀ q, |g q| ≤ 1) {A : ℝ}
    (hm : AEStronglyMeasurable (fun q => g q * e q) ((freeMeasure D).restrict (Ioi p)))
    (he : ∀ᵐ q ∂(freeMeasure D).restrict (Ioi p), |e q| ≤ A * Real.sqrt (physicalThermalSquare D q)) :
    IntegrableOn (fun q => g q * e q) (Ioi p) (freeMeasure D) ∧
      |∫ q in Ioi p, g q * e q ∂freeMeasure D| ≤
        A * (∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) := by
  have hb : ∀ᵐ q ∂(freeMeasure D).restrict (Ioi p),
      ‖g q * e q‖ ≤ A * Real.sqrt (physicalThermalSquare D q) := by
    filter_upwards [he] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hg q) (abs_nonneg _)).trans (by simpa only [one_mul] using hq)
  have hi := (thermalRootIntegrable D hN ht p).const_mul A
  refine ⟨hi.mono' hm hb, (norm_integral_le_of_norm_le hi hb).trans_eq ?_⟩
  rw [integral_const_mul]

private theorem laterSectionBound {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p : Level} {L : ℝ} (hL : ShortLaterPath D p L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {path : Ω → Sample D} (hp : MeasurePreserving path P (physicalLaw D))
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : MemLp Z 2 P)
    {E : ℝ} (hE : (∫ ω, (Z ω)^2 ∂P) ≤ E)
    {g : Level → ℝ} (hg : Measurable g) (hgb : ∀ q, |g q| ≤ 1)
    {F : Level → ℝ} (hF : Measurable F)
    (hErr : ∀ᵐ q ∂(freeMeasure D).restrict (Ioi p),
      |F q - g q * (∫ ω, Z ω * centeredSelf D q (path ω) ∂P)| ≤
        Real.sqrt E * Real.sqrt (physicalThermalSquare D q)) :
    |∫ q in Ioi p, F q ∂freeMeasure D| ≤ Real.sqrt E *
      (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  let ν := (freeMeasure D).restrict (Ioi p)
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (Ioi p)))
  let B (q : Level) := g q * ∫ ω, Z ω * centeredSelf D q (path ω) ∂P
  let e := F - B
  have hLift : Measurable (fun z : Level × Ω => (z.1, path z.2)) :=
    measurable_fst.prodMk (hp.measurable.comp measurable_snd)
  have hField : Measurable (fun z : Level × Ω => centeredSelf D z.1 (path z.2)) := by
    simpa only [Function.comp_def, Moving.fluctuation] using
      (Moving.fluctuation_measurable_physical (D := D) hN ht).comp hLift
  have hJ : Measurable (fun q => ∫ ω, Z ω * centeredSelf D q (path ω) ∂P) :=
    ((hZm.comp measurable_snd).mul hField).stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable B := hg.mul hJ
  have hi : Integrable B ν := by
    refine Integrable.of_bound hm.aestronglyMeasurable (∫ ω, ‖Z ω‖ ∂P) (.of_forall fun q => ?_)
    have h₀ (ω : Ω) : ‖Z ω * centeredSelf D q (path ω)‖ ≤ ‖Z ω‖ := by
      rw [norm_mul]
      have hb := Moving.fluctuation_bound D q (path ω)
      simp only [Moving.fluctuation, ← Real.norm_eq_abs] at hb
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_one _)
    have h₁ := norm_integral_le_of_norm_le (hZ.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).norm (.of_forall h₀)
    change ‖g q * (∫ ω, Z ω * centeredSelf D q (path ω) ∂P)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (g q)]
    exact ((mul_le_mul_of_nonneg_right (hgb q) (norm_nonneg _)).trans_eq (one_mul _)).trans h₁
  have hem : Measurable e := hF.sub hm
  obtain ⟨hie, hPay⟩ := thermalErrorBound hN ht p (e := e) (g := fun _ => 1) (A := Real.sqrt E)
    (by simp) (by simpa only [one_mul] using hem.aestronglyMeasurable) hErr
  change |∫ q, F q ∂ν| ≤ _
  have hSum : (fun q => F q) = fun q => B q + 1 * e q := by
    funext q
    simp only [e, Pi.sub_apply, one_mul]
    ring
  calc
    _ = |(∫ q, B q ∂ν) + (∫ q, 1 * e q ∂ν)| := by rw [hSum, integral_add hi hie]
    _ ≤ |∫ q, B q ∂ν| + |∫ q, 1 * e q ∂ν| := abs_add_le _ _
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add ?_ hPay
      exact (signedPathBound hN ht hL hp hZ hg hgb).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))

private theorem shortEnergy_eq_draw (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {h : ℕ} (t : JointTimes h) (G : JointTest h D.N) :
    shortEnergy D t G =
      ∫ ω, jointSideAverage D t (fun y => (G y)^2) ω * Energy.drawThermal D t.2 ω ∂Path.law D := by
  unfold shortEnergy
  refine integral_congr_ae ((Energy.drawThermal_eq D hN ht t.2).mono fun ω hω => ?_)
  exact congrArg (jointSideAverage D t (fun y => (G y)^2) ω * ·) hω.symm

private theorem passRightBound {s : ShortScope} {n h : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {t : JointTimes h} {G : JointTest h x.D.N} (hlim : ShortResidualLimit f t G)
    {i j : ℕ} (hi : i ∈ shortTiePool) (hj : j ∈ shortTiePool) (hij : i ≠ j)
    (htop : t.2 < 1) {B : ℝ}
    (h₀ : |shortReplacement f t G i j false .after t.2| ≤ B)
    (h₁ : ∀ᶠ r in 𝓝[>] t.2, |shortReplacement f t G i j true .after r| ≤ B) :
    ∀ aug, |shortResidual f t G i j aug .after| ≤ B := by
  intro aug
  cases aug
  · exact h₀
  · let _ : (𝓝[>] t.2).NeBot := nhdsWithin_Ioi_neBot' ⟨1, htop⟩ le_rfl
    exact le_of_tendsto ((hlim i hi j hj hij .after).abs) h₁

private theorem probabilityPairLaw_eq {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P Q : Measure (U × V)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (f : U → ℝ) (g : V → ℝ), Measurable f → Measurable g →
      (∀ u, ‖f u‖ ≤ 1) → (∀ v, ‖g v‖ ≤ 1) →
      (∫ x, f x.1 * g x.2 ∂P) = ∫ x, f x.1 * g x.2 ∂Q) :
    P = Q := by
  apply Measure.ext_prod
  intro s t hs ht
  let f := s.indicator (fun _ : U => (1 : ℝ))
  let g := t.indicator (fun _ : V => (1 : ℝ))
  have hf (u : U) : ‖f u‖ ≤ 1 := by
    by_cases hu : u ∈ s <;> simp [f, hu]
  have hg (v : V) : ‖g v‖ ≤ 1 := by
    by_cases hv : v ∈ t <;> simp [g, hv]
  have he := h f g (measurable_const.indicator hs) (measurable_const.indicator ht) hf hg
  have hr : (fun x : U × V => f x.1 * g x.2) =
      (s ×ˢ t).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hu : x.1 ∈ s <;> by_cases hv : x.2 ∈ t <;> simp [f, g, hu, hv]
  have he' : P.real (s ×ˢ t) = Q.real (s ×ˢ t) := by
    simpa only [hr, integral_indicator_const (1 : ℝ) (hs.prod ht), smul_eq_mul, mul_one] using he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _)).mp he'

private def anchorRead {O : Type} (D : Trial) (M : Finset (Name O)) (S : Spine (Name O))
    (A : Multiset (Name O)) (z : AnchoredOutcome D S) : Assignment (Configuration D.N) M :=
  readNames M (S.sideSpinShape A) (S.readSideSpin A z)

private theorem measurable_anchorRead {O : Type} (D : Trial) (M : Finset (Name O))
    (S : Spine (Name O)) (A : Multiset (Name O)) :
    Measurable (anchorRead D M S A) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  exact (measurable_of_finite (readNames (S := Configuration D.N) M (S.sideSpinShape A))).comp
    (S.readSideSpin_measurable A)

private def forkRead {O : Type} (D : Trial) (M : Finset (Name O)) (S : Spine (Name O))
    (p : Level) (P : CompactForest (Name O)) (z : Spine.ForkSample D.N S P) :
    Assignment (Configuration D.N) M :=
  readNames M (S.continuationShape (.fork p P)) (S.readFork p P z)

private theorem measurable_forkRead {O : Type} (D : Trial) (M : Finset (Name O))
    (S : Spine (Name O)) (p : Level) (P : CompactForest (Name O)) :
    Measurable (forkRead D M S p P) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p P))
  exact (measurable_of_finite (readNames (S := Configuration D.N) M (S.continuationShape (.fork p P)))).comp
    (S.readFork_measurable p P)

set_option maxHeartbeats 1000000 in
private theorem anchorForkLaw {O : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine (Name O))
    (p : Level) (P : CompactForest (Name O)) (T : CompactTree (Name O))
    (hT : T = S.plug (.fork p P)) (ho : T.forward 0) (hn : T.labels.Nodup)
    (a : Name O) (ha : a ∈ forestLabels P) (M : Finset (Name O))
    (hM : ∀ x ∈ M, T.labels.count x = 1) {S' : Spine (Name O)} {A : Multiset (Name O)}
    (hFocus : T.focus a = some ⟨S', A⟩) (hEq : T = S'.plug (.leaf A)) :
    let state := anisotropicNativeObservation (trialCompleted D ht) D.profile.val p
    (anchoredLaw D ht S').map (fun z => (state z.1.1, anchorRead D M S' A z)) =
      (S.forkLaw (trialCompleted D ht) D.profile.val D.s p P).map
        (fun z => (state z.1, forkRead D M S p P z)) := by
  intro state
  let Λ := anchoredLaw D ht S'
  let Ξ := S.forkLaw (trialCompleted D ht) D.profile.val D.s p P
  let _ : IsProbabilityMeasure Λ := anchoredLaw_probability D ht S'
  let _ : IsProbabilityMeasure Ξ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p P
  have hState : Measurable state := measurable_anisotropicNativeObservation _ _ _
  have hm₁ := (hState.comp (measurable_fst.fst : Measurable (fun z : AnchoredOutcome D S' => z.1.1))).prodMk
    (measurable_anchorRead D M S' A)
  have hm₂ := (hState.comp (measurable_fst : Measurable (fun z : Spine.ForkSample D.N S P => z.1))).prodMk
    (measurable_forkRead D M S p P)
  apply probabilityPairLaw_eq
  intro f g hf hg hb _
  have hw := hf.comp (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)
  have h₁ := S'.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M g
    (f ∘ state) (hf.comp hState) (fun z => hb (state z)) (fun x hx => hEq ▸ hM x hx)
  have h₂ := CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s S p P a ha
    (hT ▸ ho) (hT ▸ hn) M g (fun x hx => hT ▸ hM x hx) (f ∘ state) hw (fun z => hb (state z))
  rw [← hT, CompactTree.anchoredNamed, hFocus, Option.elim_some] at h₂
  let F (v : AnisotropicObservationState D.N × Assignment (Configuration D.N) M) := f v.1 * g v.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫ z, f (state z.1.1) * g (anchorRead D M S' A z) ∂Λ :=
      (integral_map hm₁.aemeasurable hF.aestronglyMeasurable).trans (by rfl)
    _ = ∫ z, f (state z.1) * g (forkRead D M S p P z) ∂Ξ := h₁.symm.trans h₂
    _ = _ := (integral_map hm₂.aemeasurable hF.aestronglyMeasurable).symm

private theorem anchorForkIntegral {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (p : Level) (P : CompactForest (Name O)) (T : CompactTree (Name O))
    (hT : T = S.plug (.fork p P)) (ho : T.forward 0) (hn : T.labels.Nodup)
    (a : Name O) (ha : a ∈ forestLabels P) (M : Finset (Name O))
    (hM : ∀ x ∈ M, T.labels.count x = 1) {S' : Spine (Name O)} {A : Multiset (Name O)}
    (hFocus : T.focus a = some ⟨S', A⟩) (hEq : T = S'.plug (.leaf A))
    {F : AnisotropicObservationState D.N × Assignment (Configuration D.N) M → ℝ} (hF : Measurable F) :
    let state := anisotropicNativeObservation (trialCompleted D ht) D.profile.val p
    (∫ z, F (state z.1.1, anchorRead D M S' A z) ∂anchoredLaw D ht S') =
      ∫ z, F (state z.1, forkRead D M S p P z) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  intro state
  have hm : Measurable state := measurable_anisotropicNativeObservation _ _ _
  have h₁ : Measurable (fun z : AnchoredOutcome D S' => (state z.1.1, anchorRead D M S' A z)) :=
    (hm.comp measurable_fst.fst).prodMk (measurable_anchorRead D M S' A)
  have h₂ : Measurable (fun z : Spine.ForkSample D.N S P => (state z.1, forkRead D M S p P z)) :=
    (hm.comp measurable_fst).prodMk (measurable_forkRead D M S p P)
  have hLaw := anchorForkLaw D ht S p P T hT ho hn a ha M hM hFocus hEq
  exact (integral_real_comp ⟨h₁, hLaw⟩ hF).trans (integral_real_comp ⟨h₂, rfl⟩ hF).symm

private theorem anchorTrimLaw {O : Type} (D : Trial) (ht : 0 < D.ρ)
    {S U : Spine (Name O)} {A B : Multiset (Name O)} {T V : CompactTree (Name O)}
    {a : Name O} (hS : T.focus a = some ⟨S,A⟩) (hU : V.focus a = some ⟨U,B⟩)
    (hTA : T = S.plug (.leaf A)) (hVB : V = U.plug (.leaf B)) (ho : T.forward 0)
    (hn : T.labels.Nodup) (ha : a ∈ T.labels) (M : Finset (Name O))
    (hM : ∀ x ∈ M, x ∈ T.labels) (keep : Name O → Prop) (hk : keep a)
    (hKM : ∀ x ∈ M, keep x) (hTrim : T.trimKeep keep = some V) :
    (anchoredLaw D ht S).map (fun z => (z.1.1, anchorRead D M S A z)) =
      (anchoredLaw D ht U).map (fun z => (z.1.1, anchorRead D M U B z)) := by
  let _ := anchoredLaw_probability D ht S
  let _ := anchoredLaw_probability D ht U
  have hms : ∀ x ∈ M, (S.plug (.leaf A)).labels.count x = 1 :=
    fun x hx => hTA ▸ Multiset.count_eq_one_of_mem hn (hM x hx)
  have hmv : V.labels = T.labels.filter keep := by
    simpa only [hTrim, Option.elim_some] using T.trimKeep_labels keep
  have hmu : ∀ x ∈ M, (U.plug (.leaf B)).labels.count x = 1 := by
    intro x hx
    rw [← hVB, hmv]
    apply Multiset.count_eq_one_of_mem (hn.filter keep)
    exact Multiset.mem_filter.mpr ⟨hM x hx, hKM x hx⟩
  have hMapS : Measurable (fun z : AnchoredOutcome D S => (z.1.1, anchorRead D M S A z)) :=
    measurable_fst.fst.prodMk (measurable_anchorRead D M S A)
  have hMapU : Measurable (fun z : AnchoredOutcome D U => (z.1.1, anchorRead D M U B z)) :=
    measurable_fst.fst.prodMk (measurable_anchorRead D M U B)
  apply probabilityPairLaw_eq
  intro f g hf hg hb _
  let F (v : AnisotropicDisorderBrownianSample D.N × Assignment (Configuration D.N) M) := f v.1 * g v.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have he := CompactTree.anchoredNamed_onTrim (trialCompleted D ht) D.profile.val D.s a
    T V ho hn ha M g f keep hk hKM hTrim
  rw [CompactTree.anchoredNamed, hS, CompactTree.anchoredNamed, hU, Option.elim_some, Option.elim_some] at he
  calc
    _ = ∫ z, f z.1.1 * g (anchorRead D M S A z) ∂anchoredLaw D ht S :=
      integral_map hMapS.aemeasurable hF.aestronglyMeasurable
    _ = ∫ z, f z.1.1 * g (anchorRead D M U B z) ∂anchoredLaw D ht U :=
      (S.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M g f hf hb hms).symm.trans
        (he.trans (U.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s B M g f hf hb hmu))
    _ = _ := (integral_map hMapU.aemeasurable hF.aestronglyMeasurable).symm

private def namedPair {O : Type} (D : Trial) (q : Level) {M : Finset (Name O)}
    (x y : Name O) (v : Assignment (Configuration D.N) M) : ℝ :=
  centeredDrawOverlap D q (readAssignment v x, readAssignment v y)

private def residualWeight {O : Type} (D : Trial) (ht : 0 < D.ρ)
    {M : Finset (Name O)} (G : Assignment (Configuration D.N) M → ℝ)
    (p : Level) (x y : Name O) (z : AnisotropicDisorderBrownianSample D.N × Assignment (Configuration D.N) M) :=
  G z.2 * (namedPair D p x y z.2 - anchorPredictor D ht p z.1)

private theorem measurable_residualWeight {O : Type} (D : Trial) (ht : 0 < D.ρ)
    {M : Finset (Name O)} (G : Assignment (Configuration D.N) M → ℝ)
    (p : Level) (x y : Name O) : Measurable (residualWeight D ht G p x y) :=
  ((measurable_of_finite G).comp measurable_snd).mul
    (((measurable_of_finite (namedPair D p x y)).comp measurable_snd).sub
      ((anchorPredictor_measurable D ht p).comp measurable_fst))

private theorem residualWeight_memLp {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (A : Multiset (Name O)) {M : Finset (Name O)}
    (G : Assignment (Configuration D.N) M → ℝ) (p : Level) (x y : Name O) :
    MemLp (fun z => residualWeight D ht G p x y (z.1.1, anchorRead D M S A z)) 2
      (anchoredLaw D ht S) := by
  let _ := anchoredLaw_probability D ht S
  let W := anchorRead D M S A
  let G₀ := ∑ a, ‖G a‖
  have hG (a : Assignment (Configuration D.N) M) : ‖G a‖ ≤ G₀ :=
    Finset.single_le_sum (fun b _ => norm_nonneg (G b)) (Finset.mem_univ a)
  have hm : Measurable (fun z : AnchoredOutcome D S => residualWeight D ht G p x y (z.1.1, W z)) :=
    (measurable_residualWeight D ht G p x y).comp
      (measurable_fst.fst.prodMk (measurable_anchorRead D M S A))
  refine (MemLp.of_bound (p := 2) hm.aestronglyMeasurable (G₀ * 4) (.of_forall fun z => ?_))
  unfold residualWeight
  rw [norm_mul]
  refine mul_le_mul (hG _) ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    ((norm_nonneg (G (W z))).trans (hG _))
  exact (add_le_add (centeredDrawOverlap_bound D p _) (anchorPredictor_bound D ht p _)).trans_eq (by norm_num)

private theorem centeredPathRead {O : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine (Name O))
    (q : Level) (Z : AnchoredOutcome D S → ℝ) :
    (∫ z, Z z * anchorPredictor D ht q z.1.1 ∂anchoredLaw D ht S) =
      ∫ z, Z z * centeredSelf D q (standardSKMarkedCompression z.1) ∂anchoredLaw D ht S := by
  exact integral_congr_ae ((anchoredPredictor_eq_path D ht q S).mono fun z h => congrArg (Z z * ·) h)

private theorem laterProductError {O : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine (Name O))
    (q : Level) {Z X : AnchoredOutcome D S → ℝ} (hZ : MemLp Z 2 (anchoredLaw D ht S))
    (hX : Measurable X) {C : ℝ} (hXC : ∀ z, ‖X z‖ ≤ C)
    {E : ℝ} (hE : (∫ z, (Z z)^2 ∂anchoredLaw D ht S) ≤ E)
    (hSq : (∫ z, (X z - anchorPredictor D ht q z.1.1)^2 ∂anchoredLaw D ht S) ≤ physicalThermalSquare D q) :
    |(∫ z, Z z * X z ∂anchoredLaw D ht S) -
      (∫ z, Z z * anchorPredictor D ht q z.1.1 ∂anchoredLaw D ht S)| ≤
      Real.sqrt E * Real.sqrt (physicalThermalSquare D q) := by
  let Λ := anchoredLaw D ht S
  let _ : IsProbabilityMeasure Λ := anchoredLaw_probability D ht S
  let B (z : AnchoredOutcome D S) := anchorPredictor D ht q z.1.1
  have hB : Measurable B := (anchorPredictor_measurable D ht q).comp measurable_fst.fst
  have hB₂ : MemLp B 2 Λ := MemLp.of_bound hB.aestronglyMeasurable 2
    (.of_forall fun z => anchorPredictor_bound D ht q z.1.1)
  have hX₂ : MemLp X 2 Λ := MemLp.of_bound hX.aestronglyMeasurable C (.of_forall hXC)
  have hZi := hZ.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hi₁ := hZi.mul_bdd hX.aestronglyMeasurable (.of_forall hXC)
  have hi₂ := hZi.mul_bdd hB.aestronglyMeasurable (.of_forall fun z => anchorPredictor_bound D ht q z.1.1)
  have hPay := Thermal.abs_product_integral hZ (hX₂.sub hB₂)
  have he : (fun z => Z z * (X - B) z) = fun z => Z z * X z - Z z * B z :=
    funext fun z => mul_sub _ _ _
  rw [he, integral_sub hi₁ hi₂] at hPay
  exact hPay.trans (mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hSq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1000000 in
private theorem prunedSectionBound {O : Type} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p : Level} {L : ℝ} (hL : ShortLaterPath D p L)
    {T U : CompactTree (Name O)} (hn : T.labels.Nodup) (a : Name O) (ha : a ∈ T.labels)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ T.labels)
    (keep : Name O → Prop) (hka : keep a) (hkM : ∀ x ∈ M, keep x)
    (hTrim : T.trimKeep keep = some U) (σ : Times) (v : ClockLevel) (hv : v ∉ U.forkNodes)
    (G : Assignment (Configuration D.N) M → ℝ) (x y : Name O) (E : ℝ)
    {g F : Level → ℝ} (hg : Measurable g) (hb : ∀ q, |g q| ≤ 1) (hF : Measurable F)
    (hZero : ∀ q ∈ Ioi p, g q = 0 → F q = 0)
    (hPoint : ∀ q ∈ Ioi p, g q ≠ 0 →
      let Tq := T.retimeClocks (Function.update σ v q)
      Tq.forward 0 ∧
      ∀ (S : Spine (Name O)) (A : Multiset (Name O)), Tq.focus a = some ⟨S,A⟩ →
        let Λ := anchoredLaw D ht S
        let Z (z : AnchoredOutcome D S) := residualWeight D ht G p x y (z.1.1, anchorRead D M S A z)
        (∫ z, (Z z)^2 ∂Λ) ≤ E ∧
        ∃ (X : AnchoredOutcome D S → ℝ), Measurable X ∧ (∀ z, ‖X z‖ ≤ 2) ∧
          (∫ z, (X z - anchorPredictor D ht q z.1.1)^2 ∂Λ) ≤ physicalThermalSquare D q ∧
          F q = g q * (∫ ω, Z ω * X ω ∂Λ)) :
    |∫ q in Ioi p, F q ∂freeMeasure D| ≤ Real.sqrt E *
      (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) := by
  by_cases hSome : ∃ q ∈ Ioi p, g q ≠ 0
  swap
  · rw [setIntegral_eq_zero_of_forall_eq_zero (fun q hq => hZero q hq (not_ne_iff.mp
      (fun h => hSome ⟨q,hq,h⟩))), abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => Real.sqrt_nonneg _))
  let V := U.retimeClocks σ
  have hVU : V.labels = T.labels.filter keep := by
    rw [CompactTree.retime_labels]
    simpa only [hTrim, Option.elim_some] using T.trimKeep_labels keep
  have hVn : V.labels.Nodup := hVU ▸ hn.filter keep
  have hva : a ∈ V.labels := hVU ▸ Multiset.mem_filter.mpr ⟨ha,hka⟩
  obtain ⟨R, hR, hV, _, _⟩ := V.focus_of_nodup a hVn hva
  let Λ := anchoredLaw D ht R.stem
  let _ : IsProbabilityMeasure Λ := anchoredLaw_probability D ht R.stem
  let Z (z : AnchoredOutcome D R.stem) :=
    residualWeight D ht G p x y (z.1.1, anchorRead D M R.stem R.terminal z)
  have hZ := residualWeight_memLp D ht R.stem R.terminal G p x y
  have hZm : Measurable Z :=
    (measurable_residualWeight D ht G p x y).comp
      (measurable_fst.fst.prodMk (measurable_anchorRead D M R.stem R.terminal))
  have hLaws (q : Level) (hq : q ∈ Ioi p) (hgq : g q ≠ 0) :
      let Tq := T.retimeClocks (Function.update σ v q)
      ∃ Q : LeafFocus (Name O), Tq.focus a = some Q ∧
        (anchoredLaw D ht Q.stem).map (fun z => (z.1.1, anchorRead D M Q.stem Q.terminal z)) =
          Λ.map (fun z => (z.1.1, anchorRead D M R.stem R.terminal z)) := by
    intro Tq
    have hLabels : Tq.labels = T.labels := CompactTree.retime_labels _ _
    have ho := (hPoint q hq hgq).1
    obtain ⟨Q,hQ,hEq,_,_⟩ := Tq.focus_of_nodup a (hLabels ▸ hn) (hLabels ▸ ha)
    have hRet : U.retimeClocks (Function.update σ v q) = V := by
      apply U.retime_congr_forkNodes
      intro r hr
      have hne : r ≠ v := by
        intro e
        subst r
        exact hv hr
      exact Function.update_of_ne hne _ _
    have hTrimq : Tq.trimKeep keep = some V := by
      change (T.retimeClocks (Function.update σ v q)).trimKeep keep = _
      rw [CompactTree.retime_trim, hTrim, Option.map_some, hRet]
    exact ⟨Q,hQ,anchorTrimLaw D ht hQ hR hEq hV ho (hLabels ▸ hn) (hLabels ▸ ha) M
      (hLabels ▸ hM) keep hka hkM hTrimq⟩
  have hMove (q : Level) (hq : q ∈ Ioi p) (hgq : g q ≠ 0) :
      ∃ (Q : LeafFocus (Name O)), (T.retimeClocks (Function.update σ v q)).focus a = some Q ∧
        ∀ {J : AnisotropicDisorderBrownianSample D.N × Assignment (Configuration D.N) M → ℝ},
          Measurable J →
          (∫ z, J (z.1.1, anchorRead D M Q.stem Q.terminal z) ∂anchoredLaw D ht Q.stem) =
            ∫ z, J (z.1.1, anchorRead D M R.stem R.terminal z) ∂Λ := by
    obtain ⟨Q,hQ,hLaw⟩ := hLaws q hq hgq
    refine ⟨Q,hQ,fun {_} hJ => ?_⟩
    have hMap (S : Spine (Name O)) (A : Multiset (Name O)) :
        Measurable (fun z : AnchoredOutcome D S => (z.1.1, anchorRead D M S A z)) :=
      measurable_fst.fst.prodMk (measurable_anchorRead D M S A)
    exact (integral_real_comp ⟨hMap Q.stem Q.terminal,hLaw⟩ hJ).trans
      (integral_real_comp ⟨hMap R.stem R.terminal,rfl⟩ hJ).symm
  have hE : (∫ z, (Z z)^2 ∂Λ) ≤ E := by
    obtain ⟨q,hq,hgq⟩ := hSome
    obtain ⟨Q,hQ,hEq⟩ := hMove q hq hgq
    rw [← hEq ((measurable_residualWeight D ht G p x y).pow_const 2)]
    exact (hPoint q hq hgq).2 Q.stem Q.terminal hQ |>.1
  refine laterSectionBound hN ht hL (anchoredLaw_path_preserving D ht R.stem) hZm hZ hE hg hb hF ?_
  filter_upwards [ae_restrict_mem (μ := freeMeasure D) measurableSet_Ioi] with q hq
  by_cases hgq : g q = 0
  · rw [hZero q hq hgq, hgq, zero_mul, sub_zero, abs_zero]
    positivity
  obtain ⟨Q,hQ,hEq⟩ := hMove q hq hgq
  obtain ⟨hZq,X,hXm,hXb,hXsq,he⟩ := (hPoint q hq hgq).2 Q.stem Q.terminal hQ
  have hm : Measurable (fun w : AnisotropicDisorderBrownianSample D.N × Assignment (Configuration D.N) M =>
      residualWeight D ht G p x y w * anchorPredictor D ht q w.1) :=
    (measurable_residualWeight D ht G p x y).mul ((anchorPredictor_measurable D ht q).comp measurable_fst)
  change |F q - g q * (∫ z, Z z * centeredSelf D q (standardSKMarkedCompression z.1) ∂Λ)| ≤ _
  rw [← centeredPathRead D ht R.stem q Z, ← hEq hm, he, ← mul_sub, abs_mul]
  exact ((mul_le_mul_of_nonneg_right (hb q) (abs_nonneg _)).trans_eq (one_mul _)).trans
    (laterProductError D ht Q.stem q (residualWeight_memLp D ht Q.stem Q.terminal G p x y) hXm hXb hZq hXsq)

private theorem readPairAtFork {O : Type} (D : Trial) (p : Level) (S : Spine (Name O))
    (P : CompactForest (Name O)) (M : Finset (Name O)) {x y : Name O}
    (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P) (hxm : x ∈ M) (hym : y ∈ M)
    (hM : ∀ o ∈ M, (S.plug (.fork p P)).labels.count o = 1) (v : Spine.ForkSample D.N S P) :
    namedPair D p x y (forkRead D M S p P v) =
      forkPairTest D p (forestShapeOf P).1 x y v.2.2 := by
  unfold namedPair forkRead forkPairTest
  rw [S.readFork_active p P M x hxm hx (hM x hxm), S.readFork_active p P M y hym hy (hM y hym)]
  rfl

set_option maxHeartbeats 1000000 in
private theorem residualPayoffAtFork {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (p : Level) (P : CompactForest (Name O)) (T : CompactTree (Name O))
    (hT : T = S.plug (.fork p P)) (ho : T.forward 0) (hn : T.labels.Nodup)
    (a : Name O) (ha : a ∈ forestLabels P) (M : Finset (Name O))
    (hM : ∀ z ∈ M, T.labels.count z = 1) {S' : Spine (Name O)} {A : Multiset (Name O)}
    (hFocus : T.focus a = some ⟨S', A⟩) (hEq : T = S'.plug (.leaf A))
    (x y : Name O) (hxm : x ∈ M) (hym : y ∈ M)
    (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P)
    (F : Assignment (Configuration D.N) M → ℝ) :
    (∫ z, residualWeight D ht F p x y (z.1.1, anchorRead D M S' A z) ∂anchoredLaw D ht S') =
      ∫ z, F (forkRead D M S p P z) * forkResidual D ht p P x y (z.1,z.2.2)
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  let J (v : AnisotropicObservationState D.N × Assignment (Configuration D.N) M) :=
    F v.2 * (namedPair D p x y v.2 - nativeForkPredictor D ht p v.1)
  have hJ : Measurable J := ((measurable_of_finite F).comp measurable_snd).mul
    (((measurable_of_finite (namedPair D p (M := M) x y)).comp measurable_snd).sub
      ((nativePairRead_measurable D ht p _).comp measurable_fst))
  refine (anchorForkIntegral D ht S p P T hT ho hn a ha M hM hFocus hEq hJ).trans ?_
  apply integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [J]
  rw [readPairAtFork D p S P M hx hy hxm hym (hT ▸ hM)]
  rfl

set_option maxHeartbeats 1000000 in
private theorem mixedDifferenceAtAnchor {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G V : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (p q : Level) (a b : O) (i j : ℕ) (I : Finset ℕ) (x y : Name O)
    (T : CompactTree (Name O)) (S : Spine (Name O)) (A : Multiset (Name O))
    (hT : T = S.plug (.leaf A)) (ho : T.forward 0) (hn : T.labels.Nodup) (ha : Sum.inl a ∈ A)
    (hSep : ¬T.shareLeaf (mark i false) (mark i true)) (hq : T.sharedLevel (mark i false) (mark i true) = q)
    (M : Finset (Name O)) (hM : ∀ u ∈ M, u ∈ T.labels)
    (hRM : ∀ o ∈ R, Sum.inl o ∈ M) (hiM : ∀ e, mark i e ∈ M)
    (P : Finset (Name O)) (hRP : ∀ o ∈ R, Sum.inl o ∈ P)
    (hPx : x ∈ P) (hPy : y ∈ P) (hiP : ∀ e, mark i e ∈ P)
    (hRow : ∀ w : Name O → Configuration D.N,
      V (old w) * (∏ k ∈ I, markedFluctuation D k T w) =
        (G (old w) * centeredDrawOverlap D q (w (mark i false), w (mark i true))) *
          centeredDrawOverlap D p (w x,w y)) :
    mixedRowCharge D ht V a b i j I T - mixedProjectedCharge D ht G p a b i j M T =
      projectedScalarFactor D a b i j T *
        (∫ z, residualWeight D ht
          (fun w : Assignment (Configuration D.N) P => G (old (readAssignment w)) *
            namedPair D q (mark i false) (mark i true) w) p x y (z.1.1, anchorRead D P S A z)
          ∂anchoredLaw D ht S) := by
  have hS : S.ordered 0 := (S.clockOrdered_plug 0 (.leaf A)).mp (hT ▸ ho) |>.1
  have h₀ := mixedProjectedMoment_anchored D ht G p a i M S A ha (hT ▸ ho) (hT ▸ hn) R hG hRM
    (hT ▸ hM) (hiM false) (hiM true)
  have h₁ := namedEval_anchored D ht S hS A (hT ▸ hn)
    (fun w => V (old w) * ∏ k ∈ I, markedFluctuation D k T w)
  rw [← hT] at h₀ h₁
  unfold mixedRowCharge mixedProjectedCharge
  rw [← mul_sub, clippedProductMoment_eq D ht V I T ho, productMoment, h₀, h₁]
  congr 1
  let F (w : Name O → Configuration D.N) :=
    G (old w) * centeredDrawOverlap D q (w (mark i false), w (mark i true))
  let X (w : Name O → Configuration D.N) := centeredDrawOverlap D p (w x, w y)
  have hRowInt := anchoredSpins_function_integrable D ht S A (fun w => F w * X w)
  have hProjInt := anchoredSpins_projection_integrable D ht S A F p
  have hMarked (w : Name O → Configuration D.N) :
      G (old w) * markedFluctuation D i T w = F w := by
    simp only [markedFluctuation, hSep, ite_false, hq, atPair, centeredDrawOverlap, F]
  simp_rw [hRow, hMarked]
  rw [← integral_sub hRowInt hProjInt]
  refine integral_congr_ae (.of_forall fun z => ?_)
  let w := anchoredSpins D S A z
  let v := anchorRead D P S A z
  have hRead (u : Name O) (hu : u ∈ P) : readAssignment v u = w u := read_mem _ hu
  have h₀' : G (old (readAssignment v)) = G (old w) := hG _ _ (fun o he => hRead _ (hRP o he))
  change (F w * X w - anchorPredictor D ht p z.1.1 * F w) =
    (G (old (readAssignment v)) * namedPair D q (mark i false) (mark i true) v) *
      (namedPair D p x y v - anchorPredictor D ht p z.1.1)
  rw [h₀']
  unfold namedPair
  simp only [hRead _ hPx, hRead _ hPy, hRead _ (hiP false), hRead _ (hiP true)]
  change F w * X w - _ * F w = F w * (X w - _)
  ring

set_option maxHeartbeats 1000000 in
private theorem anchoredResidualSquare {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (p : Level) (P : CompactForest (Name O)) (T : CompactTree (Name O))
    (hT : T = S.plug (.fork p P)) (ho : T.forward 0) (hn : T.labels.Nodup)
    (a : Name O) (ha : a ∈ forestLabels P) (M : Finset (Name O))
    (hM : ∀ z ∈ M, T.labels.count z = 1) {S' : Spine (Name O)} {A : Multiset (Name O)}
    (hFocus : T.focus a = some ⟨S',A⟩) (hEq : T = S'.plug (.leaf A))
    (x y : Name O) (hxm : x ∈ M) (hym : y ∈ M)
    (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P) (hsep : separatedAtFork x y P)
    (G : Assignment (Configuration D.N) M → ℝ) (H : Spine.SideOutcome D.N S → ℝ)
    (hG : ∀ z, G (forkRead D M S p P z) = H z.2.1) :
    (∫ z, (G (anchorRead D M S' A z) *
        (namedPair D p x y (anchorRead D M S' A z) - anchorPredictor D ht p z.1.1))^2
          ∂anchoredLaw D ht S') =
      ∫ ω, (∫ u, (H u)^2 ∂S.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D := by
  let state := anisotropicNativeObservation (trialCompleted D ht) D.profile.val p
  let e₁ (z : AnchoredOutcome D S') := (state z.1.1, anchorRead D M S' A z)
  let e₂ (z : Spine.ForkSample D.N S P) := (state z.1, forkRead D M S p P z)
  let Λ := anchoredLaw D ht S'
  let Ξ := S.forkLaw (trialCompleted D ht) D.profile.val D.s p P
  have hLaw : Λ.map e₁ = Ξ.map e₂ := anchorForkLaw D ht S p P T hT ho hn a ha M hM hFocus hEq
  have hState := measurable_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p
  have hm₁ : Measurable e₁ := (hState.comp measurable_fst.fst).prodMk (measurable_anchorRead D M S' A)
  have hm₂ : Measurable e₂ := (hState.comp measurable_fst).prodMk (measurable_forkRead D M S p P)
  let F (v : AnisotropicObservationState D.N × Assignment (Configuration D.N) M) :=
    (G v.2 * (namedPair D p x y v.2 - nativeForkPredictor D ht p v.1))^2
  have hF : Measurable F := ((measurable_of_finite G |>.comp measurable_snd).mul
    ((measurable_of_finite (namedPair D p (M := M) x y) |>.comp measurable_snd).sub
      ((nativePairRead_measurable D ht p _).comp measurable_fst))).pow_const 2
  have hForward := (S.clockOrdered_plug 0 (.fork p P)).mp (hT ▸ ho)
  have hCount (o : Name O) (hom : o ∈ M) (ho' : o ∈ forestLabels P) :
      (forestShapeLabels (forestShapeOf P).1).count o = 1 := by
    have h := hM o hom
    rw [hT, Spine.plug_labels, CompactTree.labels, Multiset.count_add] at h
    have hpos := Multiset.count_pos.mpr ho'
    rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
    omega
  calc
    _ = ∫ z, F (e₁ z) ∂Λ := rfl
    _ = ∫ v, F v ∂(Ξ.map e₂) := (integral_real_comp ⟨hm₁,hLaw⟩ hF)
    _ = ∫ z, F (e₂ z) ∂Ξ := (integral_real_comp ⟨hm₂,rfl⟩ hF).symm
    _ = ∫ z, (H z.2.1)^2 * (forkResidual D ht p P x y (z.1,z.2.2))^2 ∂Ξ := by
      apply integral_congr_ae (.of_forall fun z => ?_)
      dsimp only [F, e₂]
      rw [hG, readPairAtFork D p S P M hx hy hxm hym (hT ▸ hM)]
      rw [mul_pow]
      rfl
    _ = _ := S.forkResidual_square_path D ht hForward.2.1 p P hForward.2.2.2 x y hsep
      (hCount x hxm hx) (hCount y hym hy) (fun u => (H u)^2)

private theorem freeAtomless {D : Trial} (hc : WeakClock D) (hm : VarianceClockMassTransport D)
    (q : Level) : freeMeasure D {q} = 0 := by
  have h : imageFreeMeasure D {varianceMap D q} = 0 := hm.2.2.2.2.2.1 _
  rw [imageFreeMeasure, Measure.map_apply hc.continuous.measurable (measurableSet_singleton _),
    show varianceMap D ⁻¹' {varianceMap D q} = {q} from Set.ext (fun _ => hc.monotone.injective.eq_iff)] at h
  exact h

private theorem afterClass {h : ℕ} {t : JointTimes h} (ht : ∀ k, t.1 k < t.2) (q : Level) :
    shortClass t q = .after ↔ t.2 < q := by
  unfold shortClass
  split_ifs with h₁ h₂ h₃
  · subst q
    simp
  · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h₂
    rw [← hk]
    simp [(ht k).not_gt]
  · simp [h₃.not_gt]
  · simp [lt_of_le_of_ne (le_of_not_gt h₃) (Ne.symm h₁)]

mutual
  private theorem forward_step {X : Type} (σ : Times) (x : X) (v a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x v a T) (h : s.draw.Allows σ)
      (ho : (T.retimeClocks σ).forward (σ a)) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨h.1.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨ho.1, forward_forest_step σ x v p P hs h ho.2⟩
      · exact ⟨ho.1, trivial, ho.2⟩
      · exact ⟨h.1.le, ⟨h.2.le, ho.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_forest_step {X : Type} (σ : Times) (x : X) (v a : ClockLevel)
      (P : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x v a P)
      (h : s.draw.Allows σ) (ho : (P.retimeClocks σ).forward (σ a)) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨forward_step σ x v a T hs h ho.1, ho.2⟩
      · exact ⟨ho.1, forward_forest_step σ x v a P hs h ho.2⟩
  termination_by structural P
end

private theorem forward_route {X : Type} (σ : Times) (a : ClockLevel)
    (xs : List (X × ClockLevel)) (T : CompactTree X) (R : Route X)
    (hR : R ∈ routes a xs T) (hAllowed : R.allowed σ) (hT : (T.retimeClocks σ).forward (σ a)) :
    (R.tree.retimeClocks σ).forward (σ a) := by
  induction xs generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z xs ih =>
    obtain ⟨x,v⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hMapped⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hMapped
    exact ih s.result r hr (fun d hd => hAllowed d (List.mem_cons_of_mem _ hd))
      (forward_step σ x v a T hs (hAllowed s.draw List.mem_cons_self) hT)

private theorem stem_le_fork {X : Type} (S : Spine X) (u a : ClockLevel) (P : CompactForest X)
    (ho : (S.plug (.fork u P)).forward a) :
    a ≤ u ∧ ∀ v ∈ stem S, v ≤ u := by
  induction S generalizing a with
  | hole => exact ⟨ho.1, fun _ h => False.elim h⟩
  | fork q L S R ih =>
    have hSub : (S.plug (.fork u P)).forward q := by
      exact ((Spine.forestClockOrdered_shape_append q L (.cons (S.plug (.fork u P)) R)).mp ho.2).2.1
    obtain ⟨hqu, hs⟩ := ih q hSub
    refine ⟨ho.1.trans hqu, fun v hv => ?_⟩
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact hqu
    · exact hs v hv'

private theorem latePairLocated {X : Type} (S : Spine X) (P : CompactForest X)
    (p v : ClockLevel) (x y : X) (σ : Times) (hσ : σ p < σ v)
    (ho : ((S.plug (.fork p P)).retimeClocks σ).forward 0)
    (hn : (S.plug (.fork p P)).labels.Nodup) (hx : x ∈ (S.plug (.fork p P)).labels)
    (hy : y ∈ (S.plug (.fork p P)).labels)
    (hv : (S.plug (.fork p P)).sharedLevel x y = v) :
    (x ∈ S.labels ∧ y ∈ S.labels) ∨ ∃ C ∈ P.trees, x ∈ C.labels ∧ y ∈ C.labels := by
  let U : CompactTree X := .fork p P
  have hN := Multiset.nodup_add.mp (by simpa only [Spine.plug_labels] using hn :
    (S.labels + U.labels).Nodup)
  have hle (u : ClockLevel) (hu : u ∈ stem S) : σ u ≤ σ p := by
    rw [Spine.retime_plug, CompactTree.retimeClocks] at ho
    exact (stem_le_fork (S.retimeClocks σ) (σ p) 0 (P.retimeClocks σ) ho).2 (σ u)
      (by rw [stem_retime]; exact Set.mem_image_of_mem σ hu)
  have hImposs (z w : X) (hz : z ∈ U.labels) (hw : w ∉ U.labels)
      (hw' : w ∈ (S.plug U).labels) (he : (S.plug U).sharedLevel z w = v) : False := by
    have h := Placement.crossing S U hn hz hw hw'
    rw [he] at h
    exact hσ.not_ge (hle v h)
  by_cases hx' : x ∈ U.labels
  · have hy' : y ∈ U.labels := by
      by_contra h
      exact hImposs x y hx' h hy hv
    obtain ⟨C,hC,hxC⟩ := (CompactForest.label_mem_trees P x).mp hx'
    obtain ⟨B,hB,hyB⟩ := (CompactForest.label_mem_trees P y).mp hy'
    have hEq : C = B := by
      by_contra hNe
      have hp := S.level_in_plug U hn hx' hy'
      change (S.plug U).sharedLevel x y = U.sharedLevel x y at hp
      rw [hv, CompactForest.distinctChildren_level hN.2.1 p hC hB hNe hxC hyB] at hp
      exact hσ.ne (congrArg σ hp.symm)
    exact Or.inr ⟨C,hC,hxC,hEq.symm ▸ hyB⟩
  · have hy' : y ∉ U.labels := by
      intro h
      exact hImposs y x h hx' hx ((sharedLevel_comm _ _ _).trans hv)
    rw [Spine.plug_labels] at hx hy
    exact Or.inl ⟨(Multiset.mem_add.mp hx).resolve_right hx', (Multiset.mem_add.mp hy).resolve_right hy'⟩

private theorem separatedAtFork_iff {X : Type} (x y : X) (P : CompactForest X) :
    separatedAtFork x y P ↔ ∀ C ∈ P.trees, ¬(x ∈ C.labels ∧ y ∈ C.labels) := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => simp [separatedAtFork, CompactForest.trees]
  | cons C P _ ih =>
    rw [separatedAtFork, ih]
    simp only [CompactForest.trees, List.forall_mem_cons]

private theorem separatedAtFork_retime {X : Type} (σ : Times) (x y : X) (P : CompactForest X)
    (h : separatedAtFork x y P) : separatedAtFork x y (P.retimeClocks σ) := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => trivial
  | cons C P _ ih =>
    exact ⟨by simpa only [CompactTree.retime_labels] using h.1, ih h.2⟩

private theorem anchoredLaterSquare {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (q : Level) (P : CompactForest (Name O)) (T : CompactTree (Name O))
    (hT : T = S.plug (.fork q P)) (ho : T.forward 0) (hn : T.labels.Nodup)
    (a : Name O) (ha : a ∈ forestLabels P) {S' : Spine (Name O)} {A : Multiset (Name O)}
    (hFocus : T.focus a = some ⟨S',A⟩) (hEq : T = S'.plug (.leaf A))
    (x y : Name O) (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P) (hSep : separatedAtFork x y P) :
    (∫ z, (centeredDrawOverlap D q (anchoredSpins D S' A z x, anchoredSpins D S' A z y) -
      anchorPredictor D ht q z.1.1)^2 ∂anchoredLaw D ht S') = physicalThermalSquare D q := by
  let M : Finset (Name O) := {x,y}
  have hM : ∀ o ∈ M, T.labels.count o = 1 := by
    intro o ho'
    apply Multiset.count_eq_one_of_mem hn
    rw [hT]
    exact S.mem_plug (.fork q P) ((Finset.mem_insert.mp ho').elim (fun e => e.symm ▸ hx)
      (fun h => (Finset.mem_singleton.mp h).symm ▸ hy))
  have hxm : x ∈ M := Finset.mem_insert_self _ _
  have hym : y ∈ M := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h := anchoredResidualSquare D ht S q P T hT ho hn a ha M hM hFocus hEq
    x y hxm hym hx hy hSep (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  have hOne (ω : Path.Point D) : (∫ _u, (1:ℝ)^2 ∂S.trialSideKernel D ω) = 1 := by
    let _ := (S.trialSideKernel_markov D).isProbabilityMeasure (show Sample D from ω)
    rw [one_pow, integral_const, probReal_univ, one_smul]
  simp only [one_mul, hOne, Energy.drawThermal_integral_eq] at h
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans h
  have hx' : readAssignment (anchorRead D M S' A z) x = anchoredSpins D S' A z x := read_mem _ hxm
  have hy' : readAssignment (anchorRead D M S' A z) y = anchoredSpins D S' A z y := read_mem _ hym
  simp only [namedPair, hx', hy']

mutual
  private theorem below_of_clock_absent {X : Type} (p : ClockLevel) (x : X) (Q : Prop)
      (T : CompactTree X) (h : p ∉ T.forkNodes) : Below p x Q T := by
    cases T with
    | leaf => trivial
    | fork q P =>
      have hh : p ≠ q ∧ p ∉ forestForkNodes P := by
        simpa only [forkNodes, Finset.mem_insert, not_or] using h
      exact ⟨fun e => (hh.1 e.symm).elim, belowForest_of_clock_absent p x Q P hh.2⟩
  termination_by structural T

  private theorem belowForest_of_clock_absent {X : Type} (p : ClockLevel) (x : X) (Q : Prop)
      (P : CompactForest X) (h : p ∉ forestForkNodes P) : BelowForest p x Q P := by
    cases P with
    | nil => trivial
    | cons T P =>
      have hh : p ∉ T.forkNodes ∧ p ∉ forestForkNodes P := by
        simpa only [forestForkNodes, Finset.mem_union, not_or] using h
      exact ⟨below_of_clock_absent p x Q T hh.1, belowForest_of_clock_absent p x Q P hh.2⟩
  termination_by structural P
end

private theorem below_of_marked_fork {X : Type} (u : ClockLevel) (x : X) (Q : Prop) (S : Spine X)
    (P : CompactForest X) (hS : S.excludesClock u) (hP : u ∉ forestForkNodes P)
    (hx : x ∈ forestLabels P ↔ Q) : Below u x Q (S.plug (.fork u P)) := by
  induction S with
  | hole => exact ⟨fun _ => hx, belowForest_of_clock_absent u x Q P hP⟩
  | fork q L S R ih =>
    refine ⟨fun e => (hS.1 e.symm).elim, (below_append _ _ _ _ _).2 ⟨?_,?_,?_⟩⟩
    · exact belowForest_of_clock_absent u x Q L hS.2.1
    · exact ih hS.2.2.1
    · exact belowForest_of_clock_absent u x Q R hS.2.2.2

private theorem filter_none {X : Type} (S : Multiset X) {K : X → Prop} [DecidablePred K]
    (h : ∀ z ∈ S, ¬ K z) : S.filter K = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  exact fun z hz => h z (Multiset.mem_filter.mp hz).1 (Multiset.mem_filter.mp hz).2

private theorem filter_one {X : Type} (S : Multiset X) {K : X → Prop} [DecidablePred K]
    (hn : S.Nodup) (v : X) (hv : v ∈ S) (hK : ∀ z, K z ↔ z = v) :
    S.filter K = v ::ₘ 0 := by
  apply (Multiset.Nodup.ext (hn.filter _) (by simp)).mpr
  intro q
  simp only [Multiset.mem_filter, Multiset.mem_cons, Multiset.notMem_zero, or_false, hK]
  exact ⟨And.right, fun e => ⟨e.symm ▸ hv, e⟩⟩

private theorem after_slots_unique {X : Type} (a : ClockLevel) (T : CompactTree X)
    (xs : List (X × ClockLevel)) (R : Route X) (hU : Unused a T xs)
    (hR : R ∈ routes a xs T) (v : ClockLevel) (hv : v ∈ R.freeSlots) :
    R.tree.windowForks {v} = v ::ₘ 0 := by
  rw [window_filter, route_clocks hR, Multiset.filter_add]
  have hno : v ∉ T.windowForks univ := by
    obtain ⟨z,hz,hv'⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hv)
    intro h
    exact (hU.2 z hz).2 (hv'.symm ▸ ((T.mem_windowForks univ v).mp h).2)
  have hF (d : DecidablePred (· ∈ ({v} : Set ClockLevel))) :
      @Multiset.filter _ (· ∈ ({v} : Set ClockLevel)) d (T.windowForks univ) = 0 :=
    @filter_none _ _ _ d (fun z hz he => hno ((show z = v from he) ▸ hz))
  rw [hF, add_zero]
  exact @filter_one _ _ (· ∈ ({v} : Set ClockLevel)) (Classical.decPred _)
    (Multiset.coe_nodup.mpr (freeSlots_unique hU hR)) v (Multiset.mem_coe.mpr hv)
    (fun _ => Set.mem_singleton_iff)

private theorem untouched_slot {X : Type} {a u : ClockLevel} {T : CompactTree X}
    {xs : List (X × ClockLevel)} {R : Route X} (hU : Unused a T xs) (hR : R ∈ routes a xs T)
    (hu : u ∈ T.forkNodes) (h : T.windowForks {u} = u ::ₘ 0) :
    R.tree.windowForks {u} = u ::ₘ 0 := by
  have hNo : u ∉ R.freeSlots := by
    intro hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hm)
    exact (hU.2 z hz).2 (he.symm ▸ hu)
  have hNil (d : DecidablePred (· ∈ ({u} : Set ClockLevel))) :
      @Multiset.filter _ (· ∈ ({u} : Set ClockLevel)) d (↑R.freeSlots : Multiset ClockLevel) = 0 :=
    @filter_none _ _ _ d (fun z hz he => hNo ((show z = u from he) ▸ Multiset.mem_coe.mp hz))
  rw [window_filter, route_clocks hR, Multiset.filter_add, hNil, zero_add, ← window_filter]
  exact h

private theorem spine_excludes_of_singleton {X : Type} (S : Spine X) (v : ClockLevel)
    (hS : S.avoidsWindow {v}) : S.excludesClock v := by
  induction S with
  | hole => trivial
  | fork r L S R ih =>
    refine ⟨?_,?_,ih hS.2.2.1,?_⟩
    · exact fun e => hS.1 (e.symm ▸ Set.mem_singleton v)
    · intro h
      have he := (L.mem_windowForks {v} v).mpr ⟨rfl,h⟩
      exact Multiset.notMem_zero v (hS.2.1 ▸ he)
    · intro h
      have he := (R.mem_windowForks {v} v).mpr ⟨rfl,h⟩
      exact Multiset.notMem_zero v (hS.2.2.2 ▸ he)

mutual
  private theorem trimReduced {X : Type} (keep : X → Prop) (T U : CompactTree X)
      (h : T.trimKeep keep = some U) : U.Reduced := by
    cases T with
    | leaf A =>
      change (if A.filter keep = 0 then none else some (.leaf (A.filter keep))) = some U at h
      split_ifs at h with hc
      obtain rfl := Option.some.inj h
      exact hc
    | fork p P =>
      have hc := trimForestReduced keep P
      cases hh : P.trimKeep keep with
      | nil => simp [CompactTree.trimKeep, hh] at h
      | cons V Q =>
        rw [hh] at hc
        cases Q with
        | nil =>
          have he : V = U := by simpa [CompactTree.trimKeep,hh] using h
          exact he ▸ hc.1
        | cons W R =>
          have he : CompactTree.fork p (.cons V (.cons W R)) = U := by
            simpa [CompactTree.trimKeep,hh] using h
          exact he ▸ ⟨by simp [CompactForest.length]; omega, hc⟩
  termination_by structural T

  private theorem trimForestReduced {X : Type} (keep : X → Prop) (P : CompactForest X) :
      ReducedForest (P.trimKeep keep) := by
    cases P with
    | nil => trivial
    | cons T P =>
      rw [CompactForest.trimKeep]
      cases h : T.trimKeep keep with
      | none => exact trimForestReduced keep P
      | some U => exact ⟨trimReduced keep T U h, trimForestReduced keep P⟩
  termination_by structural P
end

private theorem trim_one_label {X : Type} (T : CompactTree X) (hn : T.labels.Nodup)
    (a : X) (ha : a ∈ T.labels) (keep : X → Prop) (hk : ∀ z ∈ T.labels, keep z ↔ z = a) :
    T.trimKeep keep = some (twig a) := by
  obtain ⟨U, hU⟩ := Sites.keep_member keep a ((hk a ha).2 rfl) T ha
  have hL : U.labels = T.labels.filter keep := by
    simpa only [hU, Option.elim_some] using T.trimKeep_labels keep
  have hu : U.labels = a ::ₘ 0 := by
    rw [hL]
    apply (Multiset.Nodup.ext (hn.filter _) (by simp)).mpr
    intro z
    simp only [Multiset.mem_filter, Multiset.mem_cons, Multiset.notMem_zero, or_false]
    exact ⟨fun hz => (hk z hz.1).1 hz.2, fun e => e.symm ▸ ⟨ha,(hk a ha).2 rfl⟩⟩
  rw [hU, reduced_singleton (trimReduced keep T U hU) a hu]

private theorem freeWeightsBound (D : Trial) :
    (CompactWeights.ofFree D.s (freeMeasure D)).Bounded 1 1 := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  have hν : ν.real univ = 1 - D.s := by
    rw [measureReal_def, show ν univ = ENNReal.ofReal (1-D.s) from parisiFreeMeasure_univ _ _,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (D.floorRange.2.trans (by norm_num)))]
  have hw := CompactWeights.ofFree_bounded D.s ν
  have h : ‖D.s‖ + ν.real univ = 1 := by
    rw [Real.norm_of_nonneg D.floorRange.1.le, hν]
    ring
  rw [h] at hw
  exact ⟨zero_le_one,zero_le_one,hw.left,hw.right,hν.le.trans (sub_le_self _ D.floorRange.1.le)⟩

private theorem sum_bound_of_term {X : Type} (R : List X) (f : X → ℝ) {C : ℝ}
    (h : ∀ A ∈ R, |f A| ≤ C) : |(R.map f).sum| ≤ (R.length : ℝ) * C := by
  induction R with
  | nil => simp
  | cons A R ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le _ _).trans ((add_le_add (h A List.mem_cons_self)
      (ih (fun B hB => h B (List.mem_cons_of_mem _ hB)))).trans_eq (add_comm _ _))

private theorem routeConstantBound (h k : ℕ) (hk : k ≤ 3*h+6) :
    ((2 * (k + 8))^4 : ℝ) * (6 * (k + 10)^4) ≤ (2:ℝ)^(64*(h+1)^2) := by
  have hPow : (h : ℝ) + 1 ≤ (2 : ℝ)^h := by
    clear hk
    induction h with
    | zero => norm_num
    | succ h ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) h]
  have hK : (k : ℝ) ≤ 3*(h : ℝ)+6 := by exact_mod_cast hk
  have h1 : (2 : ℝ) * ((k : ℝ) + 8) ≤ 32*(2:ℝ)^h := by
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have h2 : (k : ℝ) + 10 ≤ 32*(2:ℝ)^h := by
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hExp : 43 + 8*h ≤ 64*(h+1)^2 := by nlinarith
  calc
    _ ≤ (32*(2:ℝ)^h)^4 * (6 * (32*(2:ℝ)^h)^4) := by gcongr
    _ ≤ (32*(2:ℝ)^h)^4 * (8 * (32*(2:ℝ)^h)^4) := by gcongr; norm_num
    _ = (2:ℝ)^(43+8*h) := by
      rw [show (32:ℝ) = 2^5 by norm_num, ← pow_add, ← pow_mul]
      rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hExp

private theorem separated_of_distinct_children {X : Type} {P : CompactForest X}
    (hn : (forestLabels P).Nodup) {C B : CompactTree X} (hC : C ∈ P.trees) (hB : B ∈ P.trees)
    (hCB : C ≠ B) {x y : X} (hx : x ∈ C.labels) (hy : y ∈ B.labels) : separatedAtFork x y P := by
  apply (separatedAtFork_iff _ _ _).2
  intro V hV h
  exact hCB ((CompactForest.unique_label_child hn hC hV hx h.1).trans
    (CompactForest.unique_label_child hn hV hB h.2 hy))

private theorem single_fork_parts {X : Type} (S : Spine X) (P : CompactForest X) (v : ClockLevel)
    (h : (S.plug (.fork v P)).windowForks {v} = v ::ₘ 0) :
    S.excludesClock v ∧ v ∉ forestForkNodes P := by
  have he := h
  rw [window_filter, plug_slots, Multiset.filter_add] at he
  have he' : (.fork v P : CompactTree X).windowForks univ = v ::ₘ P.windowForks univ := by
    simp only [windowForks, Set.mem_univ, ite_true]
  rw [he', @Multiset.filter_cons_of_pos _ (· ∈ ({v} : Set ClockLevel)) (Classical.decPred _) _ _
    (Set.mem_singleton v)] at he
  rw [Multiset.add_cons, Multiset.cons_inj_right] at he
  have hs : @Multiset.filter _ (· ∈ ({v} : Set ClockLevel)) (Classical.decPred _) (outerSlots S) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    exact fun z hz => Multiset.notMem_zero z (he ▸ Multiset.mem_add.mpr (.inl hz))
  have hp : @Multiset.filter _ (· ∈ ({v} : Set ClockLevel)) (Classical.decPred _) (P.windowForks univ) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    exact fun z hz => Multiset.notMem_zero z (he ▸ Multiset.mem_add.mpr (.inr hz))
  refine ⟨spine_excludes_of_singleton S v (Placement.avoids ?_), fun hv => ?_⟩
  · intro u hu hU
    exact Multiset.notMem_zero u (hs ▸ (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hU,hu⟩)
  · have hmem := (P.mem_windowForks univ v).2 ⟨Set.mem_univ _,hv⟩
    exact Multiset.notMem_zero v (hp ▸ (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hmem,rfl⟩)

set_option maxHeartbeats 1000000 in
private theorem laterAnchorChoice {X : Type} (S : Spine X) (P : CompactForest X)
    (u v : ClockLevel) {C : CompactTree X} (hC : C ∈ P.trees)
    {x y l r : X} (hx : x ∈ C.labels) (hy : y ∈ C.labels)
    (T : CompactTree X) (hT : T = S.plug (.fork u P))
    (hn : T.labels.Nodup) (hSep : ¬T.shareLeaf x y) (hv : T.sharedLevel x y = v)
    (hUnique : T.windowForks {v} = v ::ₘ 0) (hLR : separatedAtFork l r P)
    (keep : X → Prop) (hKeep : ∀ z ∈ forestLabels P, keep z → z = l ∨ z = r) :
    ∃ (S' : Spine X) (P' : CompactForest X) (a : X) (U : CompactTree X),
      T = S'.plug (.fork v P') ∧ x ∈ forestLabels P' ∧ y ∈ forestLabels P' ∧
      separatedAtFork x y P' ∧ a ∈ forestLabels P' ∧ a ∈ forestLabels P ∧
      v ∉ U.forkNodes ∧ T.trimKeep (fun z => keep z ∨ z = a) = some U := by
  have hNp : (forestLabels P).Nodup := by
    rw [hT, Spine.plug_labels, CompactTree.labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  have hPL (z : X) (hz : z ∈ C.labels) : z ∈ forestLabels P :=
    (CompactForest.label_mem_trees P z).mpr ⟨C,hC,hz⟩
  have hx' := hPL x hx
  have hy' := hPL y hy
  have hNC : C.labels.Nodup := by
    obtain ⟨L,R,hP⟩ := P.locate_tree C hC
    rw [hP, Spine.append_labels, forestLabels] at hNp
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hNp).2.1).1
  have hCs : ¬C.shareLeaf x y := by
    intro hc
    obtain ⟨L,R,hP⟩ := P.locate_tree C hC
    apply hSep
    rw [hT, S.shareLeaf_plug (.fork u P) x y (S.omitsOutside_of_plug_nodup (.fork u P) (hT ▸ hn) hy')]
    rw [CompactTree.shareLeaf, hP, Rearranged.append_share]
    exact Or.inr (Or.inl hc)
  obtain ⟨Q,q,N,B₀,B₁,hCQ,hB₀,hB₁,hBB,hxB,hyB,hq⟩ := C.splitPair_fork hNC hx hy hCs
  have hvq : v = q := by
    rw [hT, S.level_in_plug (.fork u P) (hT ▸ hn) hx' hy',
      show (.fork u P : CompactTree X).sharedLevel x y = sharedLevelForest x y u P from rfl,
      CompactForest.sameChild_level hNp u hC hx hy, hq] at hv
    exact hv.symm
  rw [← hvq] at hCQ
  obtain ⟨L,R,hP⟩ := P.locate_tree C hC
  let W := S.attach (.fork u L Q R)
  have hW : T = W.plug (.fork v N) := by
    rw [hT, hP, hCQ, show W = S.attach (.fork u L Q R) from rfl, S.attach_plug]
    rfl
  have hFill : ∀ z ∈ forestLabels N, z ∈ C.labels := fun z hz => hCQ.symm ▸ Q.mem_plug (.fork v N) hz
  have hNn : (forestLabels N).Nodup := by
    have he := hn
    rw [hW, Spine.plug_labels, CompactTree.labels] at he
    exact (Multiset.nodup_add.mp he).2.1
  have hxN := (CompactForest.label_mem_trees N x).mpr ⟨B₀,hB₀,hxB⟩
  have hyN := (CompactForest.label_mem_trees N y).mpr ⟨B₁,hB₁,hyB⟩
  have hSepN := separated_of_distinct_children hNn hB₀ hB₁ hBB hxB hyB
  have hParts := single_fork_parts W N v (hW ▸ hUnique)
  obtain ⟨k,B,hN⟩ := N.exists_indexed
  subst N
  have hUniqueChild (j j' : Fin k) (hj : ∃ z ∈ (B j).labels, keep z)
      (hj' : ∃ z ∈ (B j').labels, keep z) : j = j' := by
    obtain ⟨z,hz,hk⟩ := hj
    obtain ⟨z',hz',hk'⟩ := hj'
    have hzC := hFill z ((mem_indexedForest_labels B z).mpr ⟨j,hz⟩)
    have hzC' := hFill z' ((mem_indexedForest_labels B z').mpr ⟨j',hz'⟩)
    have he : z = z' := by
      rcases hKeep z (hPL z hzC) hk with rfl|rfl <;>
        rcases hKeep z' (hPL z' hzC') hk' with rfl|rfl
      · rfl
      · exact ((separatedAtFork_iff _ _ _).mp hLR C hC ⟨hzC,hzC'⟩).elim
      · exact ((separatedAtFork_iff _ _ _).mp hLR C hC ⟨hzC',hzC⟩).elim
      · rfl
    exact Cubic.unique_child_index B hNn hz (he.symm ▸ hz')
  obtain ⟨a,j,U,ha,hU,hTrim⟩ := trim_late_anchor B W v hParts.1
    (fun j hj => hParts.2 (indexed_node B j hj))
    keep hNn hUniqueChild x hxN
  have ha' := (mem_indexedForest_labels B a).2 ⟨j,ha⟩
  exact ⟨W,indexedForest B,a,U,hW,hxN,hyN,hSepN,ha',hPL a (hFill a ha'),hU,hW.symm ▸ hTrim⟩

private theorem namedPairMeasurable {O : Type} (D : Trial) (S : Spine (Name O))
    (A : Multiset (Name O)) (q : Level) (x y : Name O) :
    Measurable (fun z : AnchoredOutcome D S => centeredDrawOverlap D q
      (anchoredSpins D S A z x, anchoredSpins D S A z y)) :=
  (measurable_of_finite (centeredDrawOverlap D q)).comp
    ((anchoredSpins_measurable D S A x).prodMk (anchoredSpins_measurable D S A y))

private def restrictAssignment {X C : Type} {M N : Finset X} (h : M ⊆ N) (w : Assignment C N) :
    Assignment C M := fun u => w ⟨u.1,h u.2⟩

private theorem residualPayoffOutsideZero {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (p : Level) (P : CompactForest (Name O)) (hP : P.forward p)
    {x y : Name O} (hx : (forestShapeLabels (forestShapeOf P).1).count x = 1)
    (hy : (forestShapeLabels (forestShapeOf P).1).count y = 1) (hSep : separatedAtFork x y P)
    (M : Finset (Name O)) (F : Assignment (Configuration D.N) M → ℝ)
    (H : Spine.SideOutcome D.N S → ℝ) (hF : ∀ z, F (forkRead D M S p P z) = H z.2.1) :
    (∫ z, F (forkRead D M S p P z) * forkResidual D ht p P x y (z.1,z.2.2)
      ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) = 0 := by
  simp only [hF]
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let B := ∑ v, ‖H v‖
  have hb (v : Spine.SideOutcome D.N S) : ‖H v‖ ≤ B :=
    Finset.single_le_sum (fun u _ => norm_nonneg (H u)) (Finset.mem_univ v)
  exact S.forkResidual_known_integral_zero D ht p P hP x y hSep hx hy (fun z => H z.2)
    ((measurable_of_finite H).comp measurable_snd) (fun z => hb z.2)

private theorem evalRetimed {p : Level} (σ : Times) (q : Level) (u v : ClockLevel)
    (hp : σ u = p) (hne : u ≠ v) :
    Function.update σ v q u = p := (Function.update_of_ne hne q σ).trans hp

private theorem integrateSlotsBoundOn {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {s : List ClockLevel} {F : Times → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (K : Times → Prop) (hK : ∀ τ, K τ → ∀ u ∈ s, ∀ q, K (Function.update τ u q))
    (h : ∀ τ, K τ → ‖F τ‖ ≤ B) (σ : Times) (hσ : K σ) :
    ‖integrateSlots ν F s σ‖ ≤ B := by
  induction s generalizing σ with
  | nil => exact h σ hσ
  | cons u s ih =>
    change ‖∫ q, integrateSlots ν F s (Function.update σ u q) ∂ν‖ ≤ B
    refine (norm_integral_le_of_norm_le_const (.of_forall fun q => ih ?_ _ ?_)).trans ?_
    · exact fun τ hτ r hr => hK τ hτ r (List.mem_cons_of_mem _ hr)
    · exact hK σ hσ u List.mem_cons_self q
    · exact (mul_le_mul_of_nonneg_left hν hB).trans_eq (mul_one _)

private theorem integrateSlotBoundOn {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {s : List ClockLevel} (hs : s.Nodup) {v : ClockLevel} (hv : v ∈ s)
    {F : Times → ℝ} (hF : Regular F) {B : ℝ} (hB : 0 ≤ B)
    (K : Times → Prop) (hK : ∀ τ, K τ → ∀ u ∈ s, ∀ q, K (Function.update τ u q))
    (h : ∀ τ, K τ → |∫ q, F (Function.update τ v q) ∂ν| ≤ B) (σ : Times) (hσ : K σ) :
    |integrateSlots ν F s σ| ≤ B := by
  have hSub : [v] ⊆ s := fun _ hz => (List.mem_singleton.mp hz).symm ▸ hv
  obtain ⟨l, hl⟩ := slots_perm hs (List.nodup_singleton v) hSub
  rw [integrateSlots_perm hF hl hs, integrateSlots_append, ← Real.norm_eq_abs]
  exact integrateSlotsBoundOn hν hB K
    (fun τ hτ u hu => hK τ hτ u (hl.mem_iff.mpr (List.mem_append_left _ hu)))
    (fun τ hτ => by simpa only [integrateSlots, Real.norm_eq_abs] using h τ hτ) σ hσ

private theorem splitGate_one {O : Type} (r : Level) (i j : ℕ) (T : CompactTree (Name O))
    (h : clockGateProduct (hardClockGate r) (mixedSplitGates i j) T ≠ 0) :
    (¬T.shareLeaf (mark j false) (mark j true)) ∧ T.sharedLevel (mark j false) (mark j true) = r ∧
      (¬T.shareLeaf (mark i false) (mark i true) → T.sharedLevel (mark i false) (mark i true) ≠ r) := by
  unfold clockGateProduct mixedSplitGates at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_ne_zero_iff] at h
  refine ⟨?_,?_,?_⟩
  · intro h₀
    exact h.2 (by simp [clockGateFactor, h₀])
  · by_contra h₀
    exact h.2 (by simp [clockGateFactor, hardClockGate, h₀])
  · intro hs he
    exact h.1 (by simp [clockGateFactor, hardClockGate, hs, he])

private def afterCharge {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G V : (O → Configuration D.N) → ℝ) (p : Level) (a b : O) (i j : ℕ) (I : Finset ℕ)
    (M : Finset (Name O)) (T : CompactTree (Name O)) : ℝ :=
  if p < T.sharedLevel (mark i false) (mark i true) then
    mixedRowCharge D ht V a b i j I T - mixedProjectedCharge D ht G p a b i j M T else 0

private theorem afterChargeAdmissible {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (hc : WeakClock D) (G V : (O → Configuration D.N) → ℝ) (p : Level)
    (a b : O) (i j : ℕ) (I : Finset ℕ) (M : Finset (Name O)) :
    Admissible (afterCharge D ht G V p a b i j I M) := by
  let C := ∑ z, ‖G z‖
  let B := ∑ z, ‖V z‖
  have hC (z) : ‖G z‖ ≤ C := Finset.single_le_sum (fun y _ => norm_nonneg (G y)) (Finset.mem_univ z)
  have hB (z) : ‖V z‖ ≤ B := Finset.single_le_sum (fun y _ => norm_nonneg (V y)) (Finset.mem_univ z)
  have hRow := mixedRowCharge_admissible D hc ht V a b i j I (by unfold B; positivity) hB
  have hProj := mixedProjectedCharge_admissible D hc ht G p a b i j M (by unfold C; positivity) hC
  obtain ⟨A,hA,hRA⟩ := hRow.bdd
  obtain ⟨P,hP,hPP⟩ := hProj.bdd
  refine ⟨fun S => ?_, ⟨A+P, add_nonneg hA hP, fun T => ?_⟩⟩
  · let _ := clockBorel S
    exact Measurable.ite (measurableSet_lt measurable_const
      (continuous_sharedLevel (mark i false) (mark i true) S).measurable)
        ((hRow.meas S).sub (hProj.meas S)) measurable_const
  · unfold afterCharge
    split_ifs
    · exact (norm_sub_le _ _).trans (add_le_add (hRA T) (hPP T))
    · simpa only [norm_zero] using add_nonneg hA hP

private theorem splitGeometry {X : Type} (S : Spine X) (P : CompactForest X) (p : Level)
    (x y : X) (hn : (S.plug (.fork p P)).labels.Nodup)
    (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P) (h : separatedAtFork x y P) :
    (¬(S.plug (.fork p P)).shareLeaf x y) ∧ (S.plug (.fork p P)).sharedLevel x y = p := by
  have hO := S.omitsOutside_of_plug_nodup (.fork p P) hn hy
  rw [S.shareLeaf_plug (.fork p P) x y hO, S.sharedLevel_plug (.fork p P) x y hx hy hO]
  refine ⟨?_, CompactForest.noSameChild_level P p x y ((separatedAtFork_iff ..).mp h)⟩
  change ¬shareLeafForest x y P
  clear hn hx hy hO S p
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => exact not_false
  | cons T P _ ih =>
    intro hs
    rcases hs with hs|hs
    · exact h.1 (shareLeaf_mem_labels x y T hs)
    · exact ih h.2 hs

private theorem afterCharge_sameLeaf {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G V : (O → Configuration D.N) → ℝ) (p : Level) (a b : O) (i j : ℕ) (I : Finset ℕ)
    (M : Finset (Name O)) (T : CompactTree (Name O)) (ho : T.forward 0)
    (hi : i ∈ I) (hS : T.shareLeaf (mark i false) (mark i true)) :
    afterCharge D ht G V p a b i j I M T = 0 := by
  have hRow : clippedProductMoment D ht D.profile.val V I T = 0 := by
    rw [clippedProductMoment_eq D ht V I T ho, productMoment, CompactTree.namedEval]
    have hTest (w : Name O → Configuration D.N) : (∏ k ∈ I, markedFluctuation D k T w) = 0 :=
      Finset.prod_eq_zero hi (by simp only [markedFluctuation, hS, ite_true])
    simp_rw [hTest, mul_zero, integral_zero]
  have hProj : mixedProjectedMoment D ht G p a i M T = 0 := by
    unfold mixedProjectedMoment clippedAnchorNamed mixedProjectedTest
    simp only [markedFluctuation, hS, ite_true, mul_zero, zero_mul, Finset.sum_const_zero, ite_self]
  simp only [afterCharge, mixedRowCharge, mixedProjectedCharge, hRow, hProj, mul_zero, sub_zero, ite_self]

set_option maxHeartbeats 1000000 in
private theorem pricedLaterRoute {O : Type} (D : Trial) (ht : 0 < D.ρ) (hD : 2 ≤ D.N)
    {p : Level} {L : ℝ} (hpath : ShortLaterPath D p L)
    (S : Spine (Name O)) (P : CompactForest (Name O)) (u : ClockLevel)
    (T : CompactTree (Name O)) (hT : T = S.plug (.fork u P)) (hn : T.labels.Nodup)
    (a b x y : Name O)
    (ha : a ∈ forestLabels P) (hb : b ∈ forestLabels P) (hpSep : separatedAtFork a b P)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hxSep : ¬ T.shareLeaf x y)
    (v : ClockLevel) (hv : T.sharedLevel x y = v) (hvUnique : T.windowForks {v} = v ::ₘ 0)
    (σ : Times) (hp : σ u = p) (hvu : u ≠ v)
    (M N : Finset (Name O)) (hMN : M ⊆ N) (hN : ∀ z ∈ N, z ∈ T.labels)
    (hMa : a ∈ M) (hMb : b ∈ M) (hNx : x ∈ N) (hNy : y ∈ N)
    (hKeep : ∀ z ∈ forestLabels P, z ∈ M → z = a ∨ z = b)
    (G : Assignment (Configuration D.N) M → ℝ) (E : ℝ)
    {g F : Level → ℝ} (hg : Measurable g) (hgB : ∀ q, |g q| ≤ 1) (hF : Measurable F)
    (hZero : ∀ q ∈ Ioi p, g q = 0 → F q = 0)
    (hData : ∀ q ∈ Ioi p, g q ≠ 0 →
      let τ := Function.update σ v q
      let Tq := T.retimeClocks τ
      let S₁ := S.retimeClocks τ
      let P₁ := P.retimeClocks τ
      let Y (w : Assignment (Configuration D.N) N) := G (restrictAssignment hMN w) * namedPair D q x y w
      Tq.forward 0 ∧
      (∃ H : Spine.SideOutcome D.N S₁ → ℝ,
        (∀ z, G (forkRead D M S₁ p P₁ z) = H z.2.1) ∧
        (∫ ω, (∫ z, (H z)^2 ∂S₁.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D) ≤ E) ∧
      F q = g q * ∫ z, Y (forkRead D N S₁ p P₁ z) * forkResidual D ht p P₁ a b (z.1,z.2.2)
        ∂S₁.forkLaw (trialCompleted D ht) D.profile.val D.s p P₁) :
    |∫ q in Ioi p, F q ∂freeMeasure D| ≤ Real.sqrt E *
      (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) := by
  have hB : 0 ≤ Real.sqrt E * (Real.sqrt L +
      ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => Real.sqrt_nonneg _))
  suffices aux :
      (∀ q ∈ Ioi p, F q = 0) ∨
      |∫ q in Ioi p, F q ∂freeMeasure D| ≤ Real.sqrt E *
        (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) by
    rcases aux with h | h
    · rw [setIntegral_eq_zero_of_forall_eq_zero h, abs_zero]
      exact hB
    · exact h
  by_cases hSome : ∃ q ∈ Ioi p, g q ≠ 0
  swap
  · exact Or.inl fun q hq => hZero q hq (not_ne_iff.mp fun h => hSome ⟨q,hq,h⟩)
  obtain ⟨q₀,hq₀,hg₀⟩ := hSome
  have hRet (q : Level) : (T.retimeClocks (Function.update σ v q)) =
      (S.retimeClocks (Function.update σ v q)).plug (.fork p (P.retimeClocks (Function.update σ v q))) := by
    rw [hT, Spine.retime_plug, CompactTree.retimeClocks, evalRetimed σ q u v hp hvu]
  have hCount (τ : Times) (z : Name O) (hz : z ∈ N) :
      (T.retimeClocks τ).labels.count z = 1 := by
    rw [CompactTree.retime_labels]
    exact Multiset.count_eq_one_of_mem hn (hN z hz)
  have hLoc := latePairLocated S P u v x y (Function.update σ v q₀)
    (by rw [evalRetimed σ q₀ u v hp hvu,Function.update_self]; exact hq₀)
    (hT ▸ (hData q₀ hq₀ hg₀).1) (hT ▸ hn) (hT ▸ hx) (hT ▸ hy) (hT ▸ hv)
  rcases hLoc with hOut | ⟨C,hC,hxC,hyC⟩
  · refine Or.inl fun q hq => ?_
    by_cases hG : g q = 0
    · exact hZero q hq hG
    let τ := Function.update σ v q
    let S₁ := S.retimeClocks τ
    let P₁ := P.retimeClocks τ
    let Z (w : Assignment (Configuration D.N) N) := G (restrictAssignment hMN w) * namedPair D q x y w
    obtain ⟨ho,⟨H,hH,_⟩,he⟩ := hData q hq hG
    have hc := (S₁.clockOrdered_plug 0 (.fork p P₁)).mp (hRet q ▸ ho)
    have hae : a ∈ forestLabels P₁ := by simpa only [P₁, CompactForest.retime_labels] using ha
    have hbe : b ∈ forestLabels P₁ := by simpa only [P₁, CompactForest.retime_labels] using hb
    have hCount' (z : Name O) (hz : z ∈ N) (hzp : z ∈ forestLabels P₁) :
        (forestShapeLabels (forestShapeOf P₁).1).count z = 1 := by
      have hh := hCount τ z hz
      rw [hRet q, Spine.plug_labels, CompactTree.labels, Multiset.count_add] at hh
      change S₁.labels.count z + (forestLabels P₁).count z = 1 at hh
      have hpos := Multiset.count_pos.mpr hzp
      rw [← labels_realizeForest _ (forestShapeOf P₁).2, realize_forestShapeOf]
      omega
    let J (z : Spine.SideOutcome D.N S₁) :=
      H z * centeredDrawOverlap D q (S₁.readSide z x, S₁.readSide z y)
    have hJ (z : Spine.ForkSample D.N S₁ P₁) : Z (forkRead D N S₁ p P₁ z) = J z.2.1 := by
      change G (forkRead D M S₁ p P₁ z) * _ = _
      rw [hH]
      have hRead (w : Name O) (hw : w ∈ N) (hws : w ∈ S.labels) :=
        S₁.readFork_side p P₁ N w hw (by simpa only [S₁, Spine.retime_labels] using hws) (hRet q ▸ hCount τ w hw) z
      unfold J namedPair forkRead
      rw [hRead x hNx hOut.1, hRead y hNy hOut.2]
    rw [he, residualPayoffOutsideZero D ht S₁ p P₁ hc.2.2.2
      (hCount' a (hMN hMa) hae) (hCount' b (hMN hMb) hbe)
      (separatedAtFork_retime τ a b P hpSep) N Z J hJ, mul_zero]
  · obtain ⟨S₂,P₂,c,U,hT₂,hx₂,hy₂,hSep₂,hc₂,hcp,hU,hTrim⟩ :=
      laterAnchorChoice S P u v hC hxC hyC T hT hn hxSep hv hvUnique hpSep (· ∈ M) hKeep
    refine Or.inr (prunedSectionBound D hD ht hpath hn c ?_ M
      (fun z hz => hN z (hMN hz)) (fun z => z ∈ M ∨ z = c) (.inr rfl) (fun _ hz => .inl hz)
      hTrim σ v hU G a b E hg hgB hF hZero ?_)
    · exact hT₂.symm ▸ S₂.mem_plug (.fork v P₂) hc₂
    intro q hq hgq Tq
    let τ := Function.update σ v q
    let S₁ := S.retimeClocks τ
    let P₁ := P.retimeClocks τ
    obtain ⟨ho,⟨H,hH,hE⟩,he⟩ := hData q hq hgq
    have hTn : Tq.labels.Nodup := (CompactTree.retime_labels _ _).symm ▸ hn
    have hC' : c ∈ Tq.labels := (CompactTree.retime_labels _ _).symm ▸
      (hT₂.symm ▸ S₂.mem_plug (.fork v P₂) hc₂)
    have hCp : c ∈ forestLabels P₁ := by simpa only [P₁, CompactForest.retime_labels] using hcp
    have hT₂' : Tq = (S₂.retimeClocks τ).plug (.fork q (P₂.retimeClocks τ)) := by
      change T.retimeClocks τ = _
      rw [hT₂, Spine.retime_plug, CompactTree.retimeClocks, show τ v = q from Function.update_self ..]
    refine ⟨ho, fun Q A hQ => ?_⟩
    obtain ⟨K,hK,hEq,_,_⟩ := Tq.focus_of_nodup c hTn hC'
    have hKA : K = ⟨Q,A⟩ := Option.some.inj (hK.symm.trans hQ)
    subst K
    let X (z : AnchoredOutcome D Q) := centeredDrawOverlap D q
      (anchoredSpins D Q A z x, anchoredSpins D Q A z y)
    let J (w : Assignment (Configuration D.N) N) := G (restrictAssignment hMN w) * namedPair D q x y w
    have hP₁ := separatedAtFork_retime τ a b P hpSep
    have hae : a ∈ forestLabels P₁ := by simpa only [P₁, CompactForest.retime_labels] using ha
    have hbe : b ∈ forestLabels P₁ := by simpa only [P₁, CompactForest.retime_labels] using hb
    refine ⟨(anchoredResidualSquare D ht S₁ p P₁ Tq (hRet q) ho hTn c hCp M
      (fun z hz => hCount τ z (hMN hz)) hQ hEq a b hMa hMb hae hbe hP₁ G H hH).le.trans hE,
      X, namedPairMeasurable D Q A q x y, (fun z => centeredDrawOverlap_bound D q _), ?_, ?_⟩
    · exact (anchoredLaterSquare D ht (S₂.retimeClocks τ) q (P₂.retimeClocks τ) Tq hT₂' ho hTn c
        (by simpa only [CompactForest.retime_labels] using hc₂) hQ hEq x y
        (by simpa only [CompactForest.retime_labels] using hx₂)
        (by simpa only [CompactForest.retime_labels] using hy₂)
        (separatedAtFork_retime τ x y P₂ hSep₂)).le
    · rw [he, ← residualPayoffAtFork D ht S₁ p P₁ Tq (hRet q) ho hTn c hCp N
        (hCount τ) hQ hEq a b (hMN hMa) (hMN hMb) hae hbe J]
      congr 1
      refine integral_congr_ae (.of_forall fun z => ?_)
      have hRead (w : Name O) (hw : w ∈ N) :
          readAssignment (anchorRead D N Q A z) w = anchoredSpins D Q A z w := read_mem _ hw
      have hRead' (w : Name O) (hw : w ∈ M) :
          readAssignment (anchorRead D M Q A z) w = anchoredSpins D Q A z w := read_mem _ hw
      change (G (anchorRead D M Q A z) * namedPair D q x y (anchorRead D N Q A z)) * _ = _
      unfold residualWeight namedPair X
      simp only [hRead x hNx, hRead y hNy, hRead a (hMN hMa), hRead b (hMN hMb), hRead' a hMa, hRead' b hMb]
      ring

set_option maxHeartbeats 1000000 in
private theorem afterPanelPrice {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D)
    (hN : 2 ≤ D.N) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {p : Level} {L : ℝ} (hPath : ShortLaterPath D p L)
    (H V : (O → Configuration D.N) → ℝ) (A : Finset O)
    (hH : ∀ f g, (∀ o ∈ A, f o = g o) → H f = H g)
    (a b : O) (i j : ℕ) (I : Finset ℕ) (hi : i ∈ I) (M : Finset (Name O))
    (T₀ : CompactTree (Name O)) (xs : List (Name O × ClockLevel)) (R : Route (Name O))
    (hR : R ∈ routes 0 xs T₀) (hUnused : Unused 0 T₀ xs) (hSlots : xs.length = 4)
    (hTop : 1 ∉ xs.map Prod.snd) (σ : Times) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hBase : (T₀.retimeClocks σ).forward 0) (r u : ClockLevel)
    (hu : u ∈ T₀.forkNodes) (hp : σ u = p)
    (hOld : ∀ q ∈ T₀.forkNodes, q ≠ r → σ q ≤ p)
    (hg₀ : clockGateProduct (hardClockGate r) (mixedSplitGates i j) R.tree ≠ 0)
    (hn : R.tree.labels.Nodup) (hᵢ : ∀ e, mark i e ∈ R.tree.labels)
    (hM : ∀ o ∈ M, o ∈ R.tree.labels) (hAM : ∀ o ∈ A, Sum.inl o ∈ M) (hiM : ∀ e, mark i e ∈ M)
    (S : Spine (Name O)) (P : CompactForest (Name O)) (hT : R.tree = S.plug (.fork u P))
    (x y : Name O) (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P)
    (hSep : separatedAtFork x y P) (ha : Sum.inl a ∈ forestLabels P)
    (hA : ∀ o ∈ A, Sum.inl o ∈ S.labels)
    (E : ℝ)
    (hEnergy : ∀ τ, (∀ q ∈ T₀.forkNodes, τ q = σ q) → (S.retimeClocks τ).sideOrdered →
      (∫ ω, rawPrefixRead D (S.retimeClocks τ) (fun w => (H w)^2) ω *
        Energy.drawThermal D p ω ∂Path.law D) ≤ E)
    (hTests : ∀ (T : CompactTree (Name O)) (q : Level),
      ¬T.shareLeaf (mark i false) (mark i true) → T.sharedLevel (mark i false) (mark i true) = q →
      ¬T.shareLeaf x y → T.sharedLevel x y = p →
      ∀ w, V (old w) * (∏ k ∈ I, markedFluctuation D k T w) =
        (H (old w) * centeredDrawOverlap D q (w (mark i false), w (mark i true))) *
          centeredDrawOverlap D p (w x,w y)) :
    |integrateSlots (freeMeasure D)
      (R.panel (.ofFree D.s (freeMeasure D)) (afterCharge D ht H V p a b i j I M)) R.freeSlots σ| ≤
      (6 * ((T₀.size:ℝ)+10)^4) * (Real.sqrt E *
        (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D)) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let C := 6 * ((T₀.size:ℝ)+10)^4
  let B := Real.sqrt E * (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂ν)
  let F := R.panel w (afterCharge D ht H V p a b i j I M)
  let K (τ : Times) := τ 0 = 0 ∧ τ 1 = 1 ∧ ∀ q ∈ T₀.forkNodes, τ q = σ q
  have hKσ : K σ := ⟨hσ0,hσ1,fun _ _ => rfl⟩
  have hK (τ : Times) (h : K τ) (v : Level) (hv : v ∈ R.freeSlots) (q : Level) :
      K (Function.update τ v q) := by
    have hN := (freeSlots_sub hR).subset hv
    obtain ⟨z,hz,hzv⟩ := List.mem_map.mp hN
    have hu₀ := hUnused.2 z hz
    have h0 : 0 ≠ v := fun e => hu₀.1 (hzv.trans e.symm)
    have h1 : 1 ≠ v := fun e => hTop (e ▸ hN)
    exact ⟨(Function.update_of_ne h0 _ _).trans h.1, (Function.update_of_ne h1 _ _).trans h.2.1,
      fun r hr => (Function.update_of_ne (fun e => hu₀.2 ((hzv.trans e.symm).symm ▸ hr)) _ _).trans (h.2.2 _ hr)⟩
  have hF : Regular F := by
    have hw := freeWeightsBound D
    have hwc := ofFree_continuous D.s hAtom
    have h := afterChargeAdmissible D ht hc H V p a b i j I M
    obtain ⟨A,hA,hB⟩ := h.bdd
    exact R.regular_panel hw hwc.1.measurable hwc.2.measurable h.scalar_treeMeasurable hA hB hR
  have hAllowed (τ : Times) (hτ : K τ) (hA : R.allowed τ) : (R.tree.retimeClocks τ).forward 0 := by
    have hEq : T₀.retimeClocks τ = T₀.retimeClocks σ := T₀.retime_congr_forkNodes τ σ hτ.2.2
    have hp' : (T₀.retimeClocks τ).forward (τ 0) := by rw [hτ.1,hEq]; exact hBase
    have hh := forward_route τ 0 xs T₀ R hR hA hp'
    rwa [hτ.1] at hh
  have hCp : 0 < C := by unfold C; positivity
  have hBp : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => Real.sqrt_nonneg _))
  have hm (τ : Times) : ‖R.factor w τ‖ ≤ ((T₀.size : ℝ)+10)^4 := by
    rw [R.factor_eq]
    split_ifs
    · refine (route_coeff_bound (freeWeightsBound D) hR τ).trans ?_
      rw [hSlots]
      norm_num [Nat.cast_add]
      ring_nf
      exact le_rfl
    · exact (norm_zero.trans_le (by positivity))
  have hZeroPay (hZ : ∀ τ, K τ → F τ = 0) : |integrateSlots ν F R.freeSlots σ| ≤ C*B := by
    rw [← Real.norm_eq_abs]
    apply (integrateSlotsBoundOn (freeWeightsBound D).free (B := 0) le_rfl K hK ?_ σ hKσ).trans
      (mul_nonneg hCp.le hBp)
    exact fun τ hτ => by rw [hZ τ hτ, norm_zero]
  change |integrateSlots ν F R.freeSlots σ| ≤ C*B
  by_cases hSame : R.tree.shareLeaf (mark i false) (mark i true)
  · refine hZeroPay fun τ hτ => ?_
    unfold F Route.panel
    by_cases hA : R.allowed τ
    · rw [afterCharge_sameLeaf D ht H V p a b i j I M _ (hAllowed τ hτ hA) hi
        ((CompactTree.retime_shareLeaf _ _ _ _).2 hSame), mul_zero]
    · rw [R.factor_eq, ite_eq_right hA, zero_mul]
  let v := R.tree.sharedLevel (mark i false) (mark i true)
  have hv₁ : v ∈ R.tree.forkNodes := sharedLevel_mem hn (hᵢ false) (hᵢ true) hSame
  have hvr : v ≠ r := (splitGate_one r i j R.tree hg₀).2.2 hSame
  rcases (route_has_slot hR v).1 hv₁ with hv | hv
  swap
  · apply hZeroPay
    intro τ hτ
    have hle : ¬p < (R.tree.retimeClocks τ).sharedLevel (mark i false) (mark i true) := by
      rw [CompactTree.retime_sharedLevel τ hτ.2.1]
      change ¬p < τ v
      rw [hτ.2.2 v hv]
      exact (hOld v hv hvr).not_gt
    simp only [F, Route.panel, afterCharge, ite_eq_right hle, mul_zero]
  have hnuv : u ≠ v := by
    intro h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hv)
    exact (hUnused.2 z hz).2 ((he.trans h.symm).symm ▸ hu)
  apply integrateSlotBoundOn (freeWeightsBound D).free (freeSlots_unique hUnused hR) hv hF
    (mul_nonneg hCp.le hBp) K hK _ σ hKσ
  intro γ hγ
  let τ (q : Level) := Function.update γ v q
  let F₁ (q : Level) := F (τ q) / C
  let d (q : Level) := R.factor w (τ q) / C
  let g (q : Level) := d q * projectedScalarFactor D a b i j (R.tree.retimeClocks (τ q))
  have hτ (q : Level) : K (τ q) := hK γ hγ v hv q
  have hAfter (q : Level) : (R.tree.retimeClocks (τ q)).sharedLevel (mark i false) (mark i true) = q := by
    rw [CompactTree.retime_sharedLevel _ (hτ q).2.1]
    exact Function.update_self v q γ
  have hMeas : Measurable τ := measurable_update γ (a := v)
  have hgm : Measurable g := by
    have hW := ofFree_continuous D.s hAtom
    have hFac : Measurable (R.factor w) := by
      unfold Route.factor
      induction R.draws with
      | nil => exact measurable_const
      | cons u l ih => simpa only [List.map_cons, List.prod_cons, Pi.mul_def] using
          (u.measurable_gate (w := w) hW.1.measurable hW.2.measurable).mul ih
    have hSc : TreeTestMeasurable (fun _ : Unit => projectedScalarFactor D a b i j) := fun U => by
      let _ := clockBorel U
      exact (projectedScalarFactor_cont D hc a b i j U).measurable.comp measurable_snd
    exact ((hFac.comp hMeas).div_const C).mul ((times_eval _ hSc R.tree).comp hMeas)
  have hgb (q : Level) : |g q| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    change ‖(R.factor w (τ q) / C) * projectedScalarFactor D a b i j (R.tree.retimeClocks (τ q))‖ ≤ 1
    rw [norm_mul, norm_div, Real.norm_of_nonneg hCp.le, div_mul_eq_mul_div, div_le_iff₀ hCp, one_mul]
    exact (mul_le_mul (hm _) (projectedScalarFactor_bound D a b i j _) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hc₀ (q : Level) (hq : q ∈ Ioi p) (hgq : g q = 0) : F₁ q = 0 := by
    have hEq : F₁ q = g q * (clippedProductMoment D ht D.profile.val V I (R.tree.retimeClocks (τ q)) -
        mixedProjectedMoment D ht H p a i M (R.tree.retimeClocks (τ q))) := by
      simp only [F₁,F,Route.panel,afterCharge,hAfter q,ite_eq_left (show p<q from hq),
        mixedRowCharge,mixedProjectedCharge,g,d]
      ring
    rw [hEq,hgq,zero_mul]
  let M₀ : Finset (Name O) := A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {x,y}
  let M₁ : Finset (Name O) := M₀ ∪ {mark i false,mark i true}
  have h01 : M₀ ⊆ M₁ := Finset.subset_union_left
  have hA₀ (o : O) (ho : o ∈ A) : Sum.inl o ∈ M₀ := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨o,ho,rfl⟩)
  have hx₀ : x ∈ M₀ := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hy₀ : y ∈ M₀ := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hi₁ (e : Bool) : mark i e ∈ M₁ := by cases e <;> simp [M₁]
  have hBounds (z : Name O) (hz : z ∈ M₁) : z ∈ R.tree.labels := by
    rcases Finset.mem_union.mp hz with h₀ | h₁
    · rcases Finset.mem_union.mp h₀ with h | h
      · obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp h
        rw [hT,Spine.plug_labels]
        exact Multiset.mem_add.mpr (.inl (hA o ho))
      · rw [hT]
        exact S.mem_plug (.fork u P) ((Finset.mem_insert.mp h).elim (fun e => e.symm ▸ hx)
          (fun he => (Finset.mem_singleton.mp he).symm ▸ hy))
    · exact (Finset.mem_insert.mp h₁).elim (fun e => e.symm ▸ hᵢ false)
        (fun he => (Finset.mem_singleton.mp he).symm ▸ hᵢ true)
  have hKeep (z : Name O) (hz : z ∈ forestLabels P) (hm₀ : z ∈ M₀) : z = x ∨ z = y := by
    rcases Finset.mem_union.mp hm₀ with he | he
    · obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp he
      have ht' := hn
      rw [hT,Spine.plug_labels] at ht'
      exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp ht').2.2 (hA o ho) hz).elim
    · simpa using he
  let G (z : Assignment (Configuration D.N) M₀) := H (old (readAssignment z))
  have hF₁ : Measurable F₁ := (hF.meas.comp hMeas).div_const C
  have hPrice := pricedLaterRoute D ht hN hPath S P u R.tree hT hn x y (mark i false) (mark i true)
    hx hy hSep (hᵢ false) (hᵢ true) hSame v rfl (after_slots_unique 0 T₀ xs R hUnused hR v hv) γ
    ((hγ.2.2 u hu).trans hp) hnuv M₀ M₁ h01 hBounds hx₀ hy₀ (hi₁ false) (hi₁ true)
    hKeep G E (F := F₁) hgm hgb hF₁ hc₀
  have hPaid := hPrice (by
    intro q hq hgq
    let η := τ q
    let U := R.tree.retimeClocks η
    let S' := S.retimeClocks η
    let P' := P.retimeClocks η
    have hA' : R.allowed η := by
      by_contra h
      apply hgq
      simp only [g,d,R.factor_eq,ite_eq_right h,zero_div,zero_mul,η]
    have ho : U.forward 0 := hAllowed η (hτ q) hA'
    have hU : U = S'.plug (.fork p P') := by
      dsimp only [U]
      have he : η u = p := ((hτ q).2.2 _ hu).trans hp
      rw [hT,Spine.retime_plug,CompactTree.retimeClocks,he]
    have hUn : U.labels.Nodup := (CompactTree.retime_labels _ _).symm ▸ hn
    have hCount (z : Name O) (hz : z ∈ M₁) : U.labels.count z = 1 :=
      Multiset.count_eq_one_of_mem hUn ((CompactTree.retime_labels _ _).symm ▸ hBounds z hz)
    have hxo : x ∈ forestLabels P' := by simpa only [P',CompactForest.retime_labels] using hx
    have hyo : y ∈ forestLabels P' := by simpa only [P',CompactForest.retime_labels] using hy
    have hao : Sum.inl a ∈ forestLabels P' := by simpa only [P',CompactForest.retime_labels] using ha
    have hPgeom : ¬U.shareLeaf x y ∧ U.sharedLevel x y = p := hU.symm ▸
      splitGeometry S' P' p x y (hU ▸ hUn) hxo hyo (separatedAtFork_retime η x y P hSep)
    have hIs : ¬U.shareLeaf (mark i false) (mark i true) := fun h =>
      hSame ((CompactTree.retime_shareLeaf _ _ _ _).mp h)
    obtain ⟨Q,hFocus,hEq,hQa,_⟩ := U.focus_of_nodup (.inl a) hUn (hU.symm ▸ S'.mem_plug (.fork p P') hao)
    let Gside (z : Spine.SideOutcome D.N S') := H (fun o => S'.readSide z (.inl o))
    have hAgree (z : Spine.ForkSample D.N S' P') : G (forkRead D M₀ S' p P' z) = Gside z.2.1 := by
      apply hH
      intro o ho
      exact S'.readFork_side p P' M₀ (.inl o) (hA₀ o ho)
        (by simpa only [S',Spine.retime_labels] using hA o ho) (hU ▸ hCount _ (h01 (hA₀ o ho))) z
    refine ⟨ho,⟨Gside,hAgree,hEnergy η (hτ q).2.2 ((S'.clockOrdered_plug 0 (.fork p P')).mp (hU ▸ ho)).2.1⟩,?_⟩
    have he := mixedDifferenceAtAnchor D ht H V A hH p q a b i j I x y U Q.stem Q.terminal
      hEq ho hUn hQa hIs (hAfter q) M (fun z hz => (CompactTree.retime_labels _ _).symm ▸ hM z hz) hAM hiM
      M₁ (fun o ho => h01 (hA₀ o ho)) (h01 hx₀) (h01 hy₀) hi₁
      (hTests U q hIs (hAfter q) hPgeom.1 hPgeom.2)
    let J (z : Assignment (Configuration D.N) M₁) := G (restrictAssignment h01 z) * namedPair D q (mark i false) (mark i true) z
    have hm (z : Assignment (Configuration D.N) M₁) :
        H (old (readAssignment z)) = G (restrictAssignment h01 z) := by
      apply hH
      intro o ho
      change readAssignment z (.inl o) = readAssignment (restrictAssignment h01 z) (.inl o)
      rw [read_mem _ (h01 (hA₀ o ho)), read_mem _ (hA₀ o ho)]
      rfl
    simp_rw [hm] at he
    have hFq : F₁ q = R.factor w η * (mixedRowCharge D ht V a b i j I U - mixedProjectedCharge D ht H p a b i j M U) / C := by
      simp only [F₁, F, Route.panel, afterCharge, hAfter q, ite_eq_left (show p < q from hq), U, η]
    change F₁ q = g q * ∫ z, J (forkRead D M₁ S' p P' z) * forkResidual D ht p P' x y (z.1,z.2.2)
      ∂S'.forkLaw (trialCompleted D ht) D.profile.val D.s p P'
    rw [hFq, he, residualPayoffAtFork D ht S' p P' U hU ho hUn (.inl a) hao M₁ hCount hFocus hEq
      x y (h01 hx₀) (h01 hy₀) hxo hyo J]
    dsimp only [g,d,U,η,J]
    ring)
  have hFzero (q : Level) (hq : q ∉ Ioi p) : F₁ q = 0 := by
    simp only [F₁,F,Route.panel,afterCharge,hAfter q,ite_eq_right (show ¬p<q from hq),mul_zero,zero_div]
  have he : (∫ q in Ioi p,F₁ q ∂ν) = (∫ q, F (τ q) ∂ν)/C := by
    rw [← integral_indicator measurableSet_Ioi]
    have eq : (Ioi p).indicator F₁ = F₁ := funext fun q => by
      by_cases hq : q ∈ Ioi p <;> simp [hq,hFzero]
    rw [eq, integral_div]
  change |∫ q,F (τ q) ∂ν| ≤ C * B
  change |∫ q in Ioi p,F₁ q ∂ν| ≤ B at hPaid
  rw [he, abs_div, abs_of_nonneg hCp.le, div_le_iff₀ hCp] at hPaid
  exact hPaid.trans_eq (mul_comm _ _)

private theorem comb_plug_append {X : Type} (B C : Observations X) (T : CompactTree X) :
    (comb (B ++ C)).plug T = (comb B).plug ((comb C).plug T) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨p,x,y⟩ := z
    simp only [List.cons_append,comb,Spine.plug,ih]

private theorem comb_side_labels {X : Type} (B : Observations X) :
    (comb B).labels = (↑(B.flatMap fun z => [z.2.1,z.2.2]) : Multiset X) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,x,y⟩ := z
    simp [comb,Spine.labels,twig,forestLabels,labels,ih]

private theorem comb_excludes {X : Type} (B : Observations X) (p : Level) (h : p ∉ B.map Prod.fst) :
    (comb B).excludesClock p := by
  induction B with
  | nil => trivial
  | cons z B ih =>
    obtain ⟨q,x,y⟩ := z
    simp only [List.map_cons,List.mem_cons,not_or] at h
    exact ⟨h.1,by simp [twig,forestForkNodes,forkNodes],ih h.2,by simp [forestForkNodes]⟩

private theorem comb_window_single {X : Type} (B : Observations X) (u : Level) (P : CompactForest X)
    (hB : u ∉ B.map Prod.fst) (hP : u ∉ forestForkNodes P) :
    ((comb B).plug (.fork u P)).windowForks {u} = u ::ₘ 0 := by
  induction B with
  | nil =>
    change (.fork u P : CompactTree X).windowForks {u} = _
    have he : P.windowForks {u} = 0 := Placement.empty_window (fun q hq => (show q = u from hq).symm ▸ hP)
    rw [CompactTree.windowForks, ite_eq_left (Set.mem_singleton u), he]
  | cons z B ih =>
    obtain ⟨p,x,y⟩ := z
    simp only [List.map_cons,List.mem_cons,not_or] at hB
    change (.fork p (.cons (twig x) (.cons (twig y) (.cons ((comb B).plug (.fork u P)) .nil))) : CompactTree X).windowForks {u} = _
    simp only [CompactTree.windowForks,Set.mem_singleton_iff,Ne.symm hB.1,ite_false,
      CompactForest.windowForks,windowForks_twig,ih hB.2,zero_add,add_zero]

private theorem comb_forward {X : Type} (B : Observations X) (x y : X) (a p : Level)
    (h : (a :: B.map Prod.fst ++ [p]).Pairwise (· ≤ ·)) :
    (combTree x y p B).forward a := by
  induction B generalizing a with
  | nil =>
    rw [comb_empty]
    exact ⟨(List.pairwise_cons.mp h).1 p (by simp),trivial,trivial,trivial⟩
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    rw [List.map_cons,List.cons_append,List.pairwise_cons] at h
    rw [comb_cons]
    exact ⟨h.1 _ List.mem_cons_self,trivial,trivial,ih q h.2,trivial⟩

private theorem comb_trimSide {X : Type} (B : Observations X) (keep : X → Prop)
    (h : ∀ z ∈ (comb B).labels, keep z) : (comb B).trimSide keep = comb B := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨p,x,y⟩ := z
    simp only [comb_side_labels,List.flatMap_cons,List.cons_append,Multiset.mem_coe,List.mem_cons] at h
    have hx := h x (.inl rfl)
    have hy := h y (.inr (.inl rfl))
    have hB := ih (fun z hz => h z (.inr (.inr (Multiset.mem_coe.mp ((comb_side_labels B) ▸ hz)))))
    simp [comb,Spine.trimSide,CompactForest.trimKeep,CompactTree.trimKeep,twig,hx,hy,hB]

private theorem trim_side_identified {X : Type} (T : CompactTree X) (S W : Spine X)
    (p : Level) (P : CompactForest X) (a : X) (hT : T = S.plug (.fork p P))
    (hn : T.labels.Nodup) (ha : a ∈ forestLabels P) (keep : X → Prop)
    (hk : ∀ z ∈ forestLabels P, keep z ↔ z = a)
    (hTrim : T.trimKeep keep = some (W.plug (twig a))) : S.trimSide keep = W := by
  have hPn : (forestLabels P).Nodup := by
    rw [hT,Spine.plug_labels,CompactTree.labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  have he := S.trim_side_plug keep (.fork p P) (twig a)
    (trim_one_label (.fork p P) hPn a ha keep hk)
  rw [← hT,hTrim] at he
  have hEq := Option.some.inj he
  have hW : (W.plug (twig a)).labels.Nodup := by
    have h := T.trimKeep_labels keep
    rw [hTrim,Option.elim_some] at h
    exact h.symm ▸ hn.filter keep
  have hl : a ∈ (a ::ₘ (0 : Multiset X)) := Multiset.mem_cons_self _ _
  have h₁ := W.focus_plug a (a ::ₘ 0) hl (W.omitsOutside_of_plug_nodup (twig a) hW hl)
  have h₂ := (S.trimSide keep).focus_plug a (a ::ₘ 0) hl
    ((S.trimSide keep).omitsOutside_of_plug_nodup (twig a) (hEq ▸ hW) hl)
  change W.plug (.leaf (a ::ₘ 0)) = (S.trimSide keep).plug (.leaf (a ::ₘ 0)) at hEq
  rw [← hEq,h₁] at h₂
  exact congrArg LeafFocus.stem (Option.some.inj h₂).symm

private theorem separated_of_clock {X : Type} (S : Spine X) (P : CompactForest X) (p : Level)
    (hp : p < 1) (hS : S.excludesClock p) (hP : p ∉ forestForkNodes P)
    (x y : X) (hn : (S.plug (.fork p P)).labels.Nodup)
    (hx : x ∈ (S.plug (.fork p P)).labels) (hy : y ∈ (S.plug (.fork p P)).labels)
    (h : (S.plug (.fork p P)).sharedLevel x y = p) :
    x ∈ forestLabels P ∧ y ∈ forestLabels P ∧ separatedAtFork x y P := by
  have hBoth : x ∈ forestLabels P ∧ y ∈ forestLabels P := by
    by_cases he : S = .hole
    · subst S
      exact ⟨hx,hy⟩
    · by_contra hh
      exact (S.sharedLevel_ne_plug_of_absent p hp (.fork p P) x y hS hh he) h
  refine ⟨hBoth.1,hBoth.2,(separatedAtFork_iff ..).2 ?_⟩
  intro C hC hxy
  have hnP : (forestLabels P).Nodup := by
    rw [Spine.plug_labels,CompactTree.labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  have he := S.level_in_plug (.fork p P) hn hBoth.1 hBoth.2
  change (S.plug (.fork p P)).sharedLevel x y = sharedLevelForest x y p P at he
  rw [h,CompactForest.sameChild_level hnP p hC hxy.1 hxy.2] at he
  obtain ⟨L,R,hPC⟩ := P.locate_tree C hC
  apply CompactTree.sharedLevel_ne_noClock p hp x y C _ he.symm
  rw [hPC,CompactForest.forkNodes_append,forestForkNodes] at hP
  exact fun hh => hP (Finset.mem_union_right _ (Finset.mem_union_left _ hh))

private theorem separated_of_pair_trim {X : Type} (S : Spine X) (P : CompactForest X)
    (u : Level) (x y : X) (hS : S.excludesClock u) (hP : u ∉ forestForkNodes P)
    (hn : (forestLabels P).Nodup) (V : CompactTree X)
    (hTrim : (S.plug (.fork u P)).trimKeep (fun z => z = x ∨ z = y) = some V) (hV : u ∈ V.forkNodes) :
    separatedAtFork x y P := by
  apply (separatedAtFork_iff ..).2
  intro C hC hxy
  obtain ⟨k,B,rfl⟩ := P.exists_indexed
  have hContains : ∀ {k : ℕ} (B : Fin k → CompactTree X) (C : CompactTree X), C ∈ (indexedForest B).trees →
      ∃ j, B j = C := by
    intro k B C hC
    induction k with
    | zero => exact False.elim (List.not_mem_nil hC)
    | succ k ih =>
      change C ∈ B 0 :: (indexedForest fun j : Fin k => B j.succ).trees at hC
      rcases List.mem_cons.mp hC with he|hc
      · exact ⟨0,he.symm⟩
      · obtain ⟨j,hj⟩ := ih (fun j => B j.succ) hc
        exact ⟨j.succ,hj⟩
  obtain ⟨j,rfl⟩ := hContains B C hC
  let keep : X → Prop := fun z => z = x ∨ z = y
  obtain ⟨W,hW⟩ := Sites.keep_member keep x (.inl rfl) (B j) hxy.1
  have hCut : (indexedForest B).trimKeep keep = .cons W .nil := by
    apply indexedForest_trim_one B j keep W hW
    intro m hm z hz hz'
    rcases hz' with rfl|rfl
    · exact hm (Cubic.unique_child_index B hn hz hxy.1)
    · exact hm (Cubic.unique_child_index B hn hz hxy.2)
  have hOne : (.fork u (indexedForest B) : CompactTree X).trimKeep keep = some W := by
    rw [CompactTree.trimKeep, hCut]
  have hEq : V = (S.trimSide keep).plug W :=
    Option.some.inj (hTrim.symm.trans (S.trim_side_plug keep _ W hOne))
  have hW' : u ∉ W.forkNodes := fun hz => hP (indexed_node B j ((B j).trimKeep_forkNodes keep W hW hz))
  exact (S.trimSide keep).notMem_plug_forkNodes W (S.trimSide_excludesClock keep hS) hW' (hEq ▸ hV)

private theorem freeNames_disjoint {X : Type} (T : CompactTree X) (xs : List (X × ClockLevel))
    (hn : ((↑(xs.map Prod.fst) : Multiset X) + T.labels).Nodup) (z : X × ClockLevel) (hz : z ∈ xs) :
    z.1 ∉ T.labels :=
  Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2
    (Multiset.mem_coe.mpr (List.mem_map_of_mem hz))

set_option maxHeartbeats 1000000 in
private theorem combAfterRoute {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D)
    (hN : 2 ≤ D.N) (hAtom : ∀ q, freeMeasure D {q} = 0)
    (p : Level) (L : ℝ) (hPath : ShortLaterPath D p L)
    (H V : (O → Configuration D.N) → ℝ) (A : Finset O)
    (hH : ∀ f g, (∀ o ∈ A, f o = g o) → H f = H g)
    (a b : O) (i j : ℕ) (I : Finset ℕ) (hi : i ∈ I) (M : Finset (Name O))
    (B : Observations (Name O)) (P₀ : CompactForest (Name O)) (u r : ClockLevel)
    (T₀ : CompactTree (Name O)) (hT₀ : T₀ = (comb B).plug (.fork u P₀))
    (hS₀ : (comb B).excludesClock u) (hP₀ : u ∉ forestForkNodes P₀)
    (hu : u ∈ T₀.forkNodes) (hu' : T₀.windowForks {u} = u ::ₘ 0) (hu₁ : u < 1)
    (xs : List (Name O × ClockLevel)) (hUnused : Unused 0 T₀ xs) (hSlots : xs.length = 4)
    (hFresh : xs.map Prod.fst = marks i ++ marks j) (hTop : 1 ∉ xs.map Prod.snd)
    (hNames : ((↑(xs.map Prod.fst) : Multiset (Name O)) + T₀.labels).Nodup)
    (σ : Times) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1) (hBase : (T₀.retimeClocks σ).forward 0)
    (hp : σ u = p) (hOld : ∀ q ∈ T₀.forkNodes, q ≠ r → σ q ≤ p)
    (hFix : ∀ τ, (∀ q ∈ T₀.forkNodes, τ q = σ q) → (comb B).retimeClocks τ = comb B)
    (hAnc : Sum.inl a ∈ forestLabels P₀) (hA : ∀ o ∈ A, Sum.inl o ∈ (comb B).labels)
    (hAM : ∀ o ∈ A, Sum.inl o ∈ M) (hiM : ∀ e, mark i e ∈ M)
    (hM : ∀ z ∈ M, z ∈ ((↑(xs.map Prod.fst) : Multiset (Name O)) + T₀.labels))
    (x y : Name O)
    (hPair : (x = mark j false ∧ y = mark j true ∧ u = r) ∨
      (x ∈ forestLabels P₀ ∧ y ∈ forestLabels P₀ ∧
        T₀.trimKeep (fun z => z = x ∨ z = y) = some (scalarPairTree x y u)))
    (hTests : ∀ (T : CompactTree (Name O)) (q : Level),
      ¬T.shareLeaf (mark i false) (mark i true) → T.sharedLevel (mark i false) (mark i true) = q →
      ¬T.shareLeaf x y → T.sharedLevel x y = p →
      ∀ w, V (old w) * (∏ k ∈ I, markedFluctuation D k T w) =
        (H (old w) * centeredDrawOverlap D q (w (mark i false), w (mark i true))) *
          centeredDrawOverlap D p (w x,w y))
    (R : Route (Name O)) (hR : R ∈ routes 0 xs T₀) :
    |clockGateProduct (hardClockGate r) (mixedSplitGates i j) R.tree *
      integrateSlots (freeMeasure D)
        (R.panel (.ofFree D.s (freeMeasure D)) (afterCharge D ht H V p a b i j I M)) R.freeSlots σ| ≤
      (6 * ((T₀.size:ℝ)+10)^4) *
        (Real.sqrt (∫ ω, rawPrefixRead D (comb B) (fun w => (H w)^2) ω *
          Energy.drawThermal D p ω ∂Path.law D) *
            (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D)) := by
  by_cases hg : clockGateProduct (hardClockGate r) (mixedSplitGates i j) R.tree = 0
  · rw [hg,zero_mul,abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => Real.sqrt_nonneg _)))
  have hn : R.tree.labels.Nodup := (route_names hR).symm ▸ hNames
  have hn₀ := (Multiset.nodup_add.mp hNames).2.1
  obtain ⟨S,P,hT,_,_⟩ := R.tree.windowFork_unique_spine {u} u (untouched_slot hUnused hR hu hu')
  have hParts := single_fork_parts S P u (hT ▸ untouched_slot hUnused hR hu hu')
  have hSP : (forestLabels P).Nodup := by
    rw [hT,Spine.plug_labels,CompactTree.labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  have hOldSide (z : Name O) (hz : z ∈ (comb B).labels) : z ∈ S.labels ∧ z ∉ forestLabels P := by
    have he : z ∈ T₀.labels := by rw [hT₀,Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl hz)
    have ho : z ∉ forestLabels P₀ := by
      rw [hT₀,Spine.plug_labels,CompactTree.labels] at hn₀
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn₀).2.2 hz
    have h := route_below hUnused hR hNames hu he
      (hT₀.symm ▸ below_of_marked_fork u z False (comb B) P₀ hS₀ hP₀ (iff_false_intro ho))
    rw [hT] at h
    exact ⟨h.exterior S (hT ▸ ((route_names hR).symm ▸ Multiset.mem_add.mpr (.inr he))),
      (h.in_fork S).not.mpr not_false⟩
  have hInner (z : Name O) (hz : z ∈ forestLabels P₀) : z ∈ forestLabels P := by
    have he : z ∈ T₀.labels := hT₀.symm ▸ (comb B).mem_plug (.fork u P₀) hz
    have hh := route_below hUnused hR hNames hu he
      (hT₀.symm ▸ below_of_marked_fork u z True (comb B) P₀ hS₀ hP₀ (iff_true_intro hz))
    rw [hT] at hh
    exact (hh.in_fork S).mpr trivial
  let keep (z : Name O) := z ∈ (comb B).labels ∨ z = .inl a
  have hKeepBase : ∀ z ∈ forestLabels P₀, keep z ↔ z = .inl a := by
    intro z hz
    have hN₀ := hn₀
    rw [hT₀,Spine.plug_labels,CompactTree.labels] at hN₀
    exact or_iff_right (fun hh => Multiset.disjoint_left.mp (Multiset.nodup_add.mp hN₀).2.2 hh hz)
  have hKeepFresh : ∀ z ∈ xs, ¬ keep z.1 := by
    intro z hz hk
    apply freeNames_disjoint T₀ xs hNames z hz
    rw [hT₀,Spine.plug_labels]
    exact hk.elim (fun h => Multiset.mem_add.mpr (.inl h)) (fun h => h.symm ▸ Multiset.mem_add.mpr (.inr hAnc))
  have hTrim₀ : T₀.trimKeep keep = some ((comb B).plug (twig (.inl a))) := by
    have hN₀ := hn₀
    rw [hT₀,Spine.plug_labels,CompactTree.labels] at hN₀
    rw [hT₀,(comb B).trim_side_plug keep _ _ (trim_one_label (.fork u P₀)
      (Multiset.nodup_add.mp hN₀).2.1 (.inl a) hAnc keep hKeepBase),
      comb_trimSide B keep (fun _ h => .inl h)]
  have hTrim := (route_prune hKeepFresh hR).trans hTrim₀
  have hSideTrim := trim_side_identified R.tree S (comb B) u P (.inl a) hT hn
    (hInner _ hAnc) keep (fun z hz => or_iff_right (fun hm => (hOldSide z hm).2 hz)) hTrim
  have hEnergy (τ : Times) (hτ : ∀ q ∈ T₀.forkNodes, τ q = σ q) (hs : (S.retimeClocks τ).sideOrdered) :
      (∫ ω,rawPrefixRead D (S.retimeClocks τ) (fun w => (H w)^2) ω *
        Energy.drawThermal D p ω ∂Path.law D) ≤
      ∫ ω,rawPrefixRead D (comb B) (fun w => (H w)^2) ω * Energy.drawThermal D p ω ∂Path.law D := by
    have he := rawPrefixRead_trim D ht (S.retimeClocks τ) hs (fun w => (H w)^2) A
      (fun f g he => congrArg (·^2) (hH f g he))
      (fun o ho => by simpa only [Spine.retime_labels] using (hOldSide _ (hA o ho)).1)
      (by rw [Spine.retime_labels]; rw [hT,Spine.plug_labels] at hn; exact (Multiset.nodup_add.mp hn).1)
      keep (fun o ho => .inl (hA o ho))
    rw [Spine.trimSide_retime,hSideTrim,hFix τ hτ] at he
    exact (integral_congr_ae (he.mono fun ω hw => congrArg (· * Energy.drawThermal D p ω) hw)).le
  have hm (k : ℕ) (e : Bool) (hk : k = i ∨ k = j) : mark k e ∈ R.tree.labels := by
    rw [route_names hR, hFresh]
    apply Multiset.mem_add.mpr
    left
    apply Multiset.mem_coe.mpr
    rcases hk with rfl|rfl <;> cases e <;> simp [marks]
  have hpGeo : x ∈ forestLabels P ∧ y ∈ forestLabels P ∧ separatedAtFork x y P := by
    rcases hPair with ⟨rfl,rfl,he⟩ | ⟨hx,hy,he⟩
    · exact separated_of_clock S P u hu₁ hParts.1 hParts.2 _ _ (hT ▸ hn)
        (hT ▸ hm j false (.inr rfl)) (hT ▸ hm j true (.inr rfl))
        (hT ▸ (splitGate_one r i j R.tree hg).2.1.trans he.symm)
    · refine ⟨hInner _ hx,hInner _ hy,separated_of_pair_trim S P u x y hParts.1 hParts.2 hSP
        (scalarPairTree x y u) ?_ (by simp [scalarPairTree,forkNodes])⟩
      rw [← hT,route_prune _ hR,he]
      intro z hz h
      apply freeNames_disjoint T₀ xs hNames z hz
      rw [hT₀]
      exact (comb B).mem_plug (.fork u P₀) (h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
  rw [abs_mul, ← Real.norm_eq_abs (clockGateProduct (hardClockGate r) (mixedSplitGates i j) R.tree)]
  refine ((mul_le_mul_of_nonneg_right
    (norm_clockGateProduct_le_one (hardClockGate_range r) (mixedSplitGates i j) R.tree) (abs_nonneg _)).trans_eq
    (one_mul _)).trans ?_
  exact afterPanelPrice D ht hc hN hAtom hPath H V A hH a b i j I hi M T₀ xs R hR hUnused hSlots hTop σ hσ0 hσ1 hBase
    r u hu hp hOld hg hn (fun e => hm i e (.inl rfl)) (fun z hz => (route_names hR).symm ▸ hM z hz) hAM hiM
    S P hT x y hpGeo.1 hpGeo.2.1 hpGeo.2.2 (hInner _ hAnc) (fun o ho => (hOldSide _ (hA o ho)).1) _ hEnergy hTests

private theorem comb_clearSides {X : Type} (B : Observations X) (keep : X → Prop)
    (h : ∀ z ∈ (comb B).labels, ¬keep z) : (comb B).trimSide keep = .hole := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨p,x,y⟩ := z
    simp only [comb_side_labels,List.flatMap_cons,List.cons_append,Multiset.mem_coe,List.mem_cons] at h
    have hB := ih (fun z hz => h z (.inr (.inr (Multiset.mem_coe.mp ((comb_side_labels B) ▸ hz)))))
    simp [comb,Spine.trimSide,CompactForest.trimKeep,CompactTree.trimKeep,twig,h x (.inl rfl),h y (.inr (.inl rfl)),hB]

private theorem comb_old_fixed {X : Type} (B : Observations X) (σ : Times)
    (h : ∀ q ∈ B.map Prod.fst, σ q = q) : (comb B).retimeClocks σ = comb B := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨p,x,y⟩ := z
    simp [comb,Spine.retimeClocks,CompactForest.retimeClocks,CompactTree.retimeClocks,twig,
      h p List.mem_cons_self,ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem comb_side_labels_rename {X Y : Type} (e : X → Y) (B : Observations X) :
    (comb (renameObservations e B)).labels = ((comb B).labels.map e) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,x,y⟩ := z
    change (comb ((q,e x,e y)::renameObservations e B)).labels = _
    simp [comb,Spine.labels,forestLabels,labels,twig,ih]

private theorem combNativeWeight_rename {X Y : Type} {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (e : X → Y) (B : Observations X) (F : Y → Configuration n → ℝ)
    (ω : AnisotropicDisorderBrownianSample n) :
    (comb (renameObservations e B)).nativeWeight D μ F ω =
      (comb B).nativeWeight D μ (F ∘ e) ω := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,x,y⟩ := z
    change (comb ((q,e x,e y)::renameObservations e B)).nativeWeight D μ F ω = _
    simp [comb,Spine.nativeWeight,conditionalForestTensor,conditionalTensor,twig,ih,
      Function.comp_def]

private theorem comb_labels_seen {h : ℕ} (t : JointTimes h) (z : Name (JointName h)) :
    z ∈ (comb (jointPast t.1)).labels ↔ ∃ (i : Fin h) (b : Bool), z = Sum.inl (some i,b) := by
  rw [comb_side_labels,Multiset.mem_coe,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,hz⟩
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨k,false,rfl⟩
    · exact ⟨k,true,rfl⟩
  · rintro ⟨k,b,rfl⟩
    refine ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩
    cases b <;> simp

private theorem comb_labels_nodup {h : ℕ} (t : JointTimes h) :
    (comb (jointPast t.1)).labels.Nodup := by
  rw [comb_side_labels,Multiset.coe_nodup,List.nodup_flatMap]
  constructor
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    simp
  · rw [jointPast, List.pairwise_ofFn]
    intro k l hkl z hz hz'
    have hne : k ≠ l := hkl.ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz hz'
    rcases hz with rfl|rfl <;> simp_all

private theorem originalSupport {h : ℕ} {D : Trial} (G : JointTest h D.N) (hG : shortTieIgnores D G) :
    ∀ f g, (∀ o ∈ Finset.univ.filter (fun o : JointName h => o.1.isSome), f o = g o) → G f = G g := by
  intro f g hfg
  apply hG
  rintro ⟨p,b⟩ ha hb
  cases p with
  | none => cases b <;> contradiction
  | some k => exact hfg _ (by simp)

private theorem comb_sideOrdered {X : Type} (B : Observations X) : (comb B).sideOrdered := by
  induction B with
  | nil => trivial
  | cons z B ih =>
    obtain ⟨q,x,y⟩ := z
    exact ⟨⟨trivial,trivial,trivial⟩,trivial,ih⟩

set_option maxHeartbeats 1000000 in
private theorem combRead_rename {O O' : Type} (D : Trial) (ht : 0 < D.ρ)
    (e : O ↪ O') (B : Observations (Name O)) (hn : (comb B).labels.Nodup)
    (A : Finset O) (hA : ∀ o ∈ A, Sum.inl o ∈ (comb B).labels)
    (G : (O → Configuration D.N) → ℝ)
    (hG : ∀ f g, (∀ o ∈ A, f o = g o) → G f = G g) :
    rawPrefixRead D (comb (renameObservations (renameObserved e) B)) (fun w => G (w ∘ e)) =ᵐ[Path.law D]
      rawPrefixRead D (comb B) G := by
  let S := comb B
  let f : Name O ↪ Name O' := ⟨renameObserved e,renameObserved_injective e.injective⟩
  let U := comb (renameObservations f B)
  let M : Finset (Name O) := A.map ⟨Sum.inl,Sum.inl_injective⟩
  let N := M.map f
  let E := M.equivMap f
  let K : Assignment (Configuration D.N) M ≃ Assignment (Configuration D.N) N := E.arrowCongr (Equiv.refl _)
  let F (w : Assignment (Configuration D.N) M) := G (old (readAssignment w))
  let J (w : Assignment (Configuration D.N) N) := G (old (readAssignment w) ∘ e)
  have hM (o : O) (ho : o ∈ A) : Sum.inl o ∈ M := Finset.mem_map.mpr ⟨o,ho,rfl⟩
  have hN (o : O) (ho : o ∈ A) : Sum.inl (e o) ∈ N := Finset.mem_map.mpr ⟨_,hM o ho,rfl⟩
  have hCM (x : Name O) (hx : x ∈ M) : S.labels.count x = 1 := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hx
    exact Multiset.count_eq_one_of_mem hn (hA o ho)
  have hU : U.labels = S.labels.map f := comb_side_labels_rename f B
  have hCN (x : Name O') (hx : x ∈ N) : U.labels.count x = 1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    rw [hU]
    exact Multiset.count_eq_one_of_mem (hn.map f.injective)
      (Multiset.mem_map.mpr ⟨y,Multiset.count_pos.mp (by rw [hCM y hy]; decide),rfl⟩)
  have hRead (z : Spine.SideOutcome D.N S) :
      G (fun o => S.readSide z (.inl o)) = F (readNames M (.fork S.sideShape) z) := by
    apply hG
    intro o ho
    change S.readSide z (.inl o) = readAssignment (readNames M (.fork S.sideShape) z) (.inl o)
    exact (read_mem (readNames M (.fork S.sideShape) z) (hM o ho)).symm
  have hRead' (z : Spine.SideOutcome D.N U) :
      G (fun o => U.readSide z (.inl (e o))) = J (readNames N (.fork U.sideShape) z) := by
    apply hG
    intro o ho
    change U.readSide z (.inl (e o)) = readAssignment (readNames N (.fork U.sideShape) z) (.inl (e o))
    exact (read_mem (readNames N (.fork U.sideShape) z) (hN o ho)).symm
  have hMap (w : Assignment (Configuration D.N) M) (x : Name O) (hx : x ∈ M) :
      K w ⟨f x,Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩ = w ⟨x,hx⟩ := by
    have hE : E ⟨x,hx⟩ = ⟨f x,Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩ := rfl
    rw [← hE]
    simp [K]
  have hF (w : Assignment (Configuration D.N) M) : J (K w) = F w := by
    apply hG
    intro o ho
    change readAssignment (K w) (.inl (e o)) = readAssignment w (.inl o)
    rw [read_mem _ (hN o ho), read_mem _ (hM o ho)]
    exact hMap w _ (hM o ho)
  have hInd (w : Assignment (Configuration D.N) M) :
      indicatorObs (fun _ _ => 1) N (K w) ∘ f = indicatorObs (fun _ _ => 1) M w := by
    funext x
    have hI : f x ∈ N ↔ x ∈ M := by simp [N]
    by_cases hx : x ∈ M
    · rw [Function.comp_apply,indicatorObs,dite_eq_left (hI.mpr hx),indicatorObs,dite_eq_left hx,hMap w x hx]
    · simp only [Function.comp_apply,indicatorObs,dite_eq_right hx,dite_eq_right (fun he => hx (hI.mp he))]
  have hPath (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
      rawPrefixRead D U (fun w => G (w ∘ e)) (standardSKMarkedCompression z) =
      rawPrefixRead D S G (standardSKMarkedCompression z) := by
    unfold rawPrefixRead
    simp_rw [Function.comp_def, hRead, hRead', ← S.trialSideKernel_completed D ht (comb_sideOrdered B) z,
      ← U.trialSideKernel_completed D ht (comb_sideOrdered (renameObservations f B)) z]
    rw [U.namedSide_integral_eq_sum (trialCompleted D ht) D.profile.val N J hCN,
      S.namedSide_integral_eq_sum (trialCompleted D ht) D.profile.val M F hCM]
    symm
    apply Fintype.sum_equiv K
    intro w
    rw [hF, combNativeWeight_rename (trialCompleted D ht) D.profile.val f B _ z.1, hInd w]
  have ha := (ae_map_iff (μ := trialNativeLaw D ht)
    (measurable_standardSKMarkedCompression (n := D.N)).aemeasurable
    (measurableSet_eq_fun (rawPrefixRead_measurable D U (fun w => G (w ∘ e))) (rawPrefixRead_measurable D S G))).mpr
      (.of_forall hPath)
  rw [trialNativeLaw_compression D ht] at ha
  exact ha

private theorem afterEnergy_rename {D : Trial} {h : ℕ} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (t : JointTimes h) (G : JointTest h D.N) (hG : shortTieIgnores D G) :
    (∫ ω,rawPrefixRead D (comb (renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast t.1)))
      (fun w => (G (w ∘ jointInclusion (JointName h)))^2) ω * Energy.drawThermal D t.2 ω ∂Path.law D) =
      shortEnergy D t G := by
  rw [shortEnergy_eq_draw D hN ht]
  have h := combRead_rename D ht (jointInclusion (JointName h)) (jointPast t.1)
    (comb_labels_nodup t) (Finset.univ.filter (fun o : JointName h => o.1.isSome))
    (fun ⟨o,b⟩ ho => by
      cases o with
      | none => simp at ho
      | some k => exact (comb_labels_seen t _).2 ⟨k,b,rfl⟩)
    (fun w => (G w)^2) (fun f g he => congrArg (·^2) (originalSupport G hG f g he))
  exact integral_congr_ae (h.mono fun ω e => congrArg (· * Energy.drawThermal D t.2 ω) e)

end

set_option maxHeartbeats 1000000 in
private theorem shortReplacementBound {s : ShortScope} {n h : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    (t : JointTimes h) (ht : t ∈ jointDomain x.D h (· ≤ ·)) (hlt : ∀ l, t.1 l < t.2)
    (G : JointTest h x.D.N) (hG : shortTieIgnores x.D G) {L : ℝ} (hPath : ShortLaterPath x.D t.2 L)
    (i j : ℕ) (hij : i ≠ j) (aug : Bool) (r : Level)
    (hr : if aug then r ∈ Ioo t.2 1 else r = t.2) :
    |shortReplacement f t G i j aug .after r| ≤
      (2:ℝ)^(64*(h+1)^2) * Real.sqrt (shortEnergy x.D t G) * shortArm x.D t L .after := by
  let D := x.D
  have hρ : 0 < D.ρ := (Set.mem_Ioo.mp f.ht).1
  let p := t.2
  let e := jointInclusion (JointName h)
  let a : JointName h ⊕ Bool := e (none,false)
  let b : JointName h ⊕ Bool := e (none,true)
  let c : Name (JointName h ⊕ Bool) := .inl (.inr false)
  let d : Name (JointName h ⊕ Bool) := .inl (.inr true)
  let B := renameObservations (renameObserved e) (jointPast t.1)
  let B' := if aug then B ++ [(p,c,d)] else B
  let _ : DecidableEq (JointName h ⊕ Bool) := Classical.decEq _
  let A₀ := Finset.univ.filter (fun z : JointName h => z.1.isSome)
  let A := A₀.map e
  let M := projectedNames e A₀ i
  let H (w : JointName h ⊕ Bool → Configuration D.N) := G (w ∘ e)
  let V := if aug then augmentedMixedTest D H p (.inr false) (.inr true) else H
  let I : Finset ℕ := if aug then {i} else {i,j}
  let y₀ : Name (JointName h ⊕ Bool) := if aug then c else mark j false
  let y₁ : Name (JointName h ⊕ Bool) := if aug then d else mark j true
  have hN : 2 ≤ D.N := by
    change 2 ≤ x.D.N
    rw [f.size]
    have hn := f.hm
    omega
  have hAtom := freeAtomless f.hc x.geometry.2.2.1
  have hClocks : B.map Prod.fst = List.ofFn t.1 := by
    simp [B,renameObservations_clocks,jointPast,List.map_ofFn]
    rfl
  have hLen : B.length = h := by have he := congrArg List.length hClocks; simpa using he
  have hts : (List.ofFn t.1 ++ [p]).Pairwise (· ≤ ·) := ht.1
  have hDom : ∀ q ∈ List.ofFn t.1 ++ [p], q ∈ Ioo (0:Level) 1 ∩ freeSupport D := ht.2
  have hp : p ∈ Ioo (0:Level) 1 := (hDom _ (List.mem_append_right _ (List.mem_singleton_self _))).1
  have hr₁ : r < 1 := by
    cases aug
    · exact (show r = p from hr).symm ▸ hp.2
    · exact (show r ∈ Ioo p 1 from hr).2
  have hold : ∀ q ∈ B.map Prod.fst, q < p := by
    rw [hClocks]
    exact fun q hq => by obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq; exact hlt k
  have hBR : ∀ q ∈ B'.map Prod.fst, q < r := by
    intro q hq
    cases aug
    · exact (hold q hq).trans_eq hr.symm
    · change q ∈ (B ++ [(p,c,d)]).map Prod.fst at hq
      rw [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hq
      exact hq.elim (fun hq => (hold q hq).trans hr.1) (fun e => e.symm ▸ hr.1)
  let _ : Infinite ClockLevel := infinite_coe_iff.2 (Icc_infinite (by norm_num : (0:ℝ)<1))
  obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset (insert 0 (insert 1 (B'.map Prod.fst).toFinset))
  have hv0 : v ≠ 0 := fun e => hv (e.symm ▸ Finset.mem_insert_self ..)
  have hv1 : v ≠ 1 := fun e => hv (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have hvB : v ∉ B'.map Prod.fst := fun h => hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
  have hvOld : v ∉ B.map Prod.fst := by
    intro h; apply hvB; cases aug <;> simp [B',h]
  let T := combTree (.inl a) (.inl b) v B'
  let σ := Function.update id v r
  have hσ0 : σ 0 = 0 := Function.update_of_ne hv0.symm _ _
  have hσ1 : σ 1 = 1 := Function.update_of_ne hv1.symm _ _
  have hT : T.retimeClocks σ = combTree (.inl a) (.inl b) r B' := comb_update_slot _ _ _ _ _ hvB
  have hrv : v ∈ T.forkNodes := (comb_forks v).2 (.inr rfl)
  let u := if aug then p else v
  let P : CompactForest (Name (JointName h ⊕ Bool)) := if aug then
    .cons (twig c) (.cons (twig d) (.cons (scalarPairTree (.inl a) (.inl b) v) .nil))
    else .cons (twig (.inl a)) (.cons (twig (.inl b)) .nil)
  have hLayout : T = (comb B).plug (.fork u P) := by
    cases aug
    · rfl
    · exact comb_plug_append B [(p,c,d)] (scalarPairTree (.inl a) (.inl b) v)
  have hu : u ∈ T.forkNodes := hLayout.symm ▸ plug_forkNodes (comb B) (.fork u P) (Finset.mem_insert_self ..)
  have hpv : aug = true → p ≠ v := by
    intro ha he
    subst aug
    exact hvB (he ▸ by simp [B'])
  have hu₁ : u < 1 := by cases aug; exact lt_of_le_of_ne v.property.2 hv1; exact hp.2
  have huB : u ∉ B.map Prod.fst := by cases aug; exact hvOld; exact fun h => (hold p h).false
  have hNoU : u ∉ forestForkNodes P := by
    cases aug
    · simp [u,P,forestForkNodes,forkNodes,twig]
    · simp [u,P,forestForkNodes,forkNodes,twig,scalarPairTree,hpv rfl]
  have hUniqueU : T.windowForks {u} = u ::ₘ 0 := by
    exact hLayout.symm ▸ comb_window_single B u P huB hNoU
  have hpu : σ u = p := by
    cases aug
    · exact (Function.update_self ..).trans hr
    · exact Function.update_of_ne (hpv rfl) _ _
  have hBase : (T.retimeClocks σ).forward 0 := by
    rw [hT]
    apply comb_forward
    change (0 :: (B'.map Prod.fst ++ [r])).Pairwise (· ≤ ·)
    rw [List.pairwise_cons]
    refine ⟨fun q hq => q.property.1, ?_⟩
    cases aug
    · change r = p at hr
      simpa [B',hClocks,hr] using hts
    · have hp' : p < r := hr.1
      simpa only [B',Bool.true_eq,ite_true,List.map_append,List.map_singleton,List.append_assoc,hClocks] using
        (List.pairwise_append.mpr ⟨hts,List.pairwise_singleton _ _,fun q hq r' hr' => by
          rw [List.mem_singleton.mp hr']
          rcases List.mem_append.mp hq with h | h
          · exact ((hold q (hClocks.symm ▸ h)).trans hp').le
          · exact (List.mem_singleton.mp h).symm ▸ hp'.le⟩ :
            ((List.ofFn t.1 ++ [p]) ++ [r]).Pairwise (· ≤ ·))
  obtain ⟨xs,hFresh,hSlotsN,hOut⟩ := exists_slots_outside (insert 0 (insert 1 T.forkNodes)) (marks i ++ marks j)
  have hUnused : Unused 0 T xs := ⟨hSlotsN, fun z hz => ⟨fun e => hOut z hz (e.symm ▸ Finset.mem_insert_self ..),
    fun e => hOut z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e))⟩⟩
  have hTop : 1 ∉ xs.map Prod.snd := by
    intro h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    exact hOut z hz (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have hLength : xs.length = 4 := by simpa [marks] using congrArg List.length hFresh
  have hOld (q : Level) (hq : q ∈ T.forkNodes) (hqr : q ≠ v) : σ q ≤ p := by
    have hm := ((comb_forks q).mp hq).resolve_right hqr
    rw [show σ q = q from Function.update_of_ne hqr _ _]
    cases aug
    · exact (hold q hm).le
    · change q ∈ (B ++ [(p,c,d)]).map Prod.fst at hm
      rw [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hm
      exact hm.elim (fun h => (hold q h).le) (fun e => e.symm ▸ le_rfl)
  have hFix (τ : Times) (hτ : ∀ q ∈ T.forkNodes, τ q = σ q) : (comb B).retimeClocks τ = comb B := by
    apply comb_old_fixed
    intro q hq
    have hqv : q ≠ v := fun e => hvOld (e ▸ hq)
    have he : q ∈ B'.map Prod.fst := by cases aug <;> simp [B',hq]
    exact (hτ _ ((comb_forks q).2 (.inl he))).trans (Function.update_of_ne hqv _ _)
  have hA (o : JointName h ⊕ Bool) (ho : o ∈ A) : Sum.inl o ∈ (comb B).labels := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp ho
    rcases z with ⟨k,flag⟩
    cases k with
    | none => simp [A₀] at hz
    | some k =>
      rw [comb_side_labels_rename]
      exact Multiset.mem_map.mpr ⟨_,(comb_labels_seen t _).2 ⟨k,flag,rfl⟩,rfl⟩
  have hHN : (comb B).labels.Nodup := by
    rw [comb_side_labels_rename]
    exact (comb_labels_nodup t).map (renameObserved_injective e.injective)
  have hBL (z : Name (JointName h ⊕ Bool)) (hz : z ∈ (comb B).labels) :
      ∃ k : Fin h, ∃ b : Bool, z = .inl (e (some k,b)) := by
    rw [comb_side_labels_rename] at hz
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨k,flag,rfl⟩ := (comb_labels_seen t w).1 hw
    exact ⟨k,flag,rfl⟩
  have hPLabel : forestLabels P = if aug then c ::ₘ d ::ₘ (.inl a) ::ₘ (.inl b) ::ₘ 0
      else (.inl a) ::ₘ (.inl b) ::ₘ 0 := by
    cases aug
    · simp [P,twig,forestLabels,labels]
    · simp [P,scalarPairTree,twig,forestLabels,labels]
      simp only [← Multiset.singleton_add]
      ac_rfl
  have hNames : ((↑(xs.map Prod.fst) : Multiset (Name (JointName h ⊕ Bool))) + T.labels).Nodup := by
    rw [hFresh,hLayout,Spine.plug_labels,CompactTree.labels,hPLabel]
    refine Multiset.nodup_add.mpr ⟨?_,?_,?_⟩
    · exact Multiset.coe_nodup.mpr (by simp [marks,mark,hij])
    · refine Multiset.nodup_add.mpr ⟨hHN,?_ ,?_⟩
      · cases aug <;> simp [a,b,c,d,e,jointInclusion]
      · apply Multiset.disjoint_left.mpr
        intro z hz
        obtain ⟨k,flag,rfl⟩ := hBL z hz
        cases aug <;> simp [a,b,c,d,e,jointInclusion]
    · apply Multiset.disjoint_left.mpr
      intro z hz
      rw [Multiset.mem_coe] at hz
      simp only [marks,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;>
        (rw [Multiset.mem_add]; push Not; refine ⟨fun h => ?_,?_⟩
         · obtain ⟨k,flag,he⟩ := hBL _ h
           cases he
         · cases aug <;> simp [a,b,c,d,mark])
  have hAM (o : JointName h ⊕ Bool) (ho : o ∈ A) : Sum.inl o ∈ M := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp ho
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
  have hiM (e' : Bool) : mark i e' ∈ M := by cases e' <;> simp [M,projectedNames]
  have hM : ∀ z ∈ M, z ∈ ((↑(xs.map Prod.fst) : Multiset _) + T.labels) := by
    intro z hz
    rcases Finset.mem_union.mp hz with ho|hi
    · obtain ⟨o,ho',rfl⟩ := Finset.mem_map.mp ho
      apply Multiset.mem_add.mpr
      right
      rw [hLayout,Spine.plug_labels]
      exact Multiset.mem_add.mpr (.inl (hA _ (Finset.mem_map.mpr ⟨o,ho',rfl⟩)))
    · rw [hFresh]
      apply Multiset.mem_add.mpr
      left
      rw [Multiset.mem_coe]
      rcases Finset.mem_insert.mp hi with rfl|hj
      · simp [marks]
      · obtain rfl := Finset.mem_singleton.mp hj
        simp [marks]
  have hH : ∀ f g, (∀ o ∈ A, f o = g o) → H f = H g :=
    fun f' g' he => originalSupport G hG _ _ (fun o ho => he _ (Finset.mem_map.mpr ⟨o,ho,rfl⟩))
  have hPair : (y₀ = mark j false ∧ y₁ = mark j true ∧ u = v) ∨
      (y₀ ∈ forestLabels P ∧ y₁ ∈ forestLabels P ∧
        T.trimKeep (fun z => z = y₀ ∨ z = y₁) = some (scalarPairTree y₀ y₁ u)) := by
    cases aug
    · exact .inl ⟨rfl,rfl,rfl⟩
    · right
      let keep (z : Name (JointName h ⊕ Bool)) := z = c ∨ z = d
      change c ∈ forestLabels P ∧ d ∈ forestLabels P ∧ T.trimKeep keep = some (scalarPairTree c d u)
      refine ⟨by rw [hPLabel]; simp [c,d],by rw [hPLabel]; simp [c,d],?_⟩
      have hShave : (comb B).trimSide keep = .hole := by
        apply comb_clearSides
        intro z hz
        obtain ⟨k,flag,rfl⟩ := hBL z hz
        simp [keep,c,d,e,jointInclusion]
      have hFork : (.fork u P : CompactTree (Name (JointName h ⊕ Bool))).trimKeep keep =
          some (scalarPairTree c d u) := by
        simp [P,keep,c,d,a,b,e,jointInclusion,CompactTree.trimKeep,CompactForest.trimKeep,scalarPairTree,twig]
      rw [hLayout,(comb B).trim_side_plug keep _ _ hFork,hShave]
      rfl
  have hTests (U : CompactTree (Name (JointName h ⊕ Bool))) (q : Level)
      (hiS : ¬U.shareLeaf (mark i false) (mark i true)) (hiq : U.sharedLevel (mark i false) (mark i true) = q)
      (hY : ¬U.shareLeaf y₀ y₁) (hYp : U.sharedLevel y₀ y₁ = p) (z : Name (JointName h ⊕ Bool) → Configuration D.N) :
      V (old z) * (∏ k ∈ I, markedFluctuation D k U z) =
        (H (old z) * centeredDrawOverlap D q (z (mark i false),z (mark i true))) *
          centeredDrawOverlap D p (z y₀,z y₁) := by
    cases aug
    · rw [show I = {i,j} from rfl, Finset.prod_insert (by simpa using hij), Finset.prod_singleton]
      change ¬U.shareLeaf (mark j false) (mark j true) at hY
      change U.sharedLevel (mark j false) (mark j true) = p at hYp
      simp only [V,y₀,y₁,Bool.false_eq_true,ite_false,markedFluctuation,hiS,hY,hiq,hYp,atPair,
        centeredDrawOverlap,mul_assoc]
    · simp [V,I,y₀,y₁,c,d,augmentedMixedTest,markedFluctuation,hiq,hiS,centeredDrawOverlap,atPair]
      all_goals ring
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  let Poff := afterCharge D hρ H V p a b i j I M
  have hOff := afterChargeAdmissible D hρ f.hc H V p a b i j I M
  obtain ⟨K,hK,hKb⟩ := hOff.bdd
  have hU (q : ClockLevel) (hq : q ∈ insert 1 T.forkNodes) (hqv : q ≠ v) : σ q ≠ σ v := by
    rw [show σ q = q from Function.update_of_ne hqv _ _, show σ v = r from Function.update_self ..]
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact hr₁.ne.symm
    · exact (hBR q (((comb_forks q).mp hq).resolve_right hqv)).ne
  have hRun := run_eq_stamped w hAtom (freeWeightsBound D)
    (ofFree_continuous D.s hAtom).1.measurable (ofFree_continuous D.s hAtom).2.measurable 0 xs T hUnused
    σ hσ1 v hrv hTop hU (mixedSplitGates i j) Poff hOff.scalar_treeMeasurable K hK hKb
  rw [hT,hσ0,hFresh,show σ v = r from Function.update_self ..] at hRun
  have hRepl : shortReplacement f t G i j aug .after r =
      stampedRun w 0 xs T σ v (mixedSplitGates i j) Poff := by
    rw [← hRun]
    unfold shortReplacement
    change (combTree (.inl a) (.inl b) r (if aug then jointAugment (jointPast t.1) p else B)).run w 0 _ _ = _
    have he : (if aug then jointAugment (jointPast t.1) p else B) = B' := by cases aug <;> rfl
    rw [he]
    congr 1
    funext U
    unfold Poff afterCharge
    rw [afterClass hlt]
    by_cases he : p < U.sharedLevel (mark i false) (mark i true)
    · rw [ite_eq_left he,ite_eq_left he]
    · rw [ite_eq_right he,ite_eq_right he,mul_zero]
  rw [hRepl, stampedRun]
  let E := ∫ ω, rawPrefixRead D (comb B) (fun w => (H w)^2) ω * Energy.drawThermal D p ω ∂Path.law D
  let C := Real.sqrt E * (Real.sqrt L + ∫ q in Ioi p, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D)
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => Real.sqrt_nonneg _))
  have hc₁ (R : Route (Name (JointName h ⊕ Bool))) (hR : R ∈ routes 0 xs T) :
      |clockGateProduct (hardClockGate v) (mixedSplitGates i j) R.tree *
        integrateSlots (freeMeasure D) (R.panel w Poff) R.freeSlots σ| ≤ (6*((T.size:ℝ)+10)^4)*C :=
    combAfterRoute D hρ f.hc hN hAtom p L hPath H V A hH a b i j I (by cases aug <;> simp [I])
      M B P u v T hLayout (comb_excludes B u huB) hNoU hu hUniqueU hu₁ xs hUnused hLength hFresh hTop
      hNames σ hσ0 hσ1 hBase hpu hOld hFix (by rw [hPLabel]; cases aug <;> simp) hA hAM hiM hM
      y₀ y₁ hPair hTests R hR
  have hSz : T.size ≤ 3*h+6 := by
    dsimp only [T]
    rw [comb_size]
    cases aug
    · simp [B',hLen]
    · simp [B',hLen]
      omega
  have hCnt : ((routes 0 xs T).length : ℝ) ≤ (2*((T.size:ℝ)+8))^4 := by
    have h := route_count 0 xs T
    rw [hLength] at h
    exact_mod_cast h
  have hBe : C = Real.sqrt (shortEnergy D t G) * shortArm D t L .after := by
    unfold C
    rw [show E = shortEnergy D t G from afterEnergy_rename hN hρ t G hG]
    rfl
  change |(List.map
    (fun R => clockGateProduct (hardClockGate v) (mixedSplitGates i j) R.tree *
        integrateSlots (freeMeasure D) (R.panel w Poff) R.freeSlots σ) (routes 0 xs T)).sum| ≤
    (2:ℝ)^(64*(h+1)^2) * Real.sqrt (shortEnergy D t G) * shortArm D t L .after
  rw [mul_assoc, ← hBe]
  refine (sum_bound_of_term _ _ hc₁).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hCnt (by positivity)).trans
    (routeConstantBound h T.size hSz)) hC

private theorem retime_finish_bound {s : ShortScope} {n h : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {t : JointTimes h} (hTop : t.2 < 1) {G : JointTest h x.D.N} (hLimit : ShortResidualLimit f t G)
    {L : ℝ} {i j : ℕ} (hi : i ∈ shortTiePool) (hj : j ∈ shortTiePool) (hij : i ≠ j)
    (hRaw : ∀ (aug : Bool) (r : Level), (if aug then r ∈ Ioo t.2 1 else r = t.2) →
      |shortReplacement f t G i j aug .after r| ≤
        (2:ℝ)^(64*(h+1)^2) * Real.sqrt (shortEnergy x.D t G) * shortArm x.D t L .after) :
    ∀ aug, |shortResidual f t G i j aug .after| ≤
      (2:ℝ)^(64*(h+1)^2) * Real.sqrt (shortEnergy x.D t G) * shortArm x.D t L .after := by
  refine passRightBound f hLimit hi hj hij hTop (hRaw false t.2 rfl) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi t.2), nhdsWithin_le_nhds (Iio_mem_nhds hTop)] with r hr hs
  exact hRaw true r ⟨hr,hs⟩

public theorem ShortAfterArm : SKSharp.ShortAfterArmStatement := by
  intro hlim β hβ
  refine ⟨64, ?_⟩
  intro s n x f hβx h t ht hlt G hG L hL hpath i hi j hj hij aug
  have hTop : t.2 < 1 := (ht.2 _ (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  exact retime_finish_bound f hTop (hlim f h t ht hlt G hG) hi hj hij
    (fun aug r hr => shortReplacementBound f t ht hlt G hG hpath i j hij aug r hr) aug

end
end SKSharp.Short.Proofs
