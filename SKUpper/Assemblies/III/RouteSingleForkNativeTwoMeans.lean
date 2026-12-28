module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChildPair
public import SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route.NativeCut

set_option backward.isDefEq.respectTransparency false

open private bounded_integrable from SKUpper.Assemblies.III.RouteSingleForkPhysicalState
open private squareEnergy_le_of_kernel from SKUpper.Assemblies.III.RouteSingleForkRankVariation

namespace ClockChild

theorem restrictedLabels_measurable {m d c : ℕ} {clock : ℕ → Level}
    {U : FiniteTerminalGenealogy d} {V : FiniteTerminalGenealogy c} (A : ClockChild clock U V) :
    Measurable (fun σ : SpinAddress U → Configuration m => σ ∘ A.label) :=
  Measurable.of_eval fun i => measurable_pi_apply (A.label i)

theorem terminalKernel_restrict {m d c : ℕ} {clock : ℕ → Level}
    {U : FiniteTerminalGenealogy d} {V : FiniteTerminalGenealogy c} (A : ClockChild clock U V)
    (R : CascadeRow m) (hR : AdmissibleRow R) (hc : Antitone clock) :
    (terminalKernel R clock U).map (fun σ => σ ∘ A.label) = terminalKernel R clock V := by
  let M := clockChildProduct R clock U
  let f := fun σ : SpinAddress U → Configuration m => σ ∘ A.label
  let _ : IsMarkovKernel M := clockChildProduct_markov R hR clock hc U
  have hf : Measurable f := A.restrictedLabels_measurable
  have hKey : f ∘ labelTerminalSamples U = labelTerminalSamples V ∘ A.project := by
    funext z i
    exact A.label_project z i
  rw [terminalKernel_eq_rowSpinKernel R hR clock hc U,
    ← clockChildProduct_eq R hR clock hc U,← Kernel.map_comp_right M (labelTerminalSamples_measurable U) hf,
    hKey,Kernel.map_comp_right M A.project_measurable (labelTerminalSamples_measurable V),
    A.map_clockChildProduct R hR hc,terminalKernel_eq_rowSpinKernel R hR clock hc V]

theorem terminalKernel_restrict_pair {m d c₁ c₂ : ℕ} {clock : ℕ → Level}
    {T : FiniteTerminalGenealogy d} {U : FiniteTerminalGenealogy c₁} {V : FiniteTerminalGenealogy c₂}
    (A : ClockChild clock T U) (B : ClockChild clock T V)
    (R : CascadeRow m) (hR : AdmissibleRow R) (hc : Antitone clock) (h0 : clock 0 = 1)
    (hTop : clock d < 1) (i : SpinAddress U) (j : SpinAddress V)
    (h : meetLevel clock (A.label i) (B.label j) = clock d) :
    (terminalKernel R clock T).map (fun σ => (σ ∘ A.label,σ ∘ B.label)) =
      terminalKernel R clock U ×ₖ terminalKernel R clock V := by
  let M := clockChildProduct R clock T
  let read := fun σ : SpinAddress T → Configuration m => (σ ∘ A.label,σ ∘ B.label)
  let pair := fun p : FiniteCascadeGenealogy.Samples (Configuration m) T.asGenealogy => (A.project p,B.project p)
  have hRead : Measurable read := A.restrictedLabels_measurable.prodMk B.restrictedLabels_measurable
  have hp : Measurable pair := A.project_measurable.prodMk B.project_measurable
  let _ : IsMarkovKernel M := clockChildProduct_markov R hR clock hc T
  let _ := rowSpinKernel_markov R clock _ (Subdivision.rowScheduleKernel_markov_admissible R hR clock hc) U
  let _ := rowSpinKernel_markov R clock _ (Subdivision.rowScheduleKernel_markov_admissible R hR clock hc) V
  have hKey : read ∘ labelTerminalSamples T =
      (Prod.map (labelTerminalSamples U) (labelTerminalSamples V)) ∘ pair := by
    funext z
    exact Prod.ext (funext fun k => A.label_project z k) (funext fun k => B.label_project z k)
  change (terminalKernel R clock T).map read = _
  rw [terminalKernel_eq_rowSpinKernel R hR clock hc T,← clockChildProduct_eq R hR clock hc T,
    ← Kernel.map_comp_right M (labelTerminalSamples_measurable T) hRead,hKey,
    Kernel.map_comp_right M hp ((labelTerminalSamples_measurable U).prodMap (labelTerminalSamples_measurable V))]
  change (M.map (fun p => (A.project p,B.project p))).map _ = _
  rw [A.map_clockChildProduct_pair B R hR hc h0 hTop i j h,
    ← Kernel.map_prod_map _ _ (labelTerminalSamples_measurable U) (labelTerminalSamples_measurable V),
    ← terminalKernel_eq_rowSpinKernel R hR clock hc U,← terminalKernel_eq_rowSpinKernel R hR clock hc V]

end ClockChild

@[expose] def conditionalChildMean {m : ℕ} {S A : Type} [MeasurableSpace A]
    (K : Kernel (RowEntrance m) A) (F : S × A → ℝ) (x : S × RowEntrance m) : ℝ :=
  ∫ a, F (x.1,a) ∂K x.2

theorem conditionalChildMean_measurable {m : ℕ} {S A : Type}
    [MeasurableSpace S] [MeasurableSpace A] (K : Kernel (RowEntrance m) A) [IsMarkovKernel K]
    (F : S × A → ℝ) (hF : Measurable F) : Measurable (conditionalChildMean K F) := by
  let κ := Kernel.prodMkLeft S K
  let read := fun y : (S × RowEntrance m) × A => F (y.1.1,y.2)
  have hRead : Measurable read := hF.comp (measurable_fst.fst.prodMk measurable_snd)
  let _ : IsMarkovKernel κ := inferInstance
  exact (hRead.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem conditionalChildMean_abs_le {m : ℕ} {S A : Type}
    [MeasurableSpace A] (K : Kernel (RowEntrance m) A) [IsMarkovKernel K]
    (F : S × A → ℝ) {b : ℝ} (hF : ∀ y, |F y| ≤ b) (x : S × RowEntrance m) :
    |conditionalChildMean K F x| ≤ b := by
  simpa only [conditionalChildMean,Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := K x.2) (f := fun a => F (x.1,a)) (C := b)
      (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hF (x.1,a)))

theorem conditionalChildMean_transport {m : ℕ} {S A : Type}
    [MeasurableSpace S] [MeasurableSpace A] (K L : Kernel (RowEntrance m) A)
    (E : Kernel (RowEntrance m) (RowEntrance m))
    [IsMarkovKernel K] [IsMarkovKernel L] [IsMarkovKernel E] (hK : K = L ∘ₖ E)
    (F : S × A → ℝ) (hF : Measurable F) {b : ℝ} (hB : ∀ y, |F y| ≤ b)
    (x : S × RowEntrance m) :
    conditionalChildMean K F x = ∫ y, conditionalChildMean L F y ∂((Kernel.id : Kernel S S) ∥ₖ E) x := by
  let f := fun a : A => F (x.1,a)
  have hf : Measurable f := hF.comp measurable_prodMk_left
  have hh := conditionalChildMean_measurable L F hF
  have hL : Integrable f ((L ∘ₖ E) x.2) := bounded_integrable hf fun a => hB (x.1,a)
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hh.aestronglyMeasurable]
  change (∫ a, f a ∂K x.2) = ∫ y, (∫ a, f a ∂L y) ∂E x.2
  rw [hK]
  exact Kernel.integral_comp hL

theorem conditionalChildMean_product {m : ℕ} {S Z A B : Type}
    [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure (S × RowEntrance m)) [IsFiniteMeasure μ]
    (P : Kernel (RowEntrance m) Z) (K : Kernel (RowEntrance m) A) (L : Kernel (RowEntrance m) B)
    [IsMarkovKernel P] [IsMarkovKernel K] [IsMarkovKernel L]
    (r : Z → A) (s : Z → B) (hr : Measurable r) (hs : Measurable s)
    (hP : P.map (fun z => (r z,s z)) = K ×ₖ L)
    (F : S × A → ℝ) (G : S × B → ℝ) (hF : Measurable F) (hG : Measurable G)
    {b c : ℝ} (hb : ∀ y, |F y| ≤ b) (hc : ∀ y, |G y| ≤ c) :
    (∫ y, F (y.1.1,r y.2) * G (y.1.1,s y.2) ∂(μ ⊗ₘ Kernel.prodMkLeft S P)) =
      ∫ x, conditionalChildMean K F x * conditionalChildMean L G x ∂μ := by
  let H := fun y : (S × RowEntrance m) × Z => F (y.1.1,r y.2) * G (y.1.1,s y.2)
  have hH : Measurable H :=
    (hF.comp (measurable_fst.fst.prodMk (hr.comp measurable_snd))).mul
      (hG.comp (measurable_fst.fst.prodMk (hs.comp measurable_snd)))
  have hHint : Integrable H (μ ⊗ₘ Kernel.prodMkLeft S P) := by
    apply bounded_integrable hH (B := b*c)
    intro y
    rw [show H y = F (y.1.1,r y.2) * G (y.1.1,s y.2) from rfl,abs_mul]
    exact mul_le_mul (hb (y.1.1,r y.2)) (hc (y.1.1,s y.2)) (abs_nonneg _)
      ((abs_nonneg (F (y.1.1,r y.2))).trans (hb (y.1.1,r y.2)))
  change (∫ y, H y ∂_) = _
  rw [Measure.integral_compProd hHint]
  apply integral_congr_ae
  filter_upwards with x
  let test := fun u : A × B => F (x.1,u.1) * G (x.1,u.2)
  have ht : Measurable test := (hF.comp (measurable_const.prodMk measurable_fst)).mul
    (hG.comp (measurable_const.prodMk measurable_snd))
  have law : (P x.2).map (fun z => (r z,s z)) = (K x.2).prod (L x.2) := by
    rw [← Kernel.map_apply P (hr.prodMk hs),hP,Kernel.prod_apply]
  rw [Kernel.prodMkLeft_apply]
  change (∫ z, test (r z,s z) ∂P x.2) = _
  rw [← integral_map (hr.prodMk hs).aemeasurable ht.aestronglyMeasurable,law]
  exact integral_prod_mul (fun u => F (x.1,u)) (fun v => G (x.1,v))

theorem conditionalChildMean_sq_le_actual {m : ℕ} {S Z A : Type}
    [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace A]
    (μ : Measure (S × RowEntrance m)) [IsFiniteMeasure μ]
    (P : Kernel (RowEntrance m) Z) (K : Kernel (RowEntrance m) A)
    [IsMarkovKernel P] [IsMarkovKernel K]
    (r : Z → A) (hr : Measurable r) (hP : P.map r = K)
    (F : S × A → ℝ) (hF : Measurable F) {b : ℝ} (hb : ∀ y, |F y| ≤ b) :
    (∫ x, (conditionalChildMean K F x)^2 ∂μ) ≤
      ∫ y, (F (y.1.1,r y.2))^2 ∂(μ ⊗ₘ Kernel.prodMkLeft S P) := by
  let f := conditionalChildMean K F
  let G := fun y : (S × RowEntrance m) × Z => F (y.1.1,r y.2)
  let L := Kernel.prodMkLeft S P
  let κ := Kernel.id ×ₖ L
  let _ : IsMarkovKernel L := inferInstance
  let _ : IsMarkovKernel κ := inferInstance
  have hf := conditionalChildMean_measurable K F hF
  have hG : Measurable G := hF.comp (measurable_fst.fst.prodMk (hr.comp measurable_snd))
  have hfint : Integrable (fun x => f x ^ 2) μ := by
    apply bounded_integrable (hf.pow_const 2) (B := b^2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (conditionalChildMean_abs_le K F hb x) 2
  have hMean : ∀ᵐ x ∂μ, f x = ∫ y, G y ∂κ x := ae_of_all _ fun x => by
    have hFx : Measurable (fun a : A => F (x.1,a)) := hF.comp measurable_prodMk_left
    have ht : (P x.2).map r = K x.2 := by rw [← Kernel.map_apply P hr,hP]
    rw [show κ x = (P x.2).map (Prod.mk x) by
      unfold κ L
      rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Kernel.prodMkLeft_apply],
      integral_map measurable_prodMk_left.aemeasurable hG.aestronglyMeasurable]
    change (∫ a, F (x.1,a) ∂ K x.2) = _
    rw [← ht,integral_map hr.aemeasurable hFx.aestronglyMeasurable]
  have h := squareEnergy_le_of_kernel μ κ f G hfint hG (fun y => hb (y.1.1,r y.2)) hMean
  rw [show κ ∘ₘ μ = μ ⊗ₘ L from (Measure.compProd_eq_comp_prod μ L).symm] at h
  exact h

theorem hostedChildProduct_variation {ι : Type} [LinearOrder ι] {m : ℕ} {S Z A B : Type}
    [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
    (cell : Set ι) (μ : ι → Measure (S × RowEntrance m))
    (P : ι → Kernel (RowEntrance m) Z) (K : ι → Kernel (RowEntrance m) A)
    (L : ι → Kernel (RowEntrance m) B)
    (r : Z → A) (s : Z → B) (hr : Measurable r) (hs : Measurable s)
    (F : S × A → ℝ) (G : S × B → ℝ) (hF : Measurable F) (hG : Measurable G)
    {b c M N : ℝ} (hb : ∀ y, |F y| ≤ b) (hc : ∀ y, |G y| ≤ c)
    (value : ι → ℝ)
    (finite : ∀ q ∈ cell, IsFiniteMeasure (μ q))
    (markov : ∀ q ∈ cell, IsMarkovKernel (P q) ∧ IsMarkovKernel (K q) ∧ IsMarkovKernel (L q))
    (hR : ∀ q ∈ cell, (P q).map r = K q)
    (hS : ∀ q ∈ cell, (P q).map s = L q)
    (hP : ∀ q ∈ cell, (P q).map (fun z => (r z,s z)) = K q ×ₖ L q)
    (hValue : ∀ q ∈ cell,
      value q = ∫ y, F (y.1.1,r y.2) * G (y.1.1,s y.2) ∂(μ q ⊗ₘ Kernel.prodMkLeft S (P q)))
    (cap₁ : ∀ q ∈ cell, (∫ y, (F (y.1.1,r y.2))^2 ∂(μ q ⊗ₘ Kernel.prodMkLeft S (P q))) ≤ M)
    (cap₂ : ∀ q ∈ cell, (∫ y, (G (y.1.1,s y.2))^2 ∂(μ q ⊗ₘ Kernel.prodMkLeft S (P q))) ≤ N)
    (transport : ∀ q ∈ cell, ∀ r ∈ cell, q ≤ r → ∃ E : Kernel (RowEntrance m) (RowEntrance m),
      IsMarkovKernel E ∧ μ r = ((Kernel.id : Kernel S S) ∥ₖ E) ∘ₘ μ q ∧
      K q = K r ∘ₖ E ∧ L q = L r ∘ₖ E) :
    (∀ q ∈ cell, |value q| ≤ Real.sqrt M * Real.sqrt N) ∧
      eVariationOn value cell ≤ ENNReal.ofReal (Real.sqrt M * Real.sqrt N) := by
  let f := fun q => conditionalChildMean (K q) F
  let g := fun q => conditionalChildMean (L q) G
  refine singleForkPhysicalVariation_of_twoTime cell μ f g value (Bf := b) (Bg := c) finite ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    let _ := (markov q hq).2.1
    exact conditionalChildMean_measurable (K q) F hF
  · intro q hq
    let _ := (markov q hq).2.2
    exact conditionalChildMean_measurable (L q) G hG
  · intro q hq x
    let _ := (markov q hq).2.1
    exact conditionalChildMean_abs_le (K q) F hb x
  · intro q hq x
    let _ := (markov q hq).2.2
    exact conditionalChildMean_abs_le (L q) G hc x
  · intro q hq
    let _ := finite q hq
    let _ := (markov q hq).1
    let _ := (markov q hq).2.1
    let _ := (markov q hq).2.2
    exact (hValue q hq).trans (conditionalChildMean_product _ _ _ _ r s hr hs (hP q hq) F G hF hG hb hc)
  · intro q hq
    let _ := finite q hq
    let _ := (markov q hq).1
    let _ := (markov q hq).2.1
    exact (conditionalChildMean_sq_le_actual _ _ _ r hr (hR q hq) F hF hb).trans (cap₁ q hq)
  · intro q hq
    let _ := finite q hq
    let _ := (markov q hq).1
    let _ := (markov q hq).2.2
    exact (conditionalChildMean_sq_le_actual _ _ _ s hs (hS q hq) G hG hc).trans (cap₂ q hq)
  · intro q hq r hr hqr
    obtain ⟨E,hE,hMu,hK,hL⟩ := transport q hq r hr hqr
    let _ := hE
    let _ := (markov q hq).2.1
    let _ := (markov q hq).2.2
    let _ := (markov r hr).2.1
    let _ := (markov r hr).2.2
    refine ⟨Kernel.id ∥ₖ E,inferInstance,hMu,ae_of_all _ fun x => ?_,ae_of_all _ fun x => ?_⟩
    · exact conditionalChildMean_transport _ _ E hK F hF hb x
    · exact conditionalChildMean_transport _ _ E hL G hG hc x

end SKUpper.Route.NativeCut
