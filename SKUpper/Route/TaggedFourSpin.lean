module
public import SKUpper.Assemblies.III.TaggedDisconnectedV3
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import SKUpper.Joint.ContractedMeets
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators NNReal ENNReal Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SKUpper.Route
open Marked
open private responseScalarRow_admissible varianceMap_order
  from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private continuation_pair continuation_spin continuation_advance_map rowTailSpins rowForkSpins
  measurable_rowTailSpins measurable_rowForkSpins probability_rowTailSpins measurable_endpointKernel
  map_bind_measurable measurable_tag from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3

private abbrev ScalarRecord {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (VectorBrownianSample 1) (Configuration 1) T

private def scalarSign (σ : Configuration 1) : ℝ := Paper.spinSign (σ 0)

private theorem measurable_scalarSign : Measurable scalarSign := measurable_of_finite _

private theorem scalarSign_abs (σ : Configuration 1) : |scalarSign σ| = 1 :=
  Paper.abs_spinSign _

private theorem integrable_of_unit {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hm : Measurable f) (h : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

def taggedScalarTerminalMean (R : CascadeRow 1) (g : Couplings 1) (p : Level)
    (x : Fin 1 → ℝ) : ℝ :=
  ∫ σ, scalarSign σ ∂rowTailSpins R g p x

def taggedScalarPairFrom (R : CascadeRow 1) (g : Couplings 1) (a p : Level)
    (x : Fin 1 → ℝ) : ℝ :=
  ∫ y, taggedScalarTerminalMean R g p y ^ 2 ∂edgeEndpoint R g a p x

private theorem taggedScalarFork_mean (R : CascadeRow 1) (g : Couplings 1) (p : Level)
    (x : Fin 1 → ℝ) :
    (∫ σ : Configuration 1 × Configuration 1, scalarSign σ.1 * scalarSign σ.2
      ∂rowForkSpins R g p x) = taggedScalarTerminalMean R g p x ^ 2 := by
  unfold rowForkSpins taggedScalarTerminalMean
  rw [integral_prod_mul, pow_two]

private theorem tagged_integral_bind_unit {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    {f : B → ℝ} (hf : Measurable f) (hB : ∀ z, |f z| ≤ 1) :
    (∫ z, f z ∂(K ∘ₘ μ)) = ∫ x, ∫ z, f z ∂K x ∂μ := by
  have hIntegrable : Integrable (fun z : A × B => f z.2) (μ ⊗ₘ K) :=
    integrable_of_unit (hf.comp measurable_snd) (fun z => hB z.2)
  calc
    _ = ∫ z : A × B, f z.2 ∂μ ⊗ₘ K := by
      rw [← Measure.snd_compProd, Measure.snd,
        integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    _ = _ := Measure.integral_compProd hIntegrable

private theorem taggedScalarPair_bind (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) (a p : Level) (hap : a ≤ p) (x : Fin 1 → ℝ) :
    (∫ σ : Configuration 1 × Configuration 1, scalarSign σ.1 * scalarSign σ.2
      ∂(edgeEndpoint R g a p x).bind (rowForkSpins R g p)) = taggedScalarPairFrom R g a p x := by
  let rows := normalizedRowLawsV3.1
  let ν := edgeEndpoint R g a p x
  let K : Kernel (Fin 1 → ℝ) (Configuration 1 × Configuration 1) :=
    ⟨rowForkSpins R g p, measurable_rowForkSpins rows R hR g p⟩
  let _ : IsProbabilityMeasure ν := (normalizedRowLawsV3.2.2 _ R hR).2 g a p x hap |>.1
  let _ : IsMarkovKernel K := ⟨fun y => by
    let _ := probability_rowTailSpins rows R hR g p y
    change IsProbabilityMeasure ((rowTailSpins R g p y).prod (rowTailSpins R g p y))
    infer_instance⟩
  let f : Configuration 1 × Configuration 1 → ℝ := fun σ => scalarSign σ.1 * scalarSign σ.2
  have hf : Measurable f := (measurable_scalarSign.comp measurable_fst).mul
    (measurable_scalarSign.comp measurable_snd)
  have hBound (z : Configuration 1 × Configuration 1) : |f z| ≤ 1 := by
    unfold f
    rw [abs_mul, scalarSign_abs, scalarSign_abs, one_mul]
  change (∫ σ, f σ ∂(K ∘ₘ ν)) = _
  rw [tagged_integral_bind_unit ν K hf hBound]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => taggedScalarFork_mean R g p y)

private def childScalarPair {d : ℕ} {T : FiniteTerminalGenealogy d} (i j : SpinAddress T)
    (z : ScalarRecord T) : ℝ :=
  scalarSign (spinAt i z) * scalarSign (spinAt j z)

private theorem measurable_childScalarPair {d : ℕ} (T : FiniteTerminalGenealogy d)
    (i j : SpinAddress T) : Measurable (childScalarPair i j) :=
  (measurable_scalarSign.comp (measurable_observationLeafSpin T i)).mul
    (measurable_scalarSign.comp (measurable_observationLeafSpin T j))

theorem taggedScalarChildPair {d : ℕ} (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) (x : Fin 1 → ℝ) :
    (∫ z : Records (VectorBrownianSample 1) (Configuration 1) T,
      Paper.spinSign (spinAt i z 0) * Paper.spinSign (spinAt j z 0)
      ∂treeContinuation R g q T x) =
      if i = j then 1 else taggedScalarPairFrom R g (q d) (meetLevel q i j) x := by
  let rows := normalizedRowLawsV3.1
  let μ := treeContinuation R g q T x
  let _ : IsProbabilityMeasure μ := ((rows 1 R hR).2.2.2.1 d q T).2 h₁ hq g x
  by_cases hij : i = j
  · subst j
    simp only [ite_true, ← pow_two, Paper.spinSign_sq]
    exact integral_const (μ := μ) (1 : ℝ) |>.trans (by simp)
  · rw [ite_eq_right hij]
    let read : ScalarRecord T → Configuration 1 × Configuration 1 := fun z => (spinAt i z, spinAt j z)
    let F := fun u : Configuration 1 × Configuration 1 => scalarSign u.1 * scalarSign u.2
    have hRead : Measurable read :=
      (measurable_observationLeafSpin T i).prodMk (measurable_observationLeafSpin T j)
    have hF : Measurable F := (measurable_scalarSign.comp measurable_fst).mul
      (measurable_scalarSign.comp measurable_snd)
    change (∫ z, F (read z) ∂μ) = _
    rw [← integral_map hRead.aemeasurable hF.aestronglyMeasurable]
    have hLaw := continuation_pair rows rowSemigroupV3 R hR g q h₁ hq T x i j hij
    change μ.map read = _ at hLaw
    rw [hLaw]
    have hDepth : observationCommonLevel T i j ≤ d := by
      obtain ⟨P, _, hp, _⟩ := exists_observationPairPruning
        (E := VectorBrownianSample 1) (S := Configuration 1) T i j hij
      rw [← hp]
      exact P.splitLevel_le
    exact taggedScalarPair_bind R hR g _ _ (hq hDepth) x

theorem taggedScalarPairFrom_tied (R : CascadeRow 1) (p : Level) (g : Couplings 1)
    (x : Fin 1 → ℝ) :
    taggedScalarPairFrom R g p p x = taggedScalarTerminalMean R g p x ^ 2 := by
  unfold taggedScalarPairFrom
  rw [Marked.edgeEndpoint_self, integral_dirac]

theorem taggedFourSpin_at_split {d : ℕ} (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q)
    (L U : FiniteTerminalGenealogy d) (i₀ j₀ : SpinAddress L) (i₁ j₁ : SpinAddress U)
    (x : Fin 1 → ℝ) :
    (∫ z : Records (VectorBrownianSample 1) (Configuration 1) (.fork L U),
      (Paper.spinSign (spinAt (T := .fork L U) (Sum.inl i₀) z 0) * Paper.spinSign (spinAt (T := .fork L U) (Sum.inr i₁) z 0)) *
      (Paper.spinSign (spinAt (T := .fork L U) (Sum.inl j₀) z 0) * Paper.spinSign (spinAt (T := .fork L U) (Sum.inr j₁) z 0))
      ∂treeContinuation R g q (.fork L U) x) =
      (if i₀ = j₀ then 1 else taggedScalarPairFrom R g (q d) (meetLevel q i₀ j₀) x) *
      (if i₁ = j₁ then 1 else taggedScalarPairFrom R g (q d) (meetLevel q i₁ j₁) x) := by
  let rows := normalizedRowLawsV3.1
  let μ := treeContinuation R g q L x
  let ν := treeContinuation R g q U x
  let _ : IsProbabilityMeasure μ := ((rows 1 R hR).2.2.2.1 d q L).2 h₁ hq g x
  let _ : IsProbabilityMeasure ν := ((rows 1 R hR).2.2.2.1 d q U).2 h₁ hq g x
  calc
    _ = ∫ z, childScalarPair i₀ j₀ z.1 * childScalarPair i₁ j₁ z.2 ∂μ.prod ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (scalarSign (spinAt i₀ z.1) * scalarSign (spinAt i₁ z.2)) *
          (scalarSign (spinAt j₀ z.1) * scalarSign (spinAt j₁ z.2)) = _
        unfold childScalarPair
        ring
    _ = _ := by
      rw [integral_prod_mul]
      exact congrArg₂ (· * ·)
        (taggedScalarChildPair R hR g q h₁ hq L i₀ j₀ x)
        (taggedScalarChildPair R hR g q h₁ hq U i₁ j₁ x)

private theorem taggedScalarRawIntegral {d : ℕ} (R : CascadeRow 1) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (F : ScalarRecord T → ℝ) (hF : Measurable F)
    (hBound : ∀ z, |F z| ≤ 1) :
    (∫ z : RawSample 1 T, F z.2 ∂rawLaw R q T) =
      ∫ g, ∫ z, F z ∂treeContinuation R g q T 0 ∂rowRoot R := by
  let rows := normalizedRowLawsV3.1
  let K : Kernel (Couplings 1) (ScalarRecord T) :=
    ⟨fun g => treeContinuation R g q T 0,
      ((rows 1 R hR).2.2.2.1 d q T).1.comp (measurable_id.prodMk measurable_const)⟩
  let _ : IsMarkovKernel K := ⟨fun g => ((rows 1 R hR).2.2.2.1 d q T).2 h₁ hq g 0⟩
  let _ : IsProbabilityMeasure (rowRoot R) := (rows 1 R hR).1
  have hRaw : rawLaw R q T = rowRoot R ⊗ₘ K :=
    (measure_compProd_eq_bind_record (rowRoot R) K).symm
  have hIntegrable : Integrable (fun z : RawSample 1 T => F z.2) (rowRoot R ⊗ₘ K) :=
    integrable_of_unit (hF.comp measurable_snd) fun z => hBound z.2
  rw [hRaw, Measure.integral_compProd hIntegrable]
  rfl

def taggedScalarSpinMoment (D : Trial) {k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration 1) → ℝ) : ℝ :=
  ∫ z, F (fun i => spinAt (E := VectorBrownianSample 1) (G.labels i) z.2)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

theorem taggedScalarPair_trueMeet (D : Trial) (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k)
    (i j : Fin k) (hij : i ≠ j) :
    taggedScalarSpinMoment D G (fun σ => Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) =
      ∫ g, taggedScalarPairFrom (responseScalarRow D) g 0 (varianceMap D (pairMeet G (i,j))) 0
        ∂rowRoot (responseScalarRow D) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let q := varianceMap D ∘ G.level
  obtain ⟨hmono, h0, h1⟩ := varianceMap_order D hρ
  have hTop : q 0 = 1 := by simp [q, G.schedule.2.1, h1]
  have hBot : q G.depth = 0 := by simp [q, G.schedule.2.2, h0]
  have hAntitone : Antitone q := hmono.monotone.comp_antitone G.schedule.1
  let fr := childScalarPair (G.labels i) (G.labels j)
  change (∫ z : RawSample 1 G.tree, fr z.2 ∂rawLaw R q G.tree) = _
  rw [taggedScalarRawIntegral R hR q hTop hAntitone G.tree fr
    (measurable_childScalarPair G.tree _ _) (fun z => by
      unfold fr childScalarPair
      rw [abs_mul, scalarSign_abs, scalarSign_abs, one_mul])]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    have h := taggedScalarChildPair R hR g q hTop hAntitone G.tree (G.labels i) (G.labels j) 0
    have hne := fun e => hij (G.labels.injective e)
    rw [ite_eq_right hne, hBot] at h
    exact h

def taggedSecondFourSpin (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (i j : Fin k) (s : Level) : ℝ :=
  if atOriginalTag B.after (B.first, B.second) s then
    taggedScalarSpinMoment D B.after.original (fun σ =>
      (Paper.spinSign (σ (B.keep.spin i) 0) * Paper.spinSign (σ (B.keep.spin j) 0)) *
      (Paper.spinSign (σ B.first 0) * Paper.spinSign (σ B.second 0)))
  else 0

theorem taggedSecondFourSpin_oldFresh_reuse {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeometry : CanonicalAppendGeometry A)
    (i j : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (s : Level) :
    let B := A.oldFresh i b
    taggedSecondFourSpin D B i j s =
      if atOriginalTag B.after (B.first, B.second) s then
        ∫ g, taggedScalarPairFrom (responseScalarRow D) g 0
          (varianceMap D (addressMeet H.skeleton (H.skeleton.terminal j, 1)
            (choiceAddress D H.skeleton b))) 0 ∂rowRoot (responseScalarRow D)
      else 0 := by
  let B := A.oldFresh i b
  have hLb : legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
    rcases b with c | ⟨c,w⟩
    · exact Or.inl rfl
    · exact hb.2
  obtain ⟨v, hv, hFirst, hFresh, _, _⟩ := hGeometry.2.1 i b hb
  change taggedSecondFourSpin D B i j s = _
  unfold taggedSecondFourSpin
  split
  · have hSq :
        (fun σ : Fin B.arity → Configuration 1 =>
          (Paper.spinSign (σ (B.keep.spin i) 0) * Paper.spinSign (σ (B.keep.spin j) 0)) *
            (Paper.spinSign (σ B.first 0) * Paper.spinSign (σ B.second 0))) =
          (fun σ => Paper.spinSign (σ (B.keep.spin j) 0) * Paper.spinSign (σ B.second 0)) := by
      funext σ
      rw [show B.first = B.keep.spin i from hFirst]
      calc
        _ = (Paper.spinSign (σ (B.keep.spin i) 0)) ^ 2 *
            (Paper.spinSign (σ (B.keep.spin j) 0) * Paper.spinSign (σ B.second 0)) := by ring
        _ = _ := by rw [Paper.spinSign_sq, one_mul]
    rw [hSq, taggedScalarPair_trueMeet D hρ _ _ _ (hFresh.1 j)]
    rw [freshExit_old_pairMeet sameOriginalTerminal_of_contraction B _ hLb v hv B.second hFresh j]
  · rfl

private theorem taggedScalarAdvanceIntegral {d : ℕ} (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (x : Fin 1 → ℝ)
    (F : ScalarRecord T → ℝ) (hF : Measurable F) (hBound : ∀ z, |F z| ≤ 1) :
    (∫ z : ScalarRecord (.advance T), F z.2 ∂treeContinuation R g q (.advance T) x) =
      ∫ y, ∫ z, F z ∂treeContinuation R g q T y ∂edgeEndpoint R g (q (d+1)) (q d) x := by
  let rows := normalizedRowLawsV3.1
  let K : Kernel (Fin 1 → ℝ) (ScalarRecord T) :=
    ⟨fun y => treeContinuation R g q T y,
      ((rows 1 R hR).2.2.2.1 d q T).1.comp (measurable_const.prodMk measurable_id)⟩
  let _ : IsMarkovKernel K := ⟨fun y => ((rows 1 R hR).2.2.2.1 d q T).2 h₁ hq g y⟩
  let ν := edgeEndpoint R g (q (d+1)) (q d) x
  let _ : IsProbabilityMeasure ν :=
    (normalizedRowLawsV3.2.2 _ R hR).2 g _ _ x (hq (Nat.le_succ d)) |>.1
  have hMap : (treeContinuation R g q (.advance T) x).map Prod.snd = K ∘ₘ ν := by
    change (treeContinuation R g q (.advance T) x).map Prod.snd =
      (edgeEndpoint R g (q (d+1)) (q d) x).bind (fun y => treeContinuation R g q T y)
    simpa only [Function.id_comp, Measure.map_id] using
      continuation_advance_map rows R hR g q h₁ hq T x (f := id) measurable_id
  rw [← integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable, hMap,
    tagged_integral_bind_unit ν K hF hBound]
  rfl

def taggedForkOriginal {d k : ℕ} (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q)
    (h₀ : q (d+1) = 0) (L U : FiniteTerminalGenealogy d)
    (e : Fin k ≃ SpinAddress (.advance (.fork L U))) : OriginalTree k :=
  ⟨d+1, .advance (.fork L U), q, ⟨hq,h₁,h₀⟩, e⟩

theorem taggedFourSpin_onForkOriginal (D : Trial) (hρ : 0 < D.ρ) {d k : ℕ}
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q (d+1) = 0)
    (L U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (.advance (.fork L U)))
    (a b c f : Fin k) (i₀ j₀ : SpinAddress L) (i₁ j₁ : SpinAddress U)
    (ha : e a = .inl i₀) (hb : e b = .inr i₁) (hc : e c = .inl j₀) (hf : e f = .inr j₁) :
    taggedScalarSpinMoment D (taggedForkOriginal q h₁ hq h₀ L U e) (fun σ =>
      (Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0)) *
      (Paper.spinSign (σ c 0) * Paper.spinSign (σ f 0))) =
      let R := responseScalarRow D
      let t := varianceMap D ∘ q
      ∫ g, ∫ x,
        (if i₀ = j₀ then 1 else taggedScalarPairFrom R g (t d) (meetLevel t i₀ j₀) x) *
        (if i₁ = j₁ then 1 else taggedScalarPairFrom R g (t d) (meetLevel t i₁ j₁) x)
        ∂edgeEndpoint R g 0 (t d) 0 ∂rowRoot R := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let t := varianceMap D ∘ q
  let W := FiniteTerminalGenealogy.fork L U
  obtain ⟨hmono, hv0, hv1⟩ := varianceMap_order D hρ
  have htop : t 0 = 1 := by simp [t, h₁, hv1]
  have hbot : t (d+1) = 0 := by simp [t, h₀, hv0]
  have hanti : Antitone t := hmono.monotone.comp_antitone hq
  let F (z : ScalarRecord W) :=
    childScalarPair (T := W) (Sum.inl i₀) (Sum.inr i₁) z * childScalarPair (T := W) (Sum.inl j₀) (Sum.inr j₁) z
  have hMeas : Measurable F := (measurable_childScalarPair W _ _).mul
    (measurable_childScalarPair W _ _)
  have hBound (z : ScalarRecord W) : |F z| ≤ 1 := by
    unfold F childScalarPair
    simp only [abs_mul, scalarSign_abs, one_mul, le_rfl]
  unfold taggedScalarSpinMoment
  change (∫ z : RawSample 1 (.advance W),
      (scalarSign (spinAt (e a) z.2) * scalarSign (spinAt (e b) z.2)) *
      (scalarSign (spinAt (e c) z.2) * scalarSign (spinAt (e f) z.2))
      ∂rawLaw R t (.advance W)) = _
  rw [ha, hb, hc, hf]
  change (∫ z : RawSample 1 (.advance W), (F ∘ Prod.snd) z.2
    ∂rawLaw R t (.advance W)) = _
  rw [taggedScalarRawIntegral R hR t htop hanti (.advance W) (F ∘ Prod.snd)
    (hMeas.comp measurable_snd) (fun z => hBound z.2)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    change (∫ z : ScalarRecord (.advance W), F z.2
      ∂treeContinuation R g t (.advance W) 0) = _
    rw [taggedScalarAdvanceIntegral R hR g t htop hanti W 0 F hMeas hBound, hbot]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      taggedFourSpin_at_split R hR g t htop hanti L U i₀ j₀ i₁ j₁ x

theorem taggedSecondFourSpin_separate_onFork {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (b c : AddressChoice H.vertices)
    (i j : Fin k) (s : Level) {d : ℕ} (q : ℕ → Level) (h₁ : q 0 = 1)
    (hq : Antitone q) (h₀ : q (d+1) = 0)
    (L U : FiniteTerminalGenealogy d)
    (e : Fin (A.separate b c).arity ≃ SpinAddress (.advance (.fork L U)))
    (i₀ j₀ : SpinAddress L) (i₁ j₁ : SpinAddress U)
    (hTree : (A.separate b c).after.original = taggedForkOriginal q h₁ hq h₀ L U e)
    (hi : e ((A.separate b c).keep.spin i) = .inl i₀)
    (hj : e ((A.separate b c).keep.spin j) = .inr i₁)
    (hb : e (A.separate b c).first = .inl j₀)
    (hc : e (A.separate b c).second = .inr j₁) :
    let B := A.separate b c
    let R := responseScalarRow D
    let t := varianceMap D ∘ q
    taggedSecondFourSpin D B i j s =
      if atOriginalTag B.after (B.first,B.second) s then
        ∫ g, ∫ x,
          (if i₀ = j₀ then 1 else taggedScalarPairFrom R g (varianceMap D s) (meetLevel t i₀ j₀) x) *
          (if i₁ = j₁ then 1 else taggedScalarPairFrom R g (varianceMap D s) (meetLevel t i₁ j₁) x)
          ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R
      else 0 := by
  dsimp only
  unfold taggedSecondFourSpin
  split
  · rename_i hTag
    have hClock : q d = s := by
      have he := hTag.1
      rw [hTree] at he
      change meetLevel q (e (A.separate b c).first) (e (A.separate b c).second) = s at he
      rw [hb, hc] at he
      exact he
    rw [hTree, ← hClock]
    exact taggedFourSpin_onForkOriginal D hρ q h₁ hq h₀ L U e _ _ _ _
      i₀ j₀ i₁ j₁ hi hj hb hc
  · rfl

theorem selectedMoment_firstPair_oldFresh_reuse {D : Trial} {k : ℕ}
    (hρ : 0 < D.ρ) (A : ConnectedAppends D k) (a b : Fin k) (r s : Level)
    (u : A.FirstChoice) (c : AddressChoice (u.apply A.first).after.vertices)
    (hc : legalChoice D (u.apply A.first).after.skeleton c) :
    let U := u.apply A.first
    let v : A.SecondChoice u := .oldFresh U.first c
    TaggedDisconnectedV3.selectedMoment A a b r s {1,2} u v =
      if TaggedDisconnectedV3.selectedTags A r s u v then
        ∫ g, taggedScalarPairFrom (responseScalarRow D) g 0
          (varianceMap D (addressMeet U.after.skeleton (U.after.skeleton.terminal U.second,1)
            (choiceAddress D U.after.skeleton c))) 0 ∂rowRoot (responseScalarRow D)
      else 0 := by
  let U := u.apply A.first
  let v : A.SecondChoice u := .oldFresh U.first c
  let V := v.apply (A.second u)
  let mask := TaggedDisconnectedV3.selectedTags A r s u v
  have hm (hs : mask) : atOriginalTag V.after (V.first,V.second) s := hs.2
  change TaggedDisconnectedV3.selectedMoment A a b r s {1,2} u v =
    if mask then _ else 0
  by_cases hs : mask
  · rw [ite_eq_left hs]
    have hMoment := taggedSecondFourSpin_oldFresh_reuse hρ (A.second u) (A.secondGeometry u)
      U.first U.second c hc s
    change taggedSecondFourSpin D V U.first U.second s = (if
      atOriginalTag V.after (V.first,V.second) s then _ else 0) at hMoment
    rw [ite_eq_left (hm hs)] at hMoment
    rw [TaggedDisconnectedV3.selectedMoment, ite_eq_left hs, ← hMoment,
      taggedSecondFourSpin, ite_eq_left (hm hs)]
    have hOne : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    simp only [scalarPairMoment, Finset.prod_insert hOne, Finset.prod_singleton,
      taggedScalarSpinMoment]
    rfl
  · have hNo : ¬ TaggedDisconnectedV3.selectedTags A r s u v := hs
    simp only [hs, ite_false, TaggedDisconnectedV3.selectedMoment, hNo]

end SKUpper.Route
