module
public import SX.Lower.Statements.Mixed
import ShortMixedPrefixTrim
import PlacementRoutePrune
import KSpineOutsideTrim
import HeatTwoInternal
import ShortMixedAnchorFork
import KCompactRetimingTrim
import EnergyTrimClock

open Filter MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

set_option maxHeartbeats 1000000

namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.Placement LowerFork Cavity
open SKSharp.Thermal

variable {P : Parameters}

section ForkRead
variable {O : Type} (D : Trial) (ht : 0 < D.ρ)
@[instance_reducible] private def instDecName : DecidableEq (Name O) := Classical.decEq _
attribute [local instance] instDecName

private def nativeAt (q : Level) (ω : AnisotropicDisorderBrownianSample D.N) :
    AnisotropicObservationState D.N :=
  anisotropicNativeObservation (trialCompleted D ht) D.profile.val q ω

private theorem nativeAt_adapted (q : Level) :
    Measurable[anisotropicBrownianFiltration D.N (q : ℝ).toNNReal] (nativeAt D ht q) :=
  adapted_anisotropicNativeObservation _ _ _

private def aRead (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (ω : AnchoredOutcome D S) :
    AnisotropicDisorderBrownianSample D.N × Assignment (Configuration D.N) M :=
  (ω.1.1, fun x => anchoredSpins D S A ω x)

private def fRead (S : Spine (Name O)) (q : Level) (Q : CompactForest (Name O))
    (M : Finset (Name O)) (ω : Spine.ForkSample D.N S Q) :
    AnisotropicObservationState D.N × Assignment (Configuration D.N) M :=
  (nativeAt D ht q ω.1, fun x => readName (S.continuationShape (.fork q Q)) (S.readFork q Q ω) x)

private theorem aRead_meas (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O)) :
    Measurable (aRead D S A M) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun x =>
    anchoredSpins_measurable D S A x)

private theorem fRead_meas (S : Spine (Name O)) (q : Level) (Q : CompactForest (Name O))
    (M : Finset (Name O)) : Measurable (fRead D ht S q Q M) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork q Q))
  exact ((nativeAt_adapted D ht q).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
      |>.comp measurable_fst).prodMk
    ((measurable_of_finite (fun u : Outcome (Configuration D.N) (S.continuationShape (.fork q Q)) =>
      (fun x : M => readName (S.continuationShape (.fork q Q)) u x :
        Assignment (Configuration D.N) M))).comp (S.readFork_measurable q Q))

private theorem product_map_eq {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : α → γ × δ} {b : β → γ × δ}
    (ha : Measurable a) (hb : Measurable b)
    (h : ∀ (W : γ → ℝ) (G : δ → ℝ), Measurable W → (∀ x, ‖W x‖ ≤ 1) →
      (∫ x, W (a x).1 * G (a x).2 ∂μ) = ∫ x, W (b x).1 * G (b x).2 ∂ν) :
    μ.map a = ν.map b := by
  apply Measure.ext_prod
  intro A B hA hB
  have he (x : γ × δ) :
      (A ×ˢ B).indicator (1 : γ × δ → ℝ) x =
        A.indicator (1 : γ → ℝ) x.1 * B.indicator (1 : δ → ℝ) x.2 := by
    by_cases hx : x.1 ∈ A <;> by_cases hy : x.2 ∈ B <;> simp [hx, hy]
  have hW : Measurable (A.indicator (1 : γ → ℝ)) := measurable_const.indicator hA
  have hWB (x : γ) : ‖A.indicator (1 : γ → ℝ) x‖ ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
  have hABm : Measurable ((A ×ˢ B).indicator (1 : γ × δ → ℝ)) := measurable_const.indicator hAB
  have hh : (μ.map a).real (A ×ˢ B) = (ν.map b).real (A ×ˢ B) := by
    rw [← integral_indicator_one hAB, ← integral_indicator_one hAB,
      integral_map ha.aemeasurable hABm.aestronglyMeasurable,
      integral_map hb.aemeasurable hABm.aestronglyMeasurable]
    simp_rw [he]
    exact h _ _ hW hWB
  have hi := congrArg ENNReal.ofReal hh
  rwa [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi

private theorem integral_of_same_map {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {a : α → γ} {b : β → γ}
    (ha : Measurable a) (hb : Measurable b) (h : μ.map a = ν.map b)
    (f : γ → ℝ) (hf : Measurable f) :
    (∫ x, f (a x) ∂μ) = ∫ x, f (b x) ∂ν := by
  rw [← integral_map ha.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hb.aemeasurable hf.aestronglyMeasurable, h]

private theorem aRead_eval {T : CompactTree (Name O)} {a : Name O} {S : Spine (Name O)}
    {A : Multiset (Name O)} (hF : T.focus a = some ⟨S, A⟩) (hn : T.labels.Nodup)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ T.labels)
    (G : Assignment (Configuration D.N) M → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) (hW : Measurable W) {K : ℝ}
    (hC : ∀ ω, ‖W ω‖ ≤ K) :
    T.anchoredNamed (trialCompleted D ht) D.profile.val D.s a M G W =
      ∫ ω, W (aRead D S A M ω).1 * G (aRead D S A M ω).2 ∂anchoredLaw D ht S := by
  have hT := (T.focus_facts a ⟨S, A⟩ hF).1
  have hc (x : Name O) (hx : x ∈ M) : (S.plug (.leaf A)).labels.count x = 1 := by
    have := Multiset.count_eq_one_of_mem hn (hM x hx)
    rw [hT] at this
    convert this
  rw [CompactTree.anchoredNamed, hF, Option.elim_some,
    Spine.anchoredNamed_sideLaw _ _ _ _ _ _ _ _ hW hC hc]
  rfl

private theorem fork_prefix_law (S : Spine (Name O)) (q : Level) (Q : CompactForest (Name O))
    {a : Name O} (ha : a ∈ CompactTree.forestLabels Q) {S' : Spine (Name O)} {A : Multiset (Name O)}
    (hF : (S.plug (.fork q Q)).focus a = some ⟨S', A⟩)
    (ho : (S.plug (.fork q Q)).forward 0) (hn : (S.plug (.fork q Q)).labels.Nodup)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ (S.plug (.fork q Q)).labels) :
    (anchoredLaw D ht S').map (fun ω => (nativeAt D ht q (aRead D S' A M ω).1, (aRead D S' A M ω).2)) =
      (S.forkLaw (trialCompleted D ht) D.profile.val D.s q Q).map (fRead D ht S q Q M) := by
  let _ := anchoredLaw_probability D ht S'
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s q Q
  have hm : Measurable (fun ω => (nativeAt D ht q (aRead D S' A M ω).1, (aRead D S' A M ω).2)) := by
    have h := (nativeAt_adapted D ht q).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
    exact (h.comp (aRead_meas D S' A M).fst).prodMk (aRead_meas D S' A M).snd
  apply product_map_eq hm (fRead_meas D ht S q Q M)
  intro W G hW hB
  let w : AnisotropicDisorderBrownianSample D.N → ℝ := W ∘ nativeAt D ht q
  have hwm : Measurable[anisotropicBrownianFiltration D.N (q : ℝ).toNNReal] w :=
    hW.comp (nativeAt_adapted D ht q)
  have hwg := hwm.mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  have hc (x : Name O) (hx : x ∈ M) : (S.plug (.fork q Q)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (hM x hx)
  exact (aRead_eval D ht hF hn M hM G w hwg (fun v => hB _)).symm.trans
    (CompactTree.anchoredNamed_at_fork _ _ _ S q Q a ha ho hn M G hc w hwm (fun v => hB _))

private theorem fSpins_active (S : Spine (Name O)) (q : Level) (Q : CompactForest (Name O))
    (hn : (S.plug (.fork q Q)).labels.Nodup) (x : Name O) (hx : x ∈ CompactTree.forestLabels Q)
    (ω : Spine.ForkSample D.N S Q) :
    readName (S.continuationShape (.fork q Q)) (S.readFork q Q ω) x =
      forestReadName (Configuration D.N) (forestShapeOf Q).1 x ω.2.2 := by
  let V := S.continuationShape (.fork q Q)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [S.continuationShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hP : (forestShapeLabels (forestShapeOf Q).1).count x ≤ 1 := by
    change ((forestShapeLabels S.sideShape + (forestShapeLabels (forestShapeOf Q).1 + 0))).count x ≤ 1 at hV
    simp only [Multiset.add_zero, Multiset.count_add] at hV
    omega
  have hx' : x ∈ forestShapeLabels (forestShapeOf Q).1 := by
    rw [← labels_realizeForest _ (forestShapeOf Q).2, realize_forestShapeOf]
    exact hx
  obtain ⟨u,hu⟩ := occursForest_exists x (forestShapeOf Q).1 ω.2.2 hx'
  exact (readName_of_occurs V (S.readFork q Q ω) x hV (.inr (.inl hu))).trans
    (readName_of_occurs (.fork (forestShapeOf Q).1) ω.2.2 x hP hu).symm

private theorem fSpins_exterior (S : Spine (Name O)) (q : Level) (Q : CompactForest (Name O))
    (hn : (S.plug (.fork q Q)).labels.Nodup) {x : Name O}
    (hx : x ∈ S.labels) (ω : Spine.ForkSample D.N S Q) :
    readName (S.continuationShape (.fork q Q)) (S.readFork q Q ω) x =
      S.readSide ω.2.1 x := by
  let V := S.continuationShape (.fork q Q)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [S.continuationShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    change ((forestShapeLabels S.sideShape + (forestShapeLabels (forestShapeOf Q).1 + 0))).count x ≤ 1 at hV
    simp only [Multiset.add_zero, Multiset.count_add] at hV
    omega
  have hx' : x ∈ forestShapeLabels S.sideShape := by
    rw [Spine.sideShape_labels]
    exact hx
  obtain ⟨u,hu⟩ := occursForest_exists x S.sideShape ω.2.1 hx'
  exact (readName_of_occurs V (S.readFork q Q ω) x hV (.inl hu)).trans
    (readName_of_occurs (.fork S.sideShape) ω.2.1 x hS hu).symm

end ForkRead

section Square
variable {X : Sample P} {s : History.Word}
@[instance_reducible] private def instDecMix : DecidableEq (MixName s) := Classical.decEq _
attribute [local instance] instDecMix

private theorem mem_labels_of_focus' {Y : Type} (T : CompactTree Y) (x : Y) {G}
    (h : T.focus x = some G) : x ∈ T.labels := by
  by_contra hn
  have h0 := (T.focus_none x).mpr hn
  rw [h] at h0
  cases h0

private theorem mixG_side (X : Sample P) (hX : X.Charts) (s : History.Word) (x : ℝ)
    (f g : MixOld s → Configuration X.D.N)
    (h : ∀ o ∈ mixSide s, f (Sum.inl o) = g (Sum.inl o)) :
    X.mixG s x f = X.mixG s x g := by
  apply hX.ignore s x (f ∘ jointInclusion (JointName s.length)) (g ∘ jointInclusion (JointName s.length))
  intro o h1 h2
  apply h o
  rcases o with ⟨a, b⟩
  cases a with
  | none => cases b <;> simp_all
  | some i => simp [mixSide]

private def sideNames (s : History.Word) : Finset (MixName s) :=
  (mixSide s).image (fun o => Sum.inl (Sum.inl o))

private def obsNames (B : MixRow X s) : Finset (MixName s) :=
  insert (B.current false) (insert (B.current true) (sideNames s))

private theorem side_obs (B : MixRow X s) {o : JointName s.length} (ho : o ∈ mixSide s) :
    (Sum.inl (Sum.inl o) : MixName s) ∈ obsNames B :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ho))

private theorem cur_obs (B : MixRow X s) (b : Bool) : B.current b ∈ obsNames B := by
  cases b
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private def sqG (X : Sample P) (B : MixRow X s)
    (v : AnisotropicObservationState X.D.N × Assignment (Configuration X.D.N) (obsNames B)) : ℝ :=
  (X.mixG s B.x (old (readAssignment v.2)))^2 *
    (centeredDrawOverlap X.D B.p (readAssignment v.2 (B.current false), readAssignment v.2 (B.current true)) -
      nativeForkPredictor X.D X.ht.1 B.p v.1)^2

private theorem sqG_meas (X : Sample P) (B : MixRow X s) : Measurable (sqG X B) := by
  let G := fun a : Assignment (Configuration X.D.N) (obsNames B) => X.mixG s B.x (old (readAssignment a))
  let Y := fun a : Assignment (Configuration X.D.N) (obsNames B) =>
    centeredDrawOverlap X.D B.p (readAssignment a (B.current false), readAssignment a (B.current true))
  exact (((measurable_of_finite G).comp measurable_snd).pow_const 2).mul
    ((((measurable_of_finite Y).comp measurable_snd).sub
      ((nativePairRead_measurable X.D X.ht.1 B.p (centeredDrawOverlap X.D B.p)).comp
        measurable_fst)).pow_const 2)

private theorem square_fork (X : Sample P) (hX : X.Charts) (B : MixRow X s) (C : MixPanel B)
    (σ : Times) (F : MixFocus C σ) (S : Spine (MixName s)) (Df : CompactForest (MixName s))
    (hT : C.tree σ = S.plug (.fork B.p Df))
    (hside : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ S.labels)
    (ha : F.label ∈ CompactTree.forestLabels Df)
    (hcur : ∀ b, B.current b ∈ CompactTree.forestLabels Df)
    (hn : (C.tree σ).labels.Nodup) (ho : (C.tree σ).forward 0) :
    (∫ w, (F.H w)^2 ∂F.μ) =
      ∫ z, (X.mixG s B.x (fun o => S.readSide z.2.1 (Sum.inl o)))^2 *
        (forkResidual X.D X.ht.1 B.p Df (B.current false) (B.current true) (z.1, z.2.2))^2
        ∂S.forkLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s B.p Df := by
  rw [hT] at hn ho
  have hF : (S.plug (.fork B.p Df)).focus F.label = some ⟨F.stem, F.last⟩ := hT ▸ F.focus
  let M := obsNames B
  have hM : ∀ x ∈ M, x ∈ (S.plug (.fork B.p Df)).labels := by
    intro x hx
    simp only [M, obsNames, sideNames, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨o, ho', rfl⟩
    · exact S.mem_plug _ (hcur false)
    · exact S.mem_plug _ (hcur true)
    · rw [Spine.plug_labels]
      exact Multiset.mem_add.mpr (Or.inl (hside o ho'))
  let f := fun ω : AnchoredOutcome X.D F.stem =>
    (nativeAt X.D X.ht.1 B.p (aRead X.D F.stem F.last M ω).1, (aRead X.D F.stem F.last M ω).2)
  have hm : Measurable f := by
    have h := (nativeAt_adapted X.D X.ht.1 B.p).mono ((anisotropicBrownianFiltration X.D.N).le _) le_rfl
    exact (h.comp (aRead_meas X.D F.stem F.last M).fst).prodMk (aRead_meas X.D F.stem F.last M).snd
  have E := fork_prefix_law X.D X.ht.1 S B.p Df ha hF ho hn M hM
  calc
    _ = ∫ ω, sqG X B (f ω) ∂anchoredLaw X.D X.ht.1 F.stem := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      have hr : ∀ x ∈ M, readAssignment (f ω).2 x = anchoredSpins X.D F.stem F.last ω x := by
        intro x hx
        rw [read_mem _ hx]
        rfl
      have hG : X.mixG s B.x (old (F.spins ω)) = X.mixG s B.x (old (readAssignment (f ω).2)) := by
        apply mixG_side X hX s B.x
        intro o ho'
        exact (hr _ (side_obs B ho')).symm
      change (X.mixG s B.x (old (F.spins ω)) *
        ((overlap X.D.N (F.spins ω (B.current false)) (F.spins ω (B.current true)) -
          expectedSelfOverlap X.D B.p) - anchorPredictor X.D X.ht.1 B.p ω.1.1))^2 = _
      unfold sqG
      rw [hG, hr _ (cur_obs B false), hr _ (cur_obs B true)]
      unfold centeredDrawOverlap
      rw [mul_pow]
      rfl
    _ = ∫ ω, sqG X B (fRead X.D X.ht.1 S B.p Df M ω)
          ∂S.forkLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s B.p Df :=
      integral_of_same_map hm (fRead_meas X.D X.ht.1 S B.p Df M) E _ (sqG_meas X B)
    _ = _ := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      have hr : ∀ x ∈ M, readAssignment (fRead X.D X.ht.1 S B.p Df M ω).2 x =
          readName (S.continuationShape (.fork B.p Df)) (S.readFork B.p Df ω) x := by
        intro x hx
        rw [read_mem _ hx]
        rfl
      have hG : X.mixG s B.x (old (readAssignment (fRead X.D X.ht.1 S B.p Df M ω).2)) =
          X.mixG s B.x (fun o => S.readSide ω.2.1 (Sum.inl o)) := by
        apply mixG_side X hX s B.x
        intro o ho'
        change readAssignment _ _ = _
        rw [hr _ (side_obs B ho'), fSpins_exterior X.D S B.p Df hn (hside o ho') ω]
      unfold sqG
      rw [hG, hr _ (cur_obs B false), hr _ (cur_obs B true),
        fSpins_active X.D S B.p Df hn _ (hcur false) ω, fSpins_active X.D S B.p Df hn _ (hcur true) ω]
      rfl

end Square

section Comb
variable {Y Z : Type}

private theorem comb_append (A B : Observations Y) : comb (A ++ B) = (comb A).attach (comb B) := by
  induction A with
  | nil => rfl
  | cons o A ih =>
    obtain ⟨q, c, d⟩ := o
    simp only [List.cons_append, comb, Spine.attach, ih]

private theorem twig_keep (keep : Y → Prop) (x : Y) (h : keep x) :
    (CompactTree.twig x).trimKeep keep = some (CompactTree.twig x) := by
  simp [CompactTree.twig, CompactTree.trimKeep, h]

private theorem twig_drop (keep : Y → Prop) (x : Y) (h : ¬ keep x) :
    (CompactTree.twig x).trimKeep keep = none := by
  simp [CompactTree.twig, CompactTree.trimKeep, h]

private theorem comb_trimSide (keep : Y → Prop) : ∀ (A : Observations Y),
    (∀ o ∈ A, keep o.2.1 ∧ keep o.2.2) → (comb A).trimSide keep = comb A
  | [], _ => rfl
  | (q, c, d) :: A, h => by
    have h1 := h (q, c, d) List.mem_cons_self
    have ih := comb_trimSide keep A (fun o ho => h o (List.mem_cons_of_mem _ ho))
    have hL : CompactForest.trimKeep keep
        (.cons (CompactTree.twig c) (.cons (CompactTree.twig d) .nil)) =
        .cons (CompactTree.twig c) (.cons (CompactTree.twig d) .nil) := by
      simp only [CompactForest.trimKeep, twig_keep keep c h1.1, twig_keep keep d h1.2]
    simp only [comb, Spine.trimSide, hL, ih]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; simp_all)

variable (n : ℕ)

private def combEquiv (e : Y → Z) : (B : Observations Y) →
    Spine.SideOutcome n (comb B) ≃ᵐ Spine.SideOutcome n (comb (renameObservations e B))
  | [] => MeasurableEquiv.refl _
  | (_, _, _) :: B =>
    (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.refl _).prodCongr (combEquiv e B))

private theorem combEquiv_occurs (e : Y → Z) (he : Function.Injective e) (y : Y)
    (u : Configuration n) : ∀ (B : Observations Y) (z : Spine.SideOutcome n (comb B)),
    occursForest (e y) u (comb (renameObservations e B)).sideShape (combEquiv n e B z) ↔
      occursForest y u (comb B).sideShape z
  | [], _ => Iff.rfl
  | (q, c, d) :: B, z => by
    have ih := combEquiv_occurs e he y u B z.2.2
    change (occurs (e y) u (.fork (forestShapeOf (CompactForest.cons (CompactTree.twig (e c))
        (CompactForest.cons (CompactTree.twig (e d)) CompactForest.nil))).1) z.1 ∨
      (occurs (e y) u (.fork (forestShapeOf (CompactForest.nil : CompactForest Z)).1) z.2.1 ∨
      occursForest (e y) u (comb (renameObservations e B)).sideShape (combEquiv n e B z.2.2))) ↔
      (occurs y u (.fork (forestShapeOf (CompactForest.cons (CompactTree.twig c)
        (CompactForest.cons (CompactTree.twig d) CompactForest.nil))).1) z.1 ∨
      (occurs y u (.fork (forestShapeOf (CompactForest.nil : CompactForest Y)).1) z.2.1 ∨
        occursForest y u (comb B).sideShape z.2.2))
    rw [ih]
    simp [occurs, occursForest, forestShapeOf, shapeOf, CompactTree.twig, he.eq_iff]

private theorem readName_of_iff {X' Y' S : Type} [Inhabited S] (t : CompactShape X')
    (t' : CompactShape Y') (z : Outcome S t) (z' : Outcome S t') (x : X') (x' : Y')
    (h : ∀ u, occurs x' u t' z' ↔ occurs x u t z) : readName t' z' x' = readName t z x := by
  have hp : (fun u => occurs x' u t' z') = (fun u => occurs x u t z) :=
    funext fun u => propext (h u)
  have key : ∀ (P Q : S → Prop) (_ : P = Q) (h1 : ∃ u, P u) (h2 : ∃ u, Q u),
      Classical.choose h1 = Classical.choose h2 := by
    intro P Q hPQ h1 h2
    subst hPQ
    rfl
  unfold readName
  by_cases hx : ∃ u, occurs x u t z
  · have hx' : ∃ u, occurs x' u t' z' := hx.imp fun u hu => (h u).2 hu
    rw [dite_eq_left hx, dite_eq_left hx']
    exact key _ _ hp hx' hx
  · rw [dite_eq_right hx, dite_eq_right (fun h' => hx (h'.imp fun u hu => (h u).1 hu))]

private theorem combEquiv_read (e : Y → Z) (he : Function.Injective e) (y : Y)
    (B : Observations Y) (z : Spine.SideOutcome n (comb B)) :
    (comb (renameObservations e B)).readSide (combEquiv n e B z) (e y) = (comb B).readSide z y :=
  readName_of_iff _ _ _ _ _ _ (fun u => combEquiv_occurs n e he y u B z)

private theorem combEquiv_kernel (D : Trial) (e : Y → Z) : ∀ B : Observations Y,
    ((comb B).trialSideKernel D).map (combEquiv D.N e B) =
      (comb (renameObservations e B)).trialSideKernel D
  | [] => by
    change (ProbabilityTheory.Kernel.const _ (Measure.dirac ())).map id =
      ProbabilityTheory.Kernel.const _ (Measure.dirac ())
    rw [Kernel.map_id]
  | (q, c, d) :: B => by
    have ih := combEquiv_kernel D e B
    let _ := (comb B).trialSideKernel_markov D
    let L : CompactForest Y := .cons (CompactTree.twig c) (.cons (CompactTree.twig d) .nil)
    let L' : CompactForest Z := .cons (CompactTree.twig (e c)) (.cons (CompactTree.twig (e d)) .nil)
    let N : CompactForest Y := .nil
    let N' : CompactForest Z := .nil
    let _ := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
    let _ := trialPathForest_markov D q (forestShapeOf N).1 (forestShapeOf N).2
    change (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ×ₖ
      (trialPathForest D q (forestShapeOf N).1 (forestShapeOf N).2 ×ₖ (comb B).trialSideKernel D)).map
      (Prod.map id (Prod.map id (combEquiv D.N e B))) =
      trialPathForest D q (forestShapeOf L').1 (forestShapeOf L').2 ×ₖ
        (trialPathForest D q (forestShapeOf N').1 (forestShapeOf N').2 ×ₖ
        (comb (renameObservations e B)).trialSideKernel D)
    rw [← ih, ← Kernel.map_prod_map _ _ measurable_id
      (measurable_id.prodMap (combEquiv D.N e B).measurable),
      ← Kernel.map_prod_map _ _ measurable_id (combEquiv D.N e B).measurable,
      Kernel.map_id, Kernel.map_id]
    rfl

end Comb

section Side
variable {X : Sample P} {s : History.Word}
@[instance_reducible] private def instDecMix' : DecidableEq (MixName s) := Classical.decEq _
attribute [local instance] instDecMix'

private abbrev incl (s : History.Word) : Name (JointName s.length) → MixName s :=
  renameObserved (jointInclusion (JointName s.length))

private abbrev obs (X : Sample P) (s : History.Word) (x : ℝ) : Observations (MixName s) :=
  renameObservations (incl s) (jointPast (X.past s x))

private theorem rawPrefix_comb (X : Sample P) (s : History.Word) (e : Bool) (x : ℝ)
    (ω : SKUpper.Sample X.D) :
    rawPrefixRead X.D (comb (obs X s x)) (fun w => (X.mixG s x w)^2) ω =
      X.sidePower s e 2 x ω := by
  let B := jointPast (X.past s x)
  let E := combEquiv X.D.N (incl s) B
  have hinj : Function.Injective (incl s) :=
    renameObserved_injective (jointInclusion (JointName s.length)).injective
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) (comb (obs X s x)).sideShape
  unfold rawPrefixRead Sample.sidePower jointSideAverage
  rw [← combEquiv_kernel X.D (incl s) B, Kernel.map_apply _ E.measurable,
    integral_map E.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun z => ?_)
  change (X.test s x (fun a => (comb (obs X s x)).readSide (E z) (incl s (Sum.inl a))))^2 =
    |X.test s x (fun a => (comb B).readSide z (Sum.inl a))|^2
  rw [sq_abs]
  congr 2
  funext a
  exact combEquiv_read X.D.N (incl s) hinj (Sum.inl a) B z

private def keepK (s : History.Word) (z : MixName s) : Prop :=
  z ∈ insert (Sum.inl (mixMoving s false)) (sideNames s)

private theorem sharedLevel_self {Y : Type} (x : Y) (T : CompactTree Y) (h : x ∈ T.labels) :
    T.sharedLevel x x = 1 := by
  induction T using CompactTree.rec
    (motive_2 := fun cs => ∀ q, x ∈ CompactTree.forestLabels cs →
      CompactTree.sharedLevelForest x x q cs = 1) with
  | leaf A => rfl
  | fork q cs ih => exact ih q h
  | nil =>
    rename_i h
    exact absurd h (Multiset.notMem_zero x)
  | cons t ts iht ihts =>
    rename_i q h
    simp only [CompactTree.sharedLevelForest]
    split_ifs with hx
    · exact iht hx.1
    · apply ihts q
      have h' : x ∈ t.labels + CompactTree.forestLabels ts := h
      rcases Multiset.mem_add.mp h' with h1 | h1
      · exact absurd ⟨h1, h1⟩ hx
      · exact h1

private theorem side_trim_comb (X : Sample P) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (hcl : C.clean σ) (hO : (C.tree σ).orderedForks)
    (S : Spine (MixName s)) (Df : CompactForest (MixName s))
    (hT : C.tree σ = S.plug (.fork B.p Df))
    (hside : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ S.labels) (hn : (C.tree σ).labels.Nodup)
    (hm : (Sum.inl (mixMoving s false) : MixName s) ∈ CompactTree.forestLabels Df) :
    S.trimSide (keepK s) = comb (obs X s B.x) := by
  let mf : MixName s := Sum.inl (mixMoving s false)
  let mt : MixName s := Sum.inl (mixMoving s true)
  have hkf : keepK s mf := Finset.mem_insert_self _ _
  have hkt : ¬ keepK s mt := by
    simp [keepK, mt, mixMoving, sideNames, mixSide]
  have hka (b : Bool) : ¬ keepK s (Sum.inl (Sum.inr b)) := by
    simp [keepK, mixMoving, sideNames]
  have hobs : ∀ o ∈ obs X s B.x, keepK s o.2.1 ∧ keepK s o.2.2 := by
    intro o ho
    simp only [obs, renameObservations, List.mem_map, jointPast, List.mem_ofFn] at ho
    obtain ⟨o', ⟨i, rfl⟩, rfl⟩ := ho
    simp [keepK, sideNames, mixSide, jointInclusion]
  have hpair : (Scalar.scalarPairTree mf mt B.q).trimKeep (keepK s) = some (CompactTree.twig mf) := by
    simp only [Scalar.scalarPairTree, CompactTree.trimKeep, CompactForest.trimKeep,
      twig_keep _ _ hkf, twig_drop _ _ hkt]
  obtain ⟨Y, hroot, hY⟩ : ∃ Y : MixTree s, B.root = (comb (obs X s B.x)).plug Y ∧
      Y.trimKeep (keepK s) = some (CompactTree.twig mf) := by
    unfold MixRow.root Sample.mixRoot
    cases hag : B.aug
    · exact ⟨Scalar.scalarPairTree mf mt B.q, rfl, hpair⟩
    · refine ⟨(comb [(B.p, Sum.inl (Sum.inr false), Sum.inl (Sum.inr true))]).plug
        (Scalar.scalarPairTree mf mt B.q), ?_, ?_⟩
      · simp only [ite_true, combTree, Spine.pairChart, jointAugment, comb_append, Spine.attach_plug]
        rfl
      · simp only [comb, Spine.plug, CompactForest.append, CompactTree.trimKeep, CompactForest.trimKeep,
          twig_drop _ _ (hka false), twig_drop _ _ (hka true), hpair]
  have hR : B.root.trimKeep (keepK s) = some ((comb (obs X s B.x)).plug (CompactTree.twig mf)) := by
    rw [hroot, Spine.trim_side_plug _ _ _ _ hY, comb_trimSide _ _ hobs]
  have hslots : ∀ z ∈ C.slots, ¬ keepK s z.1 := by
    intro z hz
    have hz' : z.1 ∈ C.slots.map Prod.fst := List.mem_map.mpr ⟨z, hz, rfl⟩
    rw [C.fresh] at hz'
    simp only [marks, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hz'
    rcases hz' with h | h | h | h <;> rw [h] <;> simp [keepK, mark, sideNames, mixMoving]
  have hTT : (C.tree σ).trimKeep (keepK s) =
      some ((comb (obs X s B.x)).plug (CompactTree.twig mf)) := by
    change (C.R.tree.retimeClocks σ).trimKeep (keepK s) = _
    rw [CompactTree.retime_trim, route_prune hslots C.mem, hR, Option.map_some,
      CompactTree.retime_eq_of_fixed]
    intro u hu
    apply hcl.1 u
    unfold MixPanel.fixed
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (CompactTree.trimKeep_forkNodes _ _ _ hR hu))
  have hnT := hn
  rw [hT, Spine.plug_labels] at hnT
  have hnF : (CompactTree.fork B.p Df).labels.Nodup := (Multiset.nodup_add.mp hnT).2.1
  have hdis := (Multiset.nodup_add.mp hnT).2.2
  have hk : ∀ z ∈ (CompactTree.fork B.p Df).labels, keepK s z ↔ z = mf := by
    intro z hz
    constructor
    · intro hz'
      rcases Finset.mem_insert.mp hz' with h | h
      · exact h
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
        exact absurd hz (Multiset.disjoint_left.mp hdis (hside o ho))
    · rintro rfl
      exact hkf
  have hTT' : (C.tree σ).trimKeep (keepK s) = some ((S.trimSide (keepK s)).plug (CompactTree.twig mf)) := by
    rw [hT]
    apply Spine.trim_side_plug
    exact CompactTree.trimKeep_one_selected (.fork B.p Df) (Cubic.plug_ordered S _ (hT ▸ hO)) hnF mf hm
      (keepK s) hk
  have hEq := Option.some.inj (hTT'.symm.trans hTT)
  have hL := CompactTree.trimKeep_labels (keepK s) (C.tree σ)
  rw [hTT, Option.elim_some] at hL
  have hnU : ((comb (obs X s B.x)).plug (CompactTree.twig mf)).labels.Nodup := by
    rw [hL]
    exact hn.filter _
  have hnU' : ((S.trimSide (keepK s)).plug (CompactTree.twig mf)).labels.Nodup := hEq ▸ hnU
  have hmem : mf ∈ (CompactTree.twig mf).labels := by
    change mf ∈ (mf ::ₘ 0 : Multiset (MixName s))
    exact Multiset.mem_cons_self _ _
  have h1 := Spine.focus_plug mf (S.trimSide (keepK s)) (mf ::ₘ 0) (Multiset.mem_cons_self _ _)
    ((S.trimSide (keepK s)).omitsOutside_of_plug_nodup _ hnU' hmem)
  have h2 := Spine.focus_plug mf (comb (obs X s B.x)) (mf ::ₘ 0) (Multiset.mem_cons_self _ _)
    ((comb (obs X s B.x)).omitsOutside_of_plug_nodup _ hnU hmem)
  have hEq' : (S.trimSide (keepK s)).plug (.leaf (mf ::ₘ 0)) =
      (comb (obs X s B.x)).plug (.leaf (mf ::ₘ 0)) := hEq
  rw [hEq', h2] at h1
  exact (congrArg LeafFocus.stem (Option.some.inj h1)).symm

private theorem root_has_moving (B : MixRow X s) :
    (Sum.inl (mixMoving s false) : MixName s) ∈ B.root.labels := by
  unfold MixRow.root Sample.mixRoot combTree Spine.pairChart
  apply Spine.mem_plug
  change (Sum.inl (mixMoving s false) : MixName s) ∈
    (Sum.inl (mixMoving s false) ::ₘ 0) + ((Sum.inl (mixMoving s true) ::ₘ 0) + 0)
  simp

private theorem mix_main (X : Sample P) {c : ℕ} (hX : X.Charts) (hPD : X.MixPanelData c)
    (hFork : X.MixFork) (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ) : (∫ w, (F.H w)^2 ∂F.μ) = B.A := by
  have hV : C.Valid σ := (hPD s B C).2.2.2 σ F.live
  obtain ⟨S, Df, hT, hside, hthr, hcur, hsep⟩ := hFork s B C σ F.live
  have hn : (C.tree σ).labels.Nodup := hV.unique
  have hO : (C.tree σ).orderedForks := hV.strict.2
  have ho : (C.tree σ).forward 0 := Sites.forward 0 _ (Deletion.from_strict hO)
  have hlab : F.label ∈ (C.tree σ).labels := mem_labels_of_focus' _ _ F.focus
  have ha : F.label ∈ CompactTree.forestLabels Df := (hthr _ hlab).mp F.through
  let mf : MixName s := Sum.inl (mixMoving s false)
  have hmT : mf ∈ (C.tree σ).labels := by
    change mf ∈ (C.R.tree.retimeClocks σ).labels
    rw [CompactTree.retime_labels, route_names C.mem]
    exact Multiset.mem_add.mpr (Or.inr (root_has_moving B))
  have hmD : mf ∈ CompactTree.forestLabels Df := by
    apply (hthr _ hmT).mp
    change B.p ≤ (C.tree σ).sharedLevel mf mf
    rw [sharedLevel_self mf _ hmT]
    exact unitInterval.le_one B.p
  rw [square_fork X hX B C σ F S Df hT hside ha hcur hn ho]
  have hnT := hn
  rw [hT, Spine.plug_labels] at hnT
  have hnS : S.labels.Nodup := (Multiset.nodup_add.mp hnT).1
  have hnF : (CompactTree.forestLabels Df).Nodup := (Multiset.nodup_add.mp hnT).2.1
  obtain ⟨_, hS, _, hP⟩ := (S.clockOrdered_plug 0 (.fork B.p Df)).mp (hT ▸ ho)
  have hc (b : Bool) : (forestShapeLabels (forestShapeOf Df).1).count (B.current b) = 1 := by
    rw [← labels_realizeForest _ (forestShapeOf Df).2, realize_forestShapeOf]
    exact Multiset.count_eq_one_of_mem hnF (hcur b)
  rw [S.forkResidual_square_path X.D X.ht.1 hS B.p Df hP _ _ hsep (hc false) (hc true)
    (fun v => (X.mixG s B.x (fun o => S.readSide v (Sum.inl o)))^2)]
  let R : Finset (MixOld s) := (mixSide s).image Sum.inl
  have hG : ∀ f g : MixOld s → Configuration X.D.N, (∀ o ∈ R, f o = g o) →
      (fun w => (X.mixG s B.x w)^2) f = (fun w => (X.mixG s B.x w)^2) g := by
    intro f g h
    exact congrArg (· ^ 2) (mixG_side X hX s B.x f g (fun o ho => h _ (Finset.mem_image_of_mem _ ho)))
  have hR : ∀ o ∈ R, (Sum.inl o : MixName s) ∈ S.labels := by
    intro o ho
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ho
    exact hside a ha'
  have hK : ∀ o ∈ R, keepK s (Sum.inl o) := by
    intro o ho
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha')
  have htrim := rawPrefixRead_trim X.D X.ht.1 S hS (fun w => (X.mixG s B.x w)^2) R hG hR hnS
    (keepK s) hK
  have hside' := side_trim_comb X B C σ F.live.1 hO S Df hT hside hn hmD
  unfold MixRow.A Sample.mixVariance
  apply integral_congr_ae
  filter_upwards [htrim] with ω hω
  change rawPrefixRead X.D S (fun w => (X.mixG s B.x w)^2) ω * _ = _
  rw [hω, hside', rawPrefix_comb X s B.e B.x ω]
  rfl

end Side

end
end SKSharp.Low

namespace SKSharp.Lower.Proofs

public theorem MixedSquare : SKSharp.Low.MixedSquareStatement := by
  intro _ P c X hX hPD hFork _ s B C σ F
  exact SKSharp.Low.mix_main X hX hPD hFork s B C σ F

end SKSharp.Lower.Proofs
