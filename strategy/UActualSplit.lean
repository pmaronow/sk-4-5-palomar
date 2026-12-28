module
public import UActualTaylor
public import USourceRealization
public import SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper SKUpper SKUpper.Marked
open FiniteTerminalGenealogy
open scoped BigOperators ENNReal NNReal Topology Classical

namespace SKSharp
noncomputable section

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open private protectedClip from SKUpper.Assemblies.III.ActiveRowRawJet

open private ScalarOnly RestOnly SplitRawTreeTest.joined SplitRawTreeTest.separated
  isolated_original_factor scalarMoment restMoment firstJet_split
  probeProduct_scalar
  protectedClipTest protectedClip_rest from SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
open private DependsOn Separated joinTest CornerFactorization separated_pair
  local_sourceAxis_face_zero local_sourceAxis_face_one local_singleForkAppends_nonempty
  local_singleForkProbe local_probeTest_singleFork splitJet_eq local_protectedAppends_nonempty
  local_protectedProbe local_protectedClip protected_dependsOnlyOnRest local_probeTest_protected
  splitRaw cornerRow TreeRecord splitRaw_preserving restReadout probeReadout measurable_restReadout
  measurable_probeReadout readout splitRecord splitRecord_spin preserving_product_expectations
  from SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main

private theorem actualInactiveSplitValues (D : Trial) (clock : VarianceClockGeometry D)
    (x : ℝ) (X : SplitRawTreeTest D) (hX : SplitRawTreeTest.separated X) :
    (SplitRawTreeTest.joined X).value (sourceFace 0 x) = X.value x := by
  let G := X.history.original
  have hρ := clock.1.1
  have h1 (k : ℕ) : ScalarOnly (D := D) (k := k) (fun _ => 1) := fun _ _ _ => rfl
  have h2 (k : ℕ) : RestOnly (D := D) (k := k) (fun _ => 1) := fun _ _ _ => rfl
  let _ : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree) :=
    (normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 (sourceFace 0 0))).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have e₁ := isolated_original_factor hρ G x X.scalarTest X.restTest hX.1 hX.2
  have e₂ := isolated_original_factor hρ G 0 X.scalarTest (fun _ => 1) hX.1 (h2 _)
  have e₃ := isolated_original_factor hρ G x (fun _ => 1) X.restTest (h1 _) hX.2
  have e₄ := isolated_original_factor hρ G 0 (fun _ => (1 : ℝ))
    (fun _ => 1) (h1 _) (h2 _)
  change originalTestValue D (sourceFace 0 x) G (fun σ => X.scalarTest σ * X.restTest σ) =
    originalTestValue D (sourceFace 0 0) G X.scalarTest *
      originalTestValue D (sourceFace 0 x) G X.restTest
  simp only [mul_one, one_mul] at e₂ e₃ e₄
  change (∫ _w, (1 : ℝ) ∂rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree) =
    _ at e₄
  simp only [integral_const, probReal_univ, one_smul] at e₄
  rw [e₁, e₂, e₃]
  linear_combination (scalarMoment G X.scalarTest * restMoment G x X.restTest) * e₄

theorem actualMixedFirstSplit (D : Trial) (clock : VarianceClockGeometry D)
    (jets : ActualRepeatedSourceJetOn D)
    (tag : MarkedTest) (p q : Level) (horiginal : activeOriginalDomain D tag p q)
    (x : ℝ) (_hx : x ∈ Icc (0:ℝ) 1) :
    activeMixedRow D tag p q x = activeSplitCorner D tag p q [0] x false := by
  classical
  obtain ⟨B, hB⟩ := sourceRealization_at_time D clock.1.1
  have hchoices : Nonempty (realizedChoices D) := ⟨⟨B, hB⟩⟩
  let A := (Classical.choice hchoices).val
  have hA : RealizedSourceChoices D A := (Classical.choice hchoices).property
  have slope (Xs : List (SplitRawTreeTest D))
      (hp : ∀ X ∈ Xs, 0 < X.arity) (hs : ∀ X ∈ Xs, SplitRawTreeTest.separated X) :
      HasDerivWithinAt (fun t => sourceJet A (sourceFace t x) [] (Xs.map SplitRawTreeTest.joined))
        (splitSourceJet A x false [0] Xs) (Icc 0 1) 0 := by
    have hpos : ∀ X ∈ Xs.map SplitRawTreeTest.joined, 0 < X.arity := by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
      exact hp Y hY
    have h := (jets A hA (Xs.map SplitRawTreeTest.joined) hpos [] (sourceFace 0 x) 0 (by simp)).2.2
    have hzero : ((sourceFace 0 x 0 : Level) : ℝ) = 0 := by
      change (sourceParameter 0 : ℝ) = 0
      simp [sourceParameter]
    simpa only [List.nil_append, firstJet_split A x (actualInactiveSplitValues D clock x) Xs hs,
      sourceAxis_face_zero, hzero] using h
  have hunique := uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one)
  unfold activeSplitCorner chooseSourceValue
  rw [dite_eq_left hchoices]
  change derivWithin (fun t => activeRowValue D tag p q t x) (Icc 0 1) 0 = _
  cases tag with
  | oneOriginal =>
    have hchoice := singleForkAppends_nonempty hA Marked.prescribedHistoryExistenceV2 p
    simp only [dite_eq_left hchoice]
    let H := (Classical.choice hchoice).val.base
    have hH : IsSingleForkOriginal p H.original := (Classical.choice hchoice).property.1
    let X : SplitRawTreeTest D := ⟨2, H, singleForkProbe D, fun _ => 1⟩
    have hX : SplitRawTreeTest.separated X := ⟨probeProduct_scalar D 0 1, fun _ _ _ => rfl⟩
    have hd := (slope [X] (by simp [X]) (by simpa only [List.forall_mem_singleton] using hX))
    change _ = splitSourceJet A x false [0] [X]
    rw [← hd.derivWithin hunique]
    congr 1
    funext t
    rw [activeRowValue, probeTest_singleFork D p q _ H.original hH]
    simp [X, sourceJet, SplitRawTreeTest.joined, RawTreeTest.value]
  | protectedPair =>
    have hchoice := protectedAppends_nonempty hA Marked.prescribedHistoryExistenceV2 horiginal.2.2
    simp only [dite_eq_left hchoice]
    let H := (Classical.choice hchoice).val.base
    have hH : IsProtectedOriginal p q H.original := (Classical.choice hchoice).property.1
    let X : SplitRawTreeTest D := ⟨4, H, protectedProbe D, protectedClipTest D q⟩
    let Y : SplitRawTreeTest D := ⟨4, H, protectedProbe D, fun _ => 1⟩
    let Z : SplitRawTreeTest D := ⟨4, H, fun _ => 1, protectedClipTest D q⟩
    have hProbe : ScalarOnly (protectedProbe D) := probeProduct_scalar D 0 1
    have hX : SplitRawTreeTest.separated X := ⟨hProbe, protectedClip_rest D q⟩
    have hY : Y.separated := ⟨hProbe, fun _ _ _ => rfl⟩
    have hZ : Z.separated := ⟨fun _ _ _ => rfl, protectedClip_rest D q⟩
    have hd1 := slope [X] (by simp [X]) (by simpa only [List.forall_mem_singleton] using hX)
    have hd2 := slope [Y, Z] (by simp [Y, Z]) (by simpa only [List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true] using ⟨hY, hZ⟩)
    change _ = splitSourceJet A x false [0] [X] - splitSourceJet A x false [0] [Y, Z]
    rw [← (hd1.sub hd2).derivWithin hunique]
    congr 1
    funext t
    rw [activeRowValue, probeTest_protected D p q _ H.original hH]
    simp [X,Y,Z,sourceJet,SplitRawTreeTest.joined,RawTreeTest.value,protectedClip,protectedClipTest]
    left
    congr 1

private theorem local_sourceJet_deriv_face_zero {D : Trial}
    (hjet : ActualRepeatedSourceJetOn D)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => sourceJet A (sourceFace x b) moves factors)
      (sourceJet A (sourceFace a b) (moves ++ [0]) factors) (Icc 0 1) a := by
  have hd := (hjet A hA factors hpos moves (sourceFace a b) 0 hmoves).2.2
  have hpoint : ((sourceFace a b 0 : Level) : ℝ) = a := by
    change (sourceParameter a : ℝ) = a
    exact congrArg Subtype.val (Set.projIcc_of_mem _ ha)
  simpa only [local_sourceAxis_face_zero, hpoint] using hd

private theorem local_sourceJet_deriv_face_one {D : Trial}
    (hjet : ActualRepeatedSourceJetOn D)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {a b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y => sourceJet A (sourceFace a y) moves factors)
      (sourceJet A (sourceFace a b) (moves ++ [1]) factors) (Icc 0 1) b := by
  have hd := (hjet A hA factors hpos moves (sourceFace a b) 1 hmoves).2.2
  have hpoint : ((sourceFace a b 1 : Level) : ℝ) = b := by
    change (sourceParameter b : ℝ) = b
    exact congrArg Subtype.val (Set.projIcc_of_mem _ hb)
  simpa only [local_sourceAxis_face_one, hpoint] using hd

private theorem derivatives_of_representation {D : Trial}
    (jets : ActualRepeatedSourceJetOn D)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors subtracted : List (RawTreeTest D))
    (hf : ∀ X ∈ factors, 0 < X.arity) (hs : ∀ X ∈ subtracted, 0 < X.arity)
    (tag : MarkedTest) (p q : Level) (offset : ℝ)
    (hbase : ∀ a b, activeRowValue D tag p q a b = activeRowRawJet A a b factors subtracted [] + offset) :
    iteratedDerivWithin 3 (activePureRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0,0,0] ∧
      iteratedDerivWithin 2 (activeMixedRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0,1,1] := by
  let I := Icc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  let J := fun m a b => activeRowRawJet A a b factors subtracted m
  have d₀ (m : List (Fin 2)) (hm : m.length < 4) (a b : ℝ) (ha : a ∈ I) :
      HasDerivWithinAt (fun x => J m x b) (J (m ++ [0]) a b) I a :=
    (local_sourceJet_deriv_face_zero jets hA factors hf m hm ha).sub
      (local_sourceJet_deriv_face_zero jets hA subtracted hs m hm ha)
  have d₁ (m : List (Fin 2)) (hm : m.length < 4) (a b : ℝ) (hb : b ∈ I) :
      HasDerivWithinAt (fun x => J m a x) (J (m ++ [1]) a b) I b :=
    (local_sourceJet_deriv_face_one jets hA factors hf m hm hb).sub
      (local_sourceJet_deriv_face_one jets hA subtracted hs m hm hb)
  have d (a b : ℝ) (ha : a ∈ I) :
      derivWithin (fun x => activeRowValue D tag p q x b) I a = J [0] a b := by
    rw [show (fun x => activeRowValue D tag p q x b) = fun x => J [] x b + offset
      from funext fun x => hbase x b]
    exact ((d₀ [] (by decide) a b ha).add_const offset).derivWithin (hu a ha)
  have hp₁ : EqOn (derivWithin (activePureRow D tag p q) I) (fun x => J [0] x 0) I :=
    fun x hx => d x 0 hx
  have hp₂ : EqOn (iteratedDerivWithin 2 (activePureRow D tag p q) I) (fun x => J [0,0] x 0) I := by
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hp₁ (hp₁ hx)]
    exact (d₀ [0] (by decide) x 0 hx).derivWithin (hu x hx)
  have hm₁ : EqOn (activeMixedRow D tag p q) (fun x => J [0] 0 x) I := fun x _ => d 0 x h0
  have hm₂ : EqOn (derivWithin (activeMixedRow D tag p q) I) (fun x => J [0,1] 0 x) I := by
    intro x hx
    rw [derivWithin_congr hm₁ (hm₁ hx)]
    exact (d₁ [0] (by decide) 0 x hx).derivWithin (hu x hx)
  change iteratedDerivWithin 3 _ I 0 = J [0,0,0] 0 0 ∧
    iteratedDerivWithin 2 _ I 0 = J [0,1,1] 0 0
  constructor
  · rw [iteratedDerivWithin_succ, derivWithin_congr hp₂ (hp₂ h0)]
    exact (d₀ [0,0] (by decide) 0 0 h0).derivWithin (hu 0 h0)
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hm₂ (hm₂ h0)]
    exact (d₁ [0,1] (by decide) 0 0 h0).derivWithin (hu 0 h0)

private theorem originalTestValue_mul_corner {D : Trial}
    (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) (S T : SourceTest D k)
    (hS : DependsOn (Fin.natAdd (D.N-1) : Fin 2 → _) S)
    (hT : DependsOn (Fin.castAdd 2 : Fin (D.N-1) → _) T) :
    originalTestValue D (sourceFace 0 0) G (fun σ => S σ * T σ) =
      originalTestValue D (sourceFace 0 0) G S * originalTestValue D (sourceFace 0 0) G T := by
  let n := D.N - 1
  let e := splitRaw n G.tree
  let P := rawLaw (cornerRow D) G.level G.tree
  obtain ⟨μ, ν, hμ, hν, hsplit⟩ := splitRaw_preserving D clock.1.1 G.level G.tree
  have := hμ
  have := hν
  have hp : IsProbabilityMeasure P :=
    (normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 (sourceFace 0 0))).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let f (z : Couplings (n+2) × TreeRecord n G.tree) := restReadout G T z.2
  let g : TreeRecord 2 G.tree → ℝ := probeReadout G S
  have hf : Measurable f := (measurable_restReadout G T).comp measurable_snd
  have hg : Measurable g := measurable_probeReadout G S
  have hf_eq (z : Couplings (n+2) × TreeRecord (n+2) G.tree) :
      T (readout (n+2) G z.2) = f (e z).1 := by
    apply hT
    intro i j
    change readout (n+2) G z.2 i (Fin.castAdd 2 j) =
      Fin.append (readout n G ((splitRecord n G.tree) z.2).1 i) (fun _ => false) (Fin.castAdd 2 j)
    rw [Fin.append_left]
    exact congrFun (splitRecord_spin n G.tree (G.labels i) z.2).1 j
  have hg_eq (z : Couplings (n+2) × TreeRecord (n+2) G.tree) :
      S (readout (n+2) G z.2) = g (e z).2 := by
    apply hS
    intro i j
    change readout (n+2) G z.2 i (Fin.natAdd n j) =
      Fin.append (fun _ : Fin n => false) (readout 2 G ((splitRecord n G.tree) z.2).2 i) (Fin.natAdd n j)
    rw [Fin.append_right]
    exact congrFun (splitRecord_spin n G.tree (G.labels i) z.2).2 j
  change (∫ z, S (readout (n+2) G z.2) * T (readout (n+2) G z.2) ∂P) =
    (∫ z, S (readout (n+2) G z.2) ∂P) * ∫ z, T (readout (n+2) G z.2) ∂P
  simp only [hf_eq, hg_eq]
  exact preserving_product_expectations e P μ ν hsplit hp.measure_univ f g hf hg

private theorem cornerFactorization_of_normalization {D : Trial}
    (clock : VarianceClockGeometry D) : CornerFactorization D := by
  intro X hX
  exact originalTestValue_mul_corner clock X.history.original X.scalarTest X.restTest hX.1 hX.2

theorem actualOriginalProduct_zero_color {D : Trial} (clock : VarianceClockGeometry D)
    {k : ℕ} (H : HistoryTree k) (P Q : SourceTest D k)
    (hP : ∀ σ τ, (∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) → P σ = P τ)
    (hQ : ∀ σ τ, (∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) → Q σ = Q τ) :
    originalTestValue D (sourceFace 0 0) H.original (fun σ => P σ * Q σ) =
    originalTestValue D (sourceFace 0 0) H.original P *
      originalTestValue D (sourceFace 0 0) H.original Q :=
  actualInactiveSplitValues D clock 0 ⟨k,H,P,Q⟩ ⟨hP,hQ⟩

theorem actualOriginalProduct_zero_probes {D : Trial} (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) (P Q : SourceTest D k)
    (hP : ∀ σ τ, (∀ i j : _, σ i (Fin.natAdd (D.N-1) (j : Fin 2)) =
      τ i (Fin.natAdd (D.N-1) j)) → P σ = P τ)
    (hQ : ∀ σ τ, (∀ i j : _, σ i (Fin.castAdd 2 (j : Fin (D.N-1))) =
      τ i (Fin.castAdd 2 j)) → Q σ = Q τ) :
    originalTestValue D (sourceFace 0 0) G (fun σ => P σ * Q σ) =
      originalTestValue D (sourceFace 0 0) G P * originalTestValue D (sourceFace 0 0) G Q :=
  originalTestValue_mul_corner clock G P Q hP hQ

theorem actualCubicSplitCorner (D : Trial) (clock : VarianceClockGeometry D)
    (jets : ActualRepeatedSourceJetOn D)
    {tag : MarkedTest} {p q : Level} (horiginal : activeOriginalDomain D tag p q) :
    iteratedDerivWithin 3 (activePureRow D tag p q) (Icc 0 1) 0 =
        activeSplitCorner D tag p q [0,0,0] 0 false ∧
      iteratedDerivWithin 2 (activeMixedRow D tag p q) (Icc 0 1) 0 =
        activeSplitCorner D tag p q [0,1,1] 0 false := by
  have hf := cornerFactorization_of_normalization clock
  have hchoice : Nonempty (realizedChoices D) := by
    obtain ⟨A, hA⟩ := sourceRealization_at_time D clock.1.1
    exact ⟨⟨A, hA⟩⟩
  let A := (Classical.choice hchoice).val
  have hA : RealizedSourceChoices D A := (Classical.choice hchoice).property
  cases tag with
  | oneOriginal =>
    have hc := local_singleForkAppends_nonempty hA Marked.prescribedHistoryExistenceV2 p
    let H := (Classical.choice hc).val.base
    let X : SplitRawTreeTest D := ⟨2, H, local_singleForkProbe D, fun _ => 1⟩
    have hX : Separated X := separated_pair H 0 1 _ (fun _ _ _ => rfl)
    have hpos : ∀ Y ∈ [joinTest X], 0 < Y.arity := fun Y h => by
      rcases List.mem_singleton.mp h with rfl
      exact Nat.succ_pos _
    have base (a b : ℝ) :
        activeRowValue D .oneOriginal p q a b = activeRowRawJet A a b [joinTest X] [] [] + 1 := by
      rw [activeRowValue, local_probeTest_singleFork D p q _ H.original (Classical.choice hc).property.1]
      simp [activeRowRawJet, sourceJet, joinTest, RawTreeTest.value, X]
    obtain ⟨hp, hm⟩ := derivatives_of_representation jets hA [joinTest X] [] hpos
      (by simp) .oneOriginal p q 1 base
    have hj (c : Fin 2) (m : List (Fin 2)) :
        activeRowRawJet A 0 0 [joinTest X] [] (c :: m) =
          splitSourceJet A 0 false (c :: m) [X] := by
      have hz : sourceJet A (sourceFace 0 0) (c :: m) [] = 0 := by
        rw [sourceJet, differentiateSourceProduct, mul_zero]
      rw [activeRowRawJet, hz, sub_zero]
      exact (splitJet_eq A hf (c :: m) [X] (fun Y h => List.mem_singleton.mp h ▸ hX)).symm
    constructor
    · rw [hp, hj]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl
    · rw [hm, hj]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl
  | protectedPair =>
    have hc := local_protectedAppends_nonempty hA Marked.prescribedHistoryExistenceV2 horiginal.2.2
    let H := (Classical.choice hc).val.base
    let X : SplitRawTreeTest D := ⟨4, H, local_protectedProbe D, local_protectedClip D q⟩
    let Y : SplitRawTreeTest D := ⟨4, H, local_protectedProbe D, fun _ => 1⟩
    let Z : SplitRawTreeTest D := ⟨4, H, fun _ => 1, local_protectedClip D q⟩
    have hclip := protected_dependsOnlyOnRest D q
    have hX : Separated X := separated_pair H 0 1 _ hclip
    have hY : Separated Y := separated_pair H 0 1 _ (fun _ _ _ => rfl)
    have hZ : Separated Z := ⟨fun _ _ _ => rfl, hclip⟩
    have hj (m : List (Fin 2)) :
        splitSourceJet A 0 false m [X] = sourceJet A (sourceFace 0 0) m [joinTest X] :=
      splitJet_eq A hf m [X] (fun Y h => List.mem_singleton.mp h ▸ hX)
    have hs (m : List (Fin 2)) : splitSourceJet A 0 false m [Y,Z] =
        sourceJet A (sourceFace 0 0) m [joinTest Y, joinTest Z] := splitJet_eq A hf m [Y,Z] (fun W h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hY
      · exact hZ)
    have hpos : ∀ W ∈ [joinTest X], 0 < W.arity := fun W h => by
      rcases List.mem_singleton.mp h with rfl
      exact Nat.succ_pos _
    have hposs : ∀ W ∈ [joinTest Y, joinTest Z], 0 < W.arity := by
      intro W h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Nat.succ_pos _
    obtain ⟨hp, hm⟩ := derivatives_of_representation jets hA _ _ hpos hposs
      .protectedPair p q 0 (fun a b => by
        rw [activeRowValue, local_probeTest_protected D p q _ H.original (Classical.choice hc).property.1]
        simp [activeRowRawJet, sourceJet, joinTest, RawTreeTest.value, X, Y, Z])
    constructor
    · rw [hp, activeRowRawJet, ← hj, ← hs]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl
    · rw [hm, activeRowRawJet, ← hj, ← hs]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl

end
end SKSharp
