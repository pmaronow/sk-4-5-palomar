module
public import ShortMixedAnchorReady
public import ShortMixedDoublePath
public import ShortMixedScalarSpine

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal SKSharp.Scalar

set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O] {n : ℕ}
local instance : DecidableEq (Name O) := Classical.decEq _

def anchorPredictor (D : Trial) (ht : 0<D.ρ) (p : Level) (ω : AnisotropicDisorderBrownianSample D.N) : ℝ :=
  nativeForkPredictor D ht p (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω)

theorem anchorPredictor_measurable (D : Trial) (ht : 0<D.ρ) (p : Level) : Measurable (anchorPredictor D ht p) :=
  (nativePairRead_measurable D ht p _).comp (measurable_anisotropicNativeObservation _ _ p)

theorem anchorPredictor_bound (D : Trial) (ht : 0<D.ρ) (p : Level) (ω : AnisotropicDisorderBrownianSample D.N) :
    ‖anchorPredictor D ht p ω‖≤2 := nativeForkPredictor_bound D ht p _

omit [Fintype O] in
def mixedProjectedTest (D : Trial) (G : (O → Configuration D.N) → ℝ) (j : ℕ) (M : Finset (Name O))
    (U : CompactTree (Name O)) (z : Assignment (Configuration D.N) M) : ℝ :=
  G (old (readAssignment z))*markedFluctuation D j U (readAssignment z)

omit [Fintype O] in
def mixedProjectedMoment (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (j : ℕ) (M : Finset (Name O)) (U : CompactTree (Name O)) : ℝ :=
  clippedAnchorNamed (trialCompleted D ht) D.profile.val D.s (.inl a) U M
    (mixedProjectedTest D G j M U) (anchorPredictor D ht p)

omit [Fintype O] in
theorem mixedProjectedTest_cont (D : Trial) (G : (O → Configuration D.N) → ℝ) (j : ℕ) (M : Finset (Name O))
    (T : CompactShape (Name O)) (z : Assignment (Configuration D.N) M) :
    Continuous (fun q : clocks T => mixedProjectedTest D G j M (CompactShape.realize T q) z) := by
  have hp : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  simp only [mixedProjectedTest,markedFluctuation,shareLeaf_realize]
  by_cases hs : coincide (mark j false) (mark j true) T
  · simp only [ite_eq_left hs,mul_zero,continuous_const]
  · simp only [ite_eq_right hs]
    exact continuous_const.mul (continuous_const.sub (hp.comp (continuous_sharedLevel (mark j false) (mark j true) T)))

omit [Fintype O] in
theorem mixedProjectedTest_bound (D : Trial) (G : (O → Configuration D.N) → ℝ) (j : ℕ) (M : Finset (Name O))
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) (U : CompactTree (Name O)) (z : Assignment (Configuration D.N) M) :
    ‖mixedProjectedTest D G j M U z‖≤2*C := by
  unfold mixedProjectedTest markedFluctuation
  rw [norm_mul]
  split_ifs
  · simp only [norm_zero,mul_zero]
    positivity
  · exact (mul_le_mul (hG _) (centeredDrawOverlap_bound D _ (readAssignment z (mark j false),
    readAssignment z (mark j true))) (norm_nonneg _) hC).trans_eq (mul_comm _ _)

omit [Fintype O] in
theorem mixedProjectedMoment_cont (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (j : ℕ) (M : Finset (Name O)) (T : CompactShape (Name O)) :
    Continuous (fun q : clocks T => mixedProjectedMoment D ht G p a j M (CompactShape.realize T q)) := by
  unfold mixedProjectedMoment
  exact clippedAnchorNamed_cont (trialCompleted D ht) D.profile.val D.s (.inl a) T M _
    (mixedProjectedTest_cont D G j M T) _ (anchorPredictor_measurable D ht p) (anchorPredictor_bound D ht p)

omit [Fintype O] in
theorem mixedProjectedMoment_admissible (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (j : ℕ) (M : Finset (Name O)) {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) :
    Admissible (mixedProjectedMoment D ht G p a j M) := by
  refine ⟨fun T => ?_,⟨(Fintype.card (Assignment (Configuration D.N) M):ℝ)*(2*C*2),by positivity,fun T => ?_⟩⟩
  · let _ := clockBorel T
    exact (mixedProjectedMoment_cont D ht G p a j M T).measurable
  · exact clippedAnchorNamed_bound (trialCompleted D ht) D.profile.val D.s (.inl a) T M _ _
      (mul_nonneg (by norm_num) hC) (by norm_num)
      (mixedProjectedTest_bound D G j M hC hG T) (anchorPredictor_bound D ht p)

omit [Fintype O] in
theorem mixedProjectedMoment_stable (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (j : ℕ) (M : Finset (Name O)) :
    Rearranged.Stable (mixedProjectedMoment D ht G p a j M) := by
  intro T U e
  by_cases hN : T.labels.Nodup
  · have he : mixedProjectedTest D G j M T=mixedProjectedTest D G j M U := by
      funext z
      simp only [mixedProjectedTest,markedFluctuation,e.share,e.level _ _ hN]
    unfold mixedProjectedMoment
    rw [he]
    exact clippedAnchorNamed_stable (trialCompleted D ht) D.profile.val D.s (.inl a) e M _ _
  · have hU : ¬U.labels.Nodup := e.labels ▸ hN
    simp only [mixedProjectedMoment,clippedAnchorNamed,ite_eq_right hN,ite_eq_right hU]

omit [Fintype O] in
theorem mixedProjectedMoment_ready (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (j : ℕ) (M : Finset (Name O)) {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) :
    Deletion.Ready (mixedProjectedMoment D ht G p a j M) := by
  have h := mixedProjectedMoment_admissible D ht G p a j M hC hG
  obtain ⟨B,hB,hBd⟩ := h.bdd
  exact ⟨mixedProjectedMoment_stable D ht G p a j M,h.scalar_treeMeasurable,fun _ => ⟨B,hB,fun U _ => hBd U⟩⟩

omit [Fintype O] in
theorem mixedProjectedMoment_trim (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (a : O) (j : ℕ) (M : Finset (Name O)) (keep : Name O → Prop) (hk : keep (.inl a))
    (hM : ∀ z∈M,keep z) (hm₁ : mark j false∈M) (hm₂ : mark j true∈M)
    (T U : CompactTree (Name O)) (hTo : T.orderedForks) (hTn : T.labels.Nodup) (ha : Sum.inl a∈T.labels)
    (hc : ∀ z∈M,z∈T.labels) (hU : T.trimKeep keep=some U) :
    mixedProjectedMoment D ht G p a j M T=mixedProjectedMoment D ht G p a j M U := by
  have ho := forward 0 T (Deletion.from_strict hTo)
  have hUo := T.trimKeep_forward keep 0 ho hU
  have hFacts := CompactTree.trimKeep_facts keep 0 T hTo U hU
  have hn : U.labels.Nodup := hFacts.labels.symm ▸ hTn.filter keep
  have hUa : Sum.inl a∈U.labels := hFacts.labels.symm ▸ Multiset.mem_filter.mpr ⟨ha,hk⟩
  have hCount (z : Name O) (hz : z∈M) : T.labels.count z=1 :=
    Multiset.count_eq_one_of_mem hTn (hc z hz)
  have hGeo := T.trim_pair_geometry keep U hTo (hM _ hm₁) (hM _ hm₂) (hCount _ hm₁) (hCount _ hm₂) hU
  have he : mixedProjectedTest D G j M T=mixedProjectedTest D G j M U := by
    funext z
    simp only [mixedProjectedTest,markedFluctuation,hGeo.1,hGeo.2]
  unfold mixedProjectedMoment
  rw [he,clippedAnchorNamed_eq _ _ _ _ T ho _ _ _ hTn ha,clippedAnchorNamed_eq _ _ _ _ U hUo _ _ _ hn hUa]
  exact T.anchoredNamed_onTrim (trialCompleted D ht) D.profile.val D.s (.inl a) U ho hTn ha M _ _ keep hk hM hU

end
end SKSharp.Heat.Sites
