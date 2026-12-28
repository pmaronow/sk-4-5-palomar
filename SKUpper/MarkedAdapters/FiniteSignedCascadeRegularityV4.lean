module
public import SKUpper.MarkedAdapters.FiniteGaussianCellRegularityV4
public import SKUpper.MarkedAdapters.SignedFieldRankOneStepV4
public import FourPapersCommon.FiniteStateCascadeSmoothJets
public import FourPapersCommon.ExponentialAffineChange

@[expose] public section
noncomputable section
open Set
open scoped ContDiff Classical

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper SpinGlass.AT

private theorem logPartition_param_expSmooth {S : Type} [Fintype S] [Nonempty S]
    (V : S → ℝ) (U : Set (ℝ × FiniteStateField S)) :
    ExponentialSmoothOn (fun p : ℝ × FiniteStateField S => gtStateLogPartition V p.2) U := by
  let E := FiniteStateField S
  let F := gtStateLogPartition V
  let L := ContinuousLinearMap.snd ℝ ℝ E
  have hs := contDiff_gtStateLogPartition V
  have hLip : LipschitzWith 1 F :=
    finiteStateGaussianTerminalCascade_lipschitz V (fun _ => 0) (fun _ => le_rfl)
      (fun _ => 0 : ℕ → FiniteStateGaussianInput (Fin 1) →L[ℝ] E) 0
  refine ⟨fun p _ => (hs.comp contDiff_snd).contDiffAt,?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    refine ⟨|F 0|+1,1,by positivity,zero_le_one,?_⟩
    intro p _
    have hd₀ : |F p.2-F 0| ≤ ‖p.2‖ := by
      simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul,sub_zero] using hLip.norm_sub_le p.2 0
    have hd := hd₀.trans (norm_snd_le p)
    have hh := abs_add_le (F p.2-F 0) (F 0)
    rw [sub_add_cancel] at hh
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,one_mul] using
      (hh.trans (by linarith : |F p.2-F 0|+|F 0| ≤ |F 0|+1*‖p‖)).trans
        (linear_growth_le_exponential _ _ _ (abs_nonneg _) zero_le_one (norm_nonneg p))
  · obtain ⟨_,K,hK,hb⟩ := gtStateLogPartition_smooth_bounded_jets V n
    refine ⟨K^n,0,by positivity,le_rfl,?_⟩
    intro p _
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ E
    have h := norm_iteratedFDeriv_precomp_affine_le_at L 0 F p
      (by simpa [L] using hs.contDiffAt (x := p.2)) n
    simp only [zero_mul,Real.exp_zero,mul_one]
    apply (by simpa [L] using h : ‖iteratedFDeriv ℝ n (fun p : ℝ × E => F p.2) p‖ ≤
      ‖iteratedFDeriv ℝ n F p.2‖*‖L‖^n).trans
    have hnL : ‖L‖^n ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hL n
    exact (mul_le_mul (hb n (by omega) le_rfl p.2) hnL (by positivity) (by positivity)).trans_eq (mul_one _)

private theorem sourceSignedProbeAmplitude_eq_coordinate (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) (a b : Level) (t : ℝ) :
    let i := probeSite D color
    sourceSignedProbeFieldAmplitudeV4 D ζ color a b t =
      sourceSignedFieldMapV4 D ζ color a b t (EuclideanSpace.single i 1) (fun _ => true) := by
  intro i
  simp only [sourceSignedFieldMapV4, ContinuousLinearMap.comp_apply,rowGaussianEnergy_apply,
    rowGaussianDiagonal_apply,Paper.spinSign,ite_true,mul_one]
  symm
  rw [Finset.sum_eq_single i]
  · simp [sourceSignedProbeFieldAmplitudeV4,i]
  · intro j _ h
    simp [h]
  · simp

private theorem sourceSignedProbeAmplitude_contDiffOn (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) (a b : Level) (U : Set ℝ)
    (h : ContDiffOn ℝ ∞ (sourceSignedFieldMapV4 D ζ color a b) U) :
    ContDiffOn ℝ ∞ (sourceSignedProbeFieldAmplitudeV4 D ζ color a b) U := by
  let i := probeSite D color
  let σ : SourceSpin D := fun _ => true
  have h' := h.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))
  apply ((EuclideanSpace.proj σ).contDiff.comp_contDiffOn h').congr
  intro t _
  exact sourceSignedProbeAmplitude_eq_coordinate D ζ color a b t

private theorem expSmooth_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {U W : Set E} (h : ExponentialSmoothOn F U) (hw : W ⊆ U) :
    ExponentialSmoothOn F W := by
  refine ⟨fun x hx => h.smooth x (hw hx),fun r => ?_⟩
  obtain ⟨C,R,hC,hR,hb⟩ := h.bound r
  exact ⟨C,R,hC,hR,fun x hx => hb x (hw hx)⟩

theorem finiteSignedCascade_exponentialSmoothV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (G : OriginalTree k) (V : SourceSpin D → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ r > 1, ∀ j ≤ G.depth, ExponentialSmoothOn
      (fun p : ℝ × FiniteStateField (SourceSpin D) => finiteStateGaussianTerminalCascade V a
        (fun l => sourceSignedFieldMapV4 D ζ color (G.level (l+1)) (G.level l) p.1) j p.2)
        (Ioo (-r) r ×ˢ univ) := by
  let E := FiniteStateField (SourceSpin D)
  let L := fun t l => sourceSignedFieldMapV4 D ζ color (G.level (l+1)) (G.level l) t
  let F := fun j t => finiteStateGaussianTerminalCascade V a (L t) j
  obtain ⟨r,hR,hLs⟩ := finiteProfileSignedFieldMaps_smoothV4 D K tag dom ζ color G
  have hLip (j : ℕ) (t : ℝ) : LipschitzWith 1 (F j t) :=
    finiteStateGaussianTerminalCascade_lipschitz V a (fun l => (ha l).le) (L t) j
  have hBound (d : ℕ) (hd : d ≤ G.depth) :
      ∃ R > 1, ∀ j ≤ d, ExponentialSmoothOn (Function.uncurry (F j)) (Ioo (-R) R ×ˢ univ) := by
    induction d with
    | zero =>
      refine ⟨2,by norm_num,fun j hj => ?_⟩
      have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact logPartition_param_expSmooth V _
    | succ j hprev =>
      obtain ⟨R,hR',hPrev⟩ := hprev (Nat.le_of_succ_le hd)
      let r₁ := (1+min R r)/2
      let r₂ := (1+r₁)/2
      have hm : 1 < min R r := lt_min hR' hR
      have hr₁ : 1 < r₁ := by dsimp [r₁]; linarith
      have h₁ : r₁ < min R r := by dsimp [r₁]; linarith
      have hr₂ : 1 < r₂ := by dsimp [r₂]; linarith
      have h₂ : r₂ < r₁ := by dsimp [r₂]; linarith
      have hcrop₁ : Icc (-r₁) r₁ ⊆ Ioo (-min R r) (min R r) := by
        intro x hx
        exact ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 h₁⟩
      have hcrop₂ : Icc (-r₂) r₂ ⊆ Ioo (-r₁) r₁ := by
        intro x hx
        exact ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 h₂⟩
      have hI₁ : Ioo (-min R r) (min R r) ⊆ Ioo (-R) R :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      have hI₂ : Ioo (-min R r) (min R r) ⊆ Ioo (-r) r :=
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
      let ℓ := sourceSignedProbeFieldAmplitudeV4 D ζ color (G.level (j+1)) (G.level j)
      let A := sourceProbeFieldDirectionV4 D color
      let B := sourceFixedFieldMapV4 D ζ color (G.level (j+1)) (G.level j)
      let F₁ := fun t => finiteStateGaussianStep (a j) (ℓ t • A) (F j t)
      have hℓ : ContDiffOn ℝ ∞ ℓ (Ioo (-min R r) (min R r)) :=
        sourceSignedProbeAmplitude_contDiffOn D ζ color _ _ _
          ((hLs j (Nat.lt_of_succ_le hd)).mono hI₂)
      have hPrevOn := expSmooth_restrict (hPrev j le_rfl)
        (fun p hp => ⟨hI₁ hp.1,mem_univ _⟩ :
          (Ioo (-min R r) (min R r) ×ˢ (univ:Set E)) ⊆ Ioo (-R) R ×ˢ univ)
      have hInner : ExponentialSmoothOn (Function.uncurry F₁) (Ioo (-r₁) r₁ ×ˢ univ) :=
        finiteGaussianScalarAmplitudeCell_smoothV4 (F j) _ isOpen_Ioo hPrevOn (hLip j)
          (a j) (ha j) A ℓ hℓ (-r₁) r₁ hcrop₁
      have hLip₁ (t : ℝ) : LipschitzWith 1 (F₁ t) :=
        finiteStateGaussianStep_lipschitz _ (hLip j t) _ (ha j).le _
      have hOuter := finiteGaussianScalarAmplitudeCell_smoothV4 F₁ _ isOpen_Ioo hInner hLip₁
        (a j) (ha j) B (fun _ => 1) contDiffOn_const (-r₂) r₂ hcrop₂
      refine ⟨r₂,hr₂,fun i hi => ?_⟩
      rcases lt_or_eq_of_le hi with hlt | rfl
      · apply expSmooth_restrict (hPrev i (Nat.lt_succ_iff.mp hlt))
        intro p hp
        exact ⟨hI₁ (hcrop₁ (Ioo_subset_Icc_self (hcrop₂ (Ioo_subset_Icc_self hp.1)))),mem_univ _⟩
      · apply hOuter.congr
        intro p hp
        filter_upwards with y
        simp only [one_smul]
        exact (sourceSignedFieldStep_eq_rankOneSplitV4 D ζ color _ _ y.1 (a j)
          (F j y.1) (hLip j y.1) y.2).symm
  exact hBound G.depth le_rfl

end SKUpper.Marked
