module
public import LowerWindowMean
public import Maximum
public import Release
public import SKUpper.Assemblies.V.OrderedWindowIdentityCompleteV2

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper

namespace SKSharp.Path
noncomputable section

private theorem dirac_support_sub (q : Level) :
    (Measure.dirac q).support ⊆ ({q} : Set Level) := by
  refine Measure.support_subset_of_isClosed isClosed_singleton ?_
  rw [mem_ae_iff]
  rw [Measure.dirac_apply' _ (isClosed_singleton.isOpen_compl.measurableSet)]
  simp

theorem laterWindow_core {π : ProbabilityMeasure Level} {q : Level}
    (hs : ∀ z ∈ (π : Measure Level).support, q ≤ z) :
    windowCoreLevel (diracProba q) π q :=
  ⟨fun _z hz => le_of_eq (dirac_support_sub q hz),hs⟩

theorem earlierWindow_core {π : ProbabilityMeasure Level} {q : Level}
    (hs : ∀ z ∈ (π : Measure Level).support, z ≤ q) :
    windowCoreLevel π (diracProba q) q :=
  ⟨hs,fun z hz => le_of_eq (show z = q from dirac_support_sub q hz).symm⟩

theorem laterWindow_upper (D : Trial) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (q : Level)
    (hs : ∀ z ∈ (π : Measure Level).support, q ≤ z) :
    ∀ᵐ ω : Point D ∂law D,
      selfOverlap D q ω ≤
        (∫ z, expectedSelfOverlap D z ∂(π : Measure Level)) +
          physicalProjection D q (windowScore D (π : Measure Level)) ω :=
  ((orderedWindowIdentityOrderedFlankIdentityNative_of_spinMomentsBrackets native.spin
    D hN hβ hρ).2 (diracProba q) π q (laterWindow_core hs)).2.2.1

theorem earlierWindow_identity (D : Trial) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (q : Level)
    (hs : ∀ z ∈ (π : Measure Level).support, z ≤ q) :
    ∀ᵐ ω : Point D ∂law D,
      windowFlankDistance D (π : Measure Level) q ω =
        selfOverlap D q ω -
          (∫ z, expectedSelfOverlap D z ∂(π : Measure Level)) -
            physicalProjection D q (windowScore D (π : Measure Level)) ω :=
  ((orderedWindowIdentityOrderedFlankIdentityNative_of_spinMomentsBrackets native.spin
    D hN hβ hρ).2 π (diracProba q) q (earlierWindow_core hs)).2.2.2

theorem earlierWindow_lower (D : Trial) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (q : Level)
    (hs : ∀ z ∈ (π : Measure Level).support, z ≤ q) :
    ∀ᵐ ω : Point D ∂law D,
      (∫ z, expectedSelfOverlap D z ∂(π : Measure Level)) +
          physicalProjection D q (windowScore D (π : Measure Level)) ω ≤ selfOverlap D q ω := by
  filter_upwards [earlierWindow_identity D hN hβ hρ π q hs] with ω hω
  have hp : 0 ≤ windowFlankDistance D (π : Measure Level) q ω :=
    integral_nonneg fun _ => sq_nonneg _
  linarith only [hω,hp]

theorem earlierWindow_pair_disp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (q t : Level) (ω : Point D) :
    ‖x D t ω-x D q ω‖^2 ≤
      2*(windowFlankDistance D (π : Measure Level) t ω +
        windowFlankDistance D (π : Measure Level) q ω) := by
  let Q : Measure Level := π
  let F (p z : Level) : ℝ := ‖x D p ω-x D z ω‖^2
  have hF (p : Level) : Integrable (F p) Q := by
    have hm : Continuous (F p) := (continuous_const.sub (xCont hN hρ ω)).norm.pow 2
    have hB (z : Level) : ‖x D p ω-x D z ω‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (meanNorm D p ω) (meanNorm D z ω)).trans_eq (by norm_num))
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (.of_forall fun z => ?_)
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2).trans_eq (by norm_num)
  have hm (z : Level) : ‖x D t ω-x D q ω‖^2 ≤ 2*(F t z+F q z) := by
    have he : x D t ω-x D q ω = (x D t ω-x D z ω)-(x D q ω-x D z ω) := by abel
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    dsimp [F]
    nlinarith only [sq_nonneg (‖x D t ω-x D z ω‖-‖x D q ω-x D z ω‖)]
  have h : (∫ _ : Level, (‖x D t ω-x D q ω‖^2) ∂Q) ≤ ∫ z, 2*(F t z+F q z) ∂Q :=
    integral_mono (integrable_const _) (((hF t).add (hF q)).const_mul 2) hm
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,integral_add (hF t) (hF q)] at h
  exact h

theorem expectedSelf_monotone (D : Trial) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ) :
    Monotone (expectedSelfOverlap D) :=
  (orderedWindowIdentityOrderedFlankIdentityNative_of_spinMomentsBrackets native.spin
    D hN hβ hρ).1

theorem expectedSelf_window_order (D : Trial) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (q : Level) :
    ((∀ z ∈ (π : Measure Level).support, q ≤ z) →
      expectedSelfOverlap D q ≤ (∫ z, expectedSelfOverlap D z ∂(π : Measure Level))) ∧
    ((∀ z ∈ (π : Measure Level).support, z ≤ q) →
      (∫ z, expectedSelfOverlap D z ∂(π : Measure Level)) ≤ expectedSelfOverlap D q) := by
  let Q : Measure Level := π
  let g := expectedSelfOverlap D
  have hg : Monotone g := expectedSelf_monotone D hN hβ hρ
  have hC : Continuous g := QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _
  have hI : Integrable g Q := Integrable.of_bound hC.aestronglyMeasurable 1
    (.of_forall fun z => by
      have hb : g z ∈ Icc 0 1 := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ z
      exact (Real.norm_of_nonneg hb.1).trans_le hb.2)
  have hs : ∀ᵐ z ∂Q, z ∈ Q.support := Measure.support_mem_ae
  constructor
  · intro hq
    have hi : (∫ _ : Level, g q ∂Q) ≤ ∫ z, g z ∂Q :=
      integral_mono_ae (integrable_const _) hI (hs.mono fun z hz => hg (hq z hz))
    simpa using hi
  · intro hq
    have hi : (∫ z, g z ∂Q) ≤ ∫ _ : Level, g q ∂Q :=
      integral_mono_ae hI (integrable_const _) (hs.mono fun z hz => hg (hq z hz))
    simpa using hi

end
end SKSharp.Path
