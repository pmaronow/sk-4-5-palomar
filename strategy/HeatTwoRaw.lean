module
public import HeatTwoInternal
public import ShortMixedDoublePath

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

abbrev markLeft (i : ℕ) : Name O := mark i false

abbrev markRight (i : ℕ) : Name O := mark i true

abbrev internalTime (T : CompactTree (Name O)) (i : ℕ) :=
  T.sharedLevel (markLeft i) (markRight i)

theorem twoValue_path (hS : S.ordered 0) (hp : S.cut 0≤p)
    (G : (O → Configuration D.N) → ℝ)
    (F : ℕ → Configuration D.N → Configuration D.N → ℝ)
    {Z V : Point D → ℝ}
    (h₁ : ∀ ζ : SideOutcome D.N S,
      armDelta D S T r (markLeft i) (markRight i) (F i) ζ p p' =ᵐ[physicalLaw D] Z)
    (h₂ : ∀ ζ : SideOutcome D.N S,
      armDelta D S T s (markLeft j) (markRight j) (F j) ζ p p' =ᵐ[physicalLaw D] V) :
    twoValue D F (G ∘ old) S T markLeft markRight i j r s p p' =
      ∫ ω, rawPrefixRead D S G ω * (Z ω * V ω) ∂law D := by
  let _ := S.trialSideKernel_markov D
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let a (t : Fin k) (m : ℕ) (ζ : SideOutcome D.N S) :=
    armDelta D S T t (markLeft m) (markRight m) (F m) ζ p p'
  let w (ζ : SideOutcome D.N S) (ω : Sample D) :=
    trialSideMass D S ζ ω * G (old (sideSpin D S ζ))
  let f (ζ : SideOutcome D.N S) (ω : Sample D) := w ζ ω * (a r i ζ ω * a s j ζ ω)
  have hA (t : Fin k) (m : ℕ) (ζ : SideOutcome D.N S) : MemLp (a t m ζ) ⊤ (physicalLaw D) :=
    (armProjection_memLp D p' _ _ _).sub (armProjection_memLp D p _ _ _)
  have hI (ζ : SideOutcome D.N S) : Integrable (f ζ) (physicalLaw D) :=
    (((sideWeighted_memLp D S ζ p 0 hS hp (G (old (sideSpin D S ζ)))).2.fun_mul
      (r:=⊤) ((hA r i ζ).fun_mul (r:=⊤) (hA s j ζ))).integrable le_top)
  have hm (ζ : SideOutcome D.N S) : Measurable (f ζ) := by
    have ha (t : Fin k) (m : ℕ) : Measurable (a t m ζ) :=
      (armProjection_measurable D p' _ _ _).sub (armProjection_measurable D p _ _ _)
    exact (((trialSideMass_adapted D p S 0 hS hp ζ).mono (vectorSpinPast_le _ _) le_rfl).mul_const
      (G (old (sideSpin D S ζ)))).mul ((ha r i).mul (ha s j))
  change (∑ ζ, ∫ ω, f ζ ω ∂physicalLaw D) = _
  rw [← integral_finsetSum _ (fun ζ _ => hI ζ),
    ← Energy.integral_measure_completion _ _ (Finset.measurable_sum _ (fun ζ _ => hm ζ))]
  have hZ : ∀ᵐ ω ∂law D, ∀ ζ, a r i ζ ω = Z ω := ae_all_iff.mpr h₁
  have hV : ∀ᵐ ω ∂law D, ∀ ζ, a s j ζ ω = V ω := ae_all_iff.mpr h₂
  apply integral_congr_ae
  filter_upwards [hZ,hV] with ω hZω hVω
  unfold rawPrefixRead
  rw [integral_fintype Integrable.of_finite,Finset.sum_mul]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  unfold f
  rw [hZω,hVω]
  rfl

end
end SKSharp.Heat.Sites
