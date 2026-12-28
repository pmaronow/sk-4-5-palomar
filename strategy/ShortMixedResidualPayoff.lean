module
public import ShortMixedProjectionReadout
public import ShortMixedCombComparison
public import ShortMixedForkWeighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity Thermal
variable {O : Type}

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable (D : Trial) (ht : 0<D.ρ)

theorem anchoredSpins_function_measurable (S : Spine (Name O)) (A : Multiset (Name O))
    (H : (Name O → Configuration D.N) → ℝ) : Measurable (fun z => H (anchoredSpins D S A z)) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  exact (measurable_of_finite (fun z : Outcome (Configuration D.N) (S.sideSpinShape A) =>
    H (readName (S.sideSpinShape A) z))).comp (S.readSideSpin_measurable A)

theorem anchoredSpins_function_integrable (S : Spine (Name O)) (A : Multiset (Name O))
    (H : (Name O → Configuration D.N) → ℝ) :
    Integrable (fun z => H (anchoredSpins D S A z)) (anchoredLaw D ht S) := by
  let _ := anchoredLaw_probability D ht S
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  exact (Integrable.of_finite (μ := (anchoredLaw D ht S).map (S.readSideSpin A))
    (f := fun z => H (readName (S.sideSpinShape A) z))).comp_measurable (S.readSideSpin_measurable A)

theorem anchoredSpins_projection_integrable (S : Spine (Name O)) (A : Multiset (Name O))
    (H : (Name O → Configuration D.N) → ℝ) (p : Level) :
    Integrable (fun z => anchorPredictor D ht p z.1.1 * H (anchoredSpins D S A z)) (anchoredLaw D ht S) := by
  let _ := anchoredLaw_probability D ht S
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  let F (z : Outcome (Configuration D.N) (S.sideSpinShape A)) := H (readName (S.sideSpinShape A) z)
  let C := ∑ z,‖F z‖
  have hb (z : Outcome (Configuration D.N) (S.sideSpinShape A)) : ‖F z‖≤C :=
    Finset.single_le_sum (fun v _ => norm_nonneg (F v)) (Finset.mem_univ z)
  refine Integrable.of_bound (((anchorPredictor_measurable D ht p).comp measurable_fst.fst).mul
    (anchoredSpins_function_measurable D S A H)).aestronglyMeasurable (2*C) (.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul (anchorPredictor_bound D ht p z.1.1) (hb (S.readSideSpin A z)) (norm_nonneg _) (by norm_num)

theorem anchored_original_projection_error (G : (O → Configuration D.N) → ℝ) (p : Level) (a : O)
    (i j : ℕ) (hij : i≠j) (M : Finset (Name O)) (S : Spine (Name O)) (A : Multiset (Name O))
    (hA : Sum.inl a∈A) (hS : S.ordered 0) (hTo : (S.plug (.leaf A)).forward 0)
    (hTn : (S.plug (.leaf A)).labels.Nodup)
    (R : Finset O) (hG : ∀ f g, (∀ x∈R, f x=g x) → G f=G g)
    (hRM : ∀ x∈R, Sum.inl x∈M) (hM : ∀ x∈M, x∈(S.plug (.leaf A)).labels)
    (hi : ∀ e, mark i e∈M) :
    let T := S.plug (.leaf A)
    productMoment D ht G {i,j} T-mixedProjectedMoment D ht G p a i M T =
      ∫ z, (G (old (anchoredSpins D S A z))*markedFluctuation D i T (anchoredSpins D S A z))*
        (markedFluctuation D j T (anchoredSpins D S A z)-anchorPredictor D ht p z.1.1) ∂anchoredLaw D ht S := by
  intro T
  rw [productMoment_anchored D ht G i j hij S hS A hTn,
    mixedProjectedMoment_anchored D ht G p a i M S A hA hTo hTn R hG hRM hM (hi false) (hi true)]
  have hF := anchoredSpins_function_integrable D ht S A
    (fun z => G (old z)*markedFluctuation D i T z*markedFluctuation D j T z)
  have hP := anchoredSpins_projection_integrable D ht S A (fun z => G (old z)*markedFluctuation D i T z) p
  rw [← integral_sub hF hP]
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp only; ring

theorem anchored_augmented_projection_error (G : (O → Configuration D.N) → ℝ) (p : Level) (a c d : O)
    (i : ℕ) (M : Finset (Name O)) (S : Spine (Name O)) (A : Multiset (Name O))
    (hA : Sum.inl a∈A) (hS : S.ordered 0) (hTo : (S.plug (.leaf A)).forward 0)
    (hTn : (S.plug (.leaf A)).labels.Nodup)
    (R : Finset O) (hG : ∀ f g, (∀ x∈R, f x=g x) → G f=G g)
    (hRM : ∀ x∈R, Sum.inl x∈M) (hM : ∀ x∈M, x∈(S.plug (.leaf A)).labels)
    (hi : ∀ e, mark i e∈M) :
    let T := S.plug (.leaf A)
    observedCharge D ht (augmentedMixedTest D G p c d) i T-mixedProjectedMoment D ht G p a i M T =
      ∫ z, (G (old (anchoredSpins D S A z))*markedFluctuation D i T (anchoredSpins D S A z))*
        (centeredDrawOverlap D p (anchoredSpins D S A z (.inl c),anchoredSpins D S A z (.inl d))-
          anchorPredictor D ht p z.1.1) ∂anchoredLaw D ht S := by
  intro T
  rw [observedCharge_anchored D ht (augmentedMixedTest D G p c d) i S hS A hTn,
    mixedProjectedMoment_anchored D ht G p a i M S A hA hTo hTn R hG hRM hM (hi false) (hi true)]
  have hF := anchoredSpins_function_integrable D ht S A
    (fun z => augmentedMixedTest D G p c d (old z)*markedFluctuation D i T z)
  have hP := anchoredSpins_projection_integrable D ht S A (fun z => G (old z)*markedFluctuation D i T z) p
  rw [← integral_sub hF hP]
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp only [augmentedMixedTest,old]; ring

end
end SKSharp.Heat.Sites
