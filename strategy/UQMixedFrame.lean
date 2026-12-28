module
public import UQSideExteriorWeight
public import UQArmIncrement
public import HeatTwoOff

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Moving CompactShape CompactTree Spine Cubic
open scoped Classical InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X I : Type} {k : ℕ}

theorem earlierArmDelta (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (S : Spine X) (T : Fin k → CompactTree X) (r : Fin k)
    (hT : clockOrdered p (shapeOf (T r)).1 (shapeOf (T r)).2)
    (x y : X) (hx : activeChild T x = none) (hy : activeChild T y = some r)
    (hy₁ : (T r).labels.count y = 1) (c : ℝ) (ζ : SideOutcome D.N S) :
    armDelta D S T r x y (fun σ τ => QuantitativePaper.overlap D.N σ τ-c) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x) := by
  have he : armPair D S T r x y (fun σ τ => QuantitativePaper.overlap D.N σ τ-c) ζ =
      exteriorOverlapTest D (shapeOf (T r)).1 y (sideSpin D S ζ x) c := by
    funext v
    have hx' : activeChild T x ≠ some r := by simp [hx]
    simp only [armPair,armSpin,ite_eq_right hx',ite_eq_left hy,exteriorOverlapTest]
  have hcount : (shapeLabels (shapeOf (T r)).1).count y = 1 := by
    rw [← labels_realize _ (shapeOf (T r)).2,realize_shapeOf]
    exact hy₁
  unfold armDelta
  rw [he]
  exact (native_arm_overlap_increment D hN hρ hqp (shapeOf (T r)).1 (shapeOf (T r)).2
    hT y hcount c).mono fun _ h => h (sideSpin D S ζ x)

theorem earlierArmDelta_swap (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (S : Spine X) (T : Fin k → CompactTree X) (r : Fin k)
    (hT : clockOrdered p (shapeOf (T r)).1 (shapeOf (T r)).2)
    (x y : X) (hx : activeChild T x = none) (hy : activeChild T y = some r)
    (hy₁ : (T r).labels.count y = 1) (c : ℝ) (ζ : SideOutcome D.N S) :
    armDelta D S T r y x (fun σ τ => QuantitativePaper.overlap D.N σ τ-c) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x) := by
  have he : armPair D S T r y x (fun σ τ => QuantitativePaper.overlap D.N σ τ-c) ζ =
      armPair D S T r x y (fun σ τ => QuantitativePaper.overlap D.N σ τ-c) ζ := by
    funext v
    let σ := armSpin D S T r ζ v x
    let τ := armSpin D S T r ζ v y
    change QuantitativePaper.overlap D.N τ σ-c = QuantitativePaper.overlap D.N σ τ-c
    rw [← Path.spin_overlap,← Path.spin_overlap,real_inner_comm]
  unfold armDelta
  rw [he]
  exact earlierArmDelta D hN hρ hqp S T r hT x y hx hy hy₁ c ζ

private theorem sideMass_memLp (D : Trial) (S : Spine X) (ζ : SideOutcome D.N S) :
    MemLp (trialSideMass D S ζ) ⊤ (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  refine MemLp.of_bound ((S.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal.aestronglyMeasurable 1
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (trialSideMass_nonneg D S ζ ω)]
  exact trialSideMass_le_one D S ζ ω

theorem twoValue_eq_mixedArmPairing (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) (hS : S.sideOrdered) (a₀ : Level) (T : Fin k → CompactTree X)
    (F : I → Configuration D.N → Configuration D.N → ℝ) (G : (X → Configuration D.N) → ℝ)
    (a b : I → X) (i j : I) (r s : Fin k) (q p w : Level) (x : X)
    (hx : S.labels.count x = 1) {L : ℝ} (hG : ∀ ζ, |G (sideSpin D S ζ)| ≤ L)
    (hEarly : ∀ ζ, armDelta D S T r (a i) (b i) (F i) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x))
    (hLate : ∀ ζ, armDelta D S T s (a j) (b j) (F j) ζ q p
      =ᵐ[physicalLaw D] forecastDiff hN hρ q p w) :
    twoValue D F G S T a b i j r s q p =
      mixedArmPairing D hN hρ (exteriorDeparture a₀ S x) q p
        (sideExteriorWeight D S x (fun ζ => G (sideSpin D S ζ))) w := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let P := physicalLaw D
  let H (ζ : SideOutcome D.N S) (ω : Sample D) :=
    (trialSideMass D S ζ ω * G (sideSpin D S ζ)) *
      (armDelta D S T r (a i) (b i) (F i) ζ q p ω *
        armDelta D S T s (a j) (b j) (F j) ζ q p ω)
  have hM (ζ : SideOutcome D.N S) (m : I) (l : Fin k) :
      MemLp (armDelta D S T l (a m) (b m) (F m) ζ q p) ⊤ P :=
    (armProjection_memLp D p _ _ _).sub (armProjection_memLp D q _ _ _)
  have hI (ζ : SideOutcome D.N S) : Integrable (H ζ) P :=
    (Delay.bounded_mul ((sideMass_memLp D S ζ).mul_const _) (Delay.bounded_mul (hM ζ i r) (hM ζ j s))).integrable le_top
  have hA (ζ : SideOutcome D.N S) (m : I) (l : Fin k) :
      Measurable (armDelta D S T l (a m) (b m) (F m) ζ q p) :=
    (armProjection_measurable D p _ _ _).sub (armProjection_measurable D q _ _ _)
  have hRaw : Measurable (fun ω : Sample D => ∑ ζ, H ζ ω) := by
    refine Finset.measurable_sum _ fun ζ _ => ?_
    have hm : Measurable (trialSideMass D S ζ) :=
      ((S.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal
    exact (hm.mul_const _).mul ((hA ζ i r).mul (hA ζ j s))
  change (∑ ζ, ∫ ω,H ζ ω ∂P) = _
  rw [← integral_finsetSum _ (fun ζ _ => hI ζ),← Thermal.integralCompletion P hRaw]
  apply integral_congr_ae
  have hE : ∀ᵐ ω ∂Path.law D, ∀ ζ, armDelta D S T r (a i) (b i) (F i) ζ q p ω =
      terminalIncrement D q p (ω,sideSpin D S ζ x) := ae_all_iff.mpr hEarly
  have hF : ∀ᵐ ω ∂Path.law D, ∀ ζ, armDelta D S T s (a j) (b j) (F j) ζ q p ω =
      forecastDiff hN hρ q p w ω := ae_all_iff.mpr hLate
  filter_upwards [hE,hF,sideExteriorWeight_read_eq D hρ S hS a₀ x hx _ hG q p] with ω hEω hFω hSω
  rw [← hSω,Finset.sum_mul]
  exact Finset.sum_congr rfl fun ζ _ => by unfold H; rw [hEω ζ,hFω ζ]; ring

end
end SKSharp.UpperFlank
