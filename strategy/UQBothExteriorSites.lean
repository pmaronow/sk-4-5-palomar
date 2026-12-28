module
public import UQMixedSites
public import UQExteriorCovariance

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical InnerProductSpace ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X I : Type} {k : ℕ}

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

theorem twoValue_eq_exteriorBothIncrement (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) (T : Fin k → CompactTree X)
    (F : I → Configuration D.N → Configuration D.N → ℝ) (G : (X → Configuration D.N) → ℝ)
    (a b : I → X) (i j : I) (r s : Fin k) (q p : Level) (x y : X)
    {L : ℝ} (hL : ∀ ζ, |G (sideSpin D S ζ)| ≤ L)
    (h₁ : ∀ ζ, armDelta D S T r (a i) (b i) (F i) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x))
    (h₂ : ∀ ζ, armDelta D S T s (a j) (b j) (F j) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ y)) :
    twoValue D F G S T a b i j r s q p =
      exteriorBothIncrement D S x y q p (fun ζ => G (sideSpin D S ζ)) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let P := physicalLaw D
  let H (ζ : SideOutcome D.N S) (ω : Sample D) :=
    (trialSideMass D S ζ ω * G (sideSpin D S ζ)) *
      (armDelta D S T r (a i) (b i) (F i) ζ q p ω *
        armDelta D S T s (a j) (b j) (F j) ζ q p ω)
  have hM (ζ : SideOutcome D.N S) (m : I) (l : Fin k) :
      MemLp (armDelta D S T l (a m) (b m) (F m) ζ q p) ⊤ P :=
    (armProjection_memLp D p _ _ _).sub (armProjection_memLp D q _ _ _)
  have hQ (ζ : SideOutcome D.N S) : Measurable (trialSideMass D S ζ) :=
    ((S.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal
  have hZ (ζ : SideOutcome D.N S) : MemLp (trialSideMass D S ζ) ⊤ P :=
    MemLp.of_bound (hQ ζ).aestronglyMeasurable 1 (.of_forall fun ω =>
      (Real.norm_of_nonneg (trialSideMass_nonneg D S ζ ω)).trans_le (trialSideMass_le_one D S ζ ω))
  have hI (ζ : SideOutcome D.N S) : Integrable (H ζ) P :=
    (Delay.bounded_mul ((hZ ζ).mul_const _) (Delay.bounded_mul (hM ζ i r) (hM ζ j s))).integrable le_top
  have hRaw : Measurable (fun ω : Sample D => ∑ ζ, H ζ ω) := by
    refine Finset.measurable_sum _ fun ζ _ => ?_
    have hA (m : I) (l : Fin k) : Measurable (armDelta D S T l (a m) (b m) (F m) ζ q p) :=
      (armProjection_measurable D p _ _ _).sub (armProjection_measurable D q _ _ _)
    exact ((hQ ζ).mul_const _).mul ((hA i r).mul (hA j s))
  let J (u : ExteriorSideSample D S) := G (sideSpin D S u.2) *
    (terminalIncrement D q p (exteriorRead D S x u) * terminalIncrement D q p (exteriorRead D S y u))
  have hG : MemLp (fun u : ExteriorSideSample D S => G (sideSpin D S u.2)) ⊤ (exteriorSideLaw D S) :=
    MemLp.of_bound ((measurable_of_finite (fun ζ => G (sideSpin D S ζ))).comp measurable_snd).aestronglyMeasurable L
      (.of_forall fun u => (Real.norm_eq_abs _).trans_le (hL u.2))
  have hJ : Integrable J (exteriorSideLaw D S) :=
    (Delay.bounded_mul hG (Delay.bounded_mul (exteriorIncrement_memLp D hN hρ S x q p)
      (exteriorIncrement_memLp D hN hρ S y q p))).integrable le_top
  change (∑ ζ, ∫ ω,H ζ ω ∂P) = ∫ u, J u ∂exteriorSideLaw D S
  rw [← integral_finsetSum _ (fun ζ _ => hI ζ),← Thermal.integralCompletion P hRaw]
  rw [show (∫ u, J u ∂exteriorSideLaw D S) = ∫ ω, ∫ ζ, J (ω,ζ) ∂exteriorSideKernel D S ω ∂Path.law D
    from Measure.integral_compProd hJ]
  apply integral_congr_ae
  have hE₁ : ∀ᵐ ω ∂Path.law D, ∀ ζ, armDelta D S T r (a i) (b i) (F i) ζ q p ω =
    terminalIncrement D q p (ω,sideSpin D S ζ x) := ae_all_iff.mpr h₁
  have hE₂ : ∀ᵐ ω ∂Path.law D, ∀ ζ, armDelta D S T s (a j) (b j) (F j) ζ q p ω =
    terminalIncrement D q p (ω,sideSpin D S ζ y) := ae_all_iff.mpr h₂
  filter_upwards [hE₁,hE₂] with ω hE hF
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro ζ _
  unfold H J exteriorRead
  rw [hE ζ,hF ζ]
  simp only [smul_eq_mul]
  rw [show ((exteriorSideKernel D S) ω).real {ζ} = trialSideMass D S ζ ω from rfl]
  ring

end
end SKSharp.UpperFlank

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {O : Type} {k : ℕ}

theorem productMoment_exterior (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : (physicalFork S q T).orderedForks) (ho' : (physicalFork S p T).orderedForks)
    (hn : (physicalFork S q T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {L : ℝ} (hL : ∀ ζ, |G ζ| ≤ L)
    {i j : ℕ} {r s : Fin k} (hrs : r ≠ s)
    {x y : Name O} (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y) :
    productMoment D hρ G {i,j} (physicalFork S p T) - productMoment D hρ G {i,j} (physicalFork S q T) =
      exteriorBothIncrement D S x y q p (fun ζ => G (old (sideSpin D S ζ))) := by
  have hI := he.evidence hn
  have hJ := hl.evidence hn
  have hUsed : TwoUsed T markLeft markRight i j r s := ⟨hI.1,hJ.1,hrs⟩
  have hC : Compatible T {i,j} markLeft markRight := by
    intro m hm t ht
    rcases Finset.mem_insert.mp hm with rfl|hm
    · obtain rfl := Option.some.inj (ht.symm.trans hI.1)
      exact ⟨hI.2.1,hI.2.2.1⟩
    · obtain rfl := Finset.mem_singleton.mp hm
      obtain rfl := Option.some.inj (ht.symm.trans hJ.1)
      exact ⟨hJ.2.1,hJ.2.2.1⟩
  have hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S q T).labels ∧
      markRight m∈(physicalFork S q T).labels := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact hI.2.2.2
    · obtain rfl := Finset.mem_singleton.mp hm
      exact hJ.2.2.2
  rw [productMoment_compatible D hρ hqp ho ho' hn G hG hA hC hUsed]
  exact twoValue_eq_exteriorBothIncrement D hN hρ S T _ (G ∘ old)
    markLeft markRight i j r s q p x y (fun ζ => hL (old (sideSpin D S ζ)))
    (he.armDelta D hN hρ hqp ho' hn) (hl.armDelta D hN hρ hqp ho' hn)

end
end SKSharp.Heat.Sites
