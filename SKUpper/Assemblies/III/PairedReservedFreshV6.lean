module
public import SKUpper.Assemblies.III.PairedReservedFreshPhysicalV6
public import SKUpper.Assemblies.III.ReservedPrivateForkPriceV6
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.Assemblies.III.ReservedFreshSlotSplitV2

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators

namespace SKUpper.ReservedClassSeven

open ProtectedReuseChoiceV2 PrivateForkGeometry

def WithinMarkedRowsAEV6 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (P : WithinMove H.vertices k → Prop) : Prop :=
  let ω := addressRankMeasure D H.skeleton
  (∀ i j h, P (.oldPair i j h)) ∧
  (∀ i, ∀ᵐ b ∂ω, P (.oldFresh i b)) ∧
  (∀ᵐ z ∂(ω.prod ω), P (.separate z.1 z.2)) ∧
  (∀ᵐ b ∂ω, P (.same b)) ∧
  (∀ᵐ z ∂(ω.prod (freeRanks D.s)),
    (choiceAddress D H.skeleton z.1).2 < freeQuantile D z.2 → P (.branch z.1 z.2))

private theorem iterated_integral_add_of_ae
    {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g h : α → β → ℝ} (hg : Integrable (Function.uncurry g) (μ.prod ν))
    (hh : Integrable (Function.uncurry h) (μ.prod ν))
    (hf : ∀ᵐ z ∂(μ.prod ν), f z.1 z.2 = g z.1 z.2 + h z.1 z.2) :
    (∫ a, ∫ b, f a b ∂ν ∂μ) = (∫ a, ∫ b, g a b ∂ν ∂μ) + ∫ a, ∫ b, h a b ∂ν ∂μ := by
  calc
    _ = ∫ a, ∫ b, (g a b + h a b) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hf] with a ha using integral_congr_ae ha
    _ = _ := integral_integral_add hg hh

private theorem withinMoveIntegral_add_of_ae {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g h : WithinMove H.vertices k → ℝ}
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g))
    (hh : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 h))
    (hf : WithinMarkedRowsAEV6 (D := D) H fun u => f u = g u + h u) :
    withinMoveIntegral (D := D) H f =
      withinMoveIntegral (D := D) H g + withinMoveIntegral (D := D) H h := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := ⟨by simp [ν, freeRanks, Real.volume_Ioo]⟩
  obtain ⟨hOld, hFresh, hSeparate, hSame, hBranch⟩ := hf
  have fresh (i : Fin k) :
      (∫ a, f (.oldFresh i a) ∂ω) =
        (∫ a, g (.oldFresh i a) ∂ω) + ∫ a, h (.oldFresh i a) ∂ω :=
    (integral_congr_ae (hFresh i)).trans (integral_add (hg.1 i) (hh.1 i))
  have separate := iterated_integral_add_of_ae (μ := ω) (ν := ω)
    (f := fun a b => f (.separate a b)) (g := fun a b => g (.separate a b))
    (h := fun a b => h (.separate a b)) hg.2.1 hh.2.1 hSeparate
  have same :
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * f (.same a) ∂ω) =
        (∫ a, cdf D (choiceAddress D H.skeleton a).2 * g (.same a) ∂ω) +
        ∫ a, cdf D (choiceAddress D H.skeleton a).2 * h (.same a) ∂ω := by
    refine (integral_congr_ae ?_).trans (integral_add hg.2.2.1 hh.2.2.1)
    filter_upwards [hSame] with a ha
    rw [ha, mul_add]
  let U (a : AddressChoice H.vertices) := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hU (a : AddressChoice H.vertices) : MeasurableSet (U a) :=
    measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
  have branch :
      (∫ a, ∫ w in U a, f (.branch a w) ∂ν ∂ω) =
        (∫ a, ∫ w in U a, g (.branch a w) ∂ν ∂ω) +
        ∫ a, ∫ w in U a, h (.branch a w) ∂ν ∂ω := by
    simp_rw [← integral_indicator (hU _)]
    apply iterated_integral_add_of_ae
    · exact hg.2.2.2.1
    · exact hh.2.2.2.1
    · filter_upwards [hBranch] with z hz
      by_cases hm : z.2 ∈ U z.1
      · simpa only [Set.indicator_of_mem hm] using hz hm
      · simp only [Set.indicator_of_notMem hm, add_zero]
  change rankedSourceEvaluation D H.skeleton (withinMoveSectionTestsV6 f) =
    rankedSourceEvaluation D H.skeleton (withinMoveSectionTestsV6 g) +
      rankedSourceEvaluation D H.skeleton (withinMoveSectionTestsV6 h)
  unfold rankedSourceEvaluation
  change
    (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else (withinMoveSectionTestsV6 f).oldPair i j) -
      2 * (∑ i : Fin k, ∫ a, f (.oldFresh i a) ∂ω) +
      (∫ a, ∫ b, f (.separate a b) ∂ω ∂ω) +
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * f (.same a) ∂ω) +
      (∫ a, ∫ w in U a, f (.branch a w) ∂ν ∂ω) +
      D.s * (∫ _w, (0 : ℝ) ∂ν) = _
  simp only [withinMoveSectionTestsV6, integral_zero, mul_zero, add_zero]
  simp_rw [fresh, separate, same, branch, Finset.sum_add_distrib]
  have oldSum :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if hj : i ≠ j then f (.oldPair i j hj) else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if hj : i ≠ j then g (.oldPair i j hj) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if hj : i ≠ j then h (.oldPair i j hj) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · simp [hj]
    · simpa only [hj, ite_false, dite_eq_left hj] using hOld i j hj
  rw [oldSum]
  ring

private theorem WithinMarkedRowsAEV6.of_forall {D : Trial} {k : ℕ} {H : HistoryTree k}
    {P : WithinMove H.vertices k → Prop} (h : ∀ u, P u) : WithinMarkedRowsAEV6 (D := D) H P :=
  ⟨fun _ _ _ => h _, fun _ => .of_forall fun _ => h _, .of_forall fun _ => h _,
    .of_forall fun _ => h _, .of_forall fun _ _ => h _⟩

private theorem WithinMarkedRowsAEV6.map₂ {D : Trial} {k : ℕ} {H : HistoryTree k}
    {P Q R : WithinMove H.vertices k → Prop} (hp : WithinMarkedRowsAEV6 (D := D) H P)
    (hq : WithinMarkedRowsAEV6 (D := D) H Q) (h : ∀ u, P u → Q u → R u) : WithinMarkedRowsAEV6 (D := D) H R := by
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩ := hq
  exact ⟨fun i j ne => h _ (hp₁ i j ne) (hq₁ i j ne),
    fun i => (hp₂ i).mp ((hq₂ i).mono fun _ hq hp => h _ hp hq),
    hp₃.mp (hq₃.mono fun _ hq hp => h _ hp hq),
    hp₄.mp (hq₄.mono fun _ hq hp => h _ hp hq),
    hp₅.mp (hq₅.mono fun _ hq hp hw => h _ (hp hw) (hq hw))⟩

def PaidReplacementSectionsOnV6 {D : Trial} (q : Level) (a : ℝ) (A : ConnectedAppends D 4) : Prop :=
  ∀ raw : Bool,
    let F := replacementPayoff D q a A raw
    (WithinMarkedRowsAEV6 (D := D) A.base fun u =>
      Marked.RankedSourceSections D (u.apply A.first).after.skeleton (withinMoveSectionTestsV6 (F u))) ∧
    Marked.RankedSourceSections D A.base.skeleton (withinMoveSectionTestsV6 fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (F u))

private theorem scalarSourceCumulant_abs_six {D : Trial} (scalar : PrivateForkScalarRowOnV6 D)
    {H : HistoryTree 4} (X : ConnectedSummand H) : |scalarSourceCumulant D X 0 1| ≤ 6 := by
  let m := scalarPairMoment D X 0 1
  have hm (B : Finset (Fin 3)) : |m B| ≤ 1 :=
    privateForkScalarMoment_abs_le_oneV6 D scalar.admissible scalar.monotone scalar.zero scalar.one X 0 1 B
  have bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  change |m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} -
    m {2} * m {0,1} + 2 * m {0} * m {1} * m {2}| ≤ _
  have h₁ := abs_sub (m {0,1,2}) (m {0} * m {1,2})
  have h₂ := abs_sub (m {0,1,2} - m {0} * m {1,2}) (m {1} * m {0,2})
  have h₃ := abs_sub (m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2}) (m {2} * m {0,1})
  have h₄ := abs_add_le (m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} -
    m {2} * m {0,1}) (2 * (m {0} * m {1} * m {2}))
  have h₅ : |2 * (m {0} * m {1} * m {2})| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [bound (bound (hm {0}) (hm {1})) (hm {2})]
  rw [show 2 * m {0} * m {1} * m {2} = 2 * (m {0} * m {1} * m {2}) by ring]
  linarith only [h₁,h₂,h₃,h₄,h₅,hm {0,1,2},bound (hm {0}) (hm {1,2}),
    bound (hm {1}) (hm {0,2}),bound (hm {2}) (hm {0,1})]

private theorem replacementPayoff_abs_leV6 {D : Trial} (scalar : PrivateForkScalarRowOnV6 D)
    (q : Level) {a : ℝ} (ha : 0 ≤ a) (A : ConnectedAppends D 4) (raw : Bool)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    |replacementPayoff D q a A raw u v| ≤ 96 * endpointWidth D.N := by
  classical
  let X := A.summand u v
  let b := endpointWidth D.N
  have hb : 0 ≤ b := by unfold b endpointWidth; positivity
  have hs := scalarSourceCumulant_abs_six scalar X
  have hsum (orig : Bool) :
      |reservedReplacementMoment (D := D) q a X orig .prefix raw +
        reservedReplacementMoment (D := D) q a X orig .thermal raw| ≤ 16*b := by
    refine (abs_add_le _ _).trans ?_
    linarith only [replacementMoment_abs_leV6 (D := D) X q ha orig raw .prefix,
      replacementMoment_abs_leV6 (D := D) X q ha orig raw .thermal]
  have pay (x : ℝ) (hx : |x| ≤ 16*b) : |scalarSourceCumulant D X 0 1 * x| ≤ 96*b := by
    rw [abs_mul]
    exact (mul_le_mul hs hx (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold replacementPayoff
  dsimp only
  split_ifs
  · exact pay _ (hsum true)
  · exact pay _ (hsum false)
  · exact pay 0 (by simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hb)

private theorem withinMove_abs_leV6 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) {g : WithinMove H.vertices k → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B) :
    |withinMoveIntegral (D := D) H g| ≤ (4 * (k : ℝ)^2 + 2 * k + 1) * B := by
  classical
  let F := withinMoveSectionTestsV6 g
  change |rankedSourceEvaluation D H.skeleton F| ≤ _
  apply Marked.abs_rankedSourceEvaluation_le D H.skeleton hk F B hB
  · intro i j
    by_cases h : i ≠ j
    · simpa [F, withinMoveSectionTestsV6, h] using hg (.oldPair i j h)
    · simpa [F, withinMoveSectionTestsV6, Classical.not_not.mp h] using hB
  · exact fun i a => hg (.oldFresh i a)
  · exact fun a b => hg (.separate a b)
  · exact fun a => hg (.same a)
  · exact fun a w => hg (.branch a w)
  · intro _
    change |(0 : ℝ)| ≤ B
    simpa only [abs_zero] using hB

private theorem withinMoveReplacementIntegrable_of_sections {D : Trial} (scalar : PrivateForkScalarRowOnV6 D)
    (q : Level) {a : ℝ} (ha : 0 ≤ a) (A : ConnectedAppends D 4)
    (sections : PaidReplacementSectionsOnV6 q a A) (raw : Bool) :
    let F := replacementPayoff D q a A raw
    (WithinMarkedRowsAEV6 (D := D) A.base fun u =>
      RankedSourceIntegrable D (u.apply A.first).after.skeleton (withinMoveSectionTestsV6 (F u))) ∧
    RankedSourceIntegrable D A.base.skeleton (withinMoveSectionTestsV6 fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (F u)) := by
  intro F
  let b := 96 * endpointWidth D.N
  have hb : 0 ≤ b := by unfold b endpointWidth; positivity
  have bound (u : A.FirstChoice) (v : A.SecondChoice u) : |F u v| ≤ b :=
    replacementPayoff_abs_leV6 scalar q ha A raw u v
  have outer (u : A.FirstChoice) :
      |withinMoveIntegral (D := D) (u.apply A.first).after (F u)| ≤ 157*b := by
    let U := u.apply A.first
    have hU : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
    have h₁ : (U.arity : ℝ) ≤ 6 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    have h₂ : 0 ≤ (U.arity : ℝ) := Nat.cast_nonneg _
    have hc : 4 * (U.arity : ℝ)^2 + 2 * U.arity + 1 ≤ 157 := by
      nlinarith [mul_nonneg h₂ (sub_nonneg.mpr h₁)]
    exact (withinMove_abs_leV6 U.after hU hb (bound u)).trans (mul_le_mul_of_nonneg_right hc hb)
  refine ⟨(sections raw).1.map₂ (WithinMarkedRowsAEV6.of_forall (fun _ => True.intro))
      (fun u hs _ => withinMoveRankedIntegrableV6_of_bounded_sections _ hb (bound u) hs),
    withinMoveRankedIntegrableV6_of_bounded_sections _ (by positivity) outer (sections raw).2⟩

theorem classSevenSplitOnPacketV6_of_measured_sections {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (scalar : PrivateForkScalarRowOnV6 D) (q : Level) {a : ℝ} (ha : 0 ≤ a)
    (A : ConnectedAppends D 4) (strict : Bool) (sections : PaidReplacementSectionsOnV6 q a A) :
    componentClassValueWith D q A strict 6 =
      reservedReplacementWith D q a A false + reservedReplacementWith D q a A true := by
  have hsplit (u : A.FirstChoice) (v : A.SecondChoice u) :
      componentPayoff D q A strict 6 u v =
        replacementPayoff D q a A false u v + replacementPayoff D q a A true u v := by
    apply classSeven_payoff_eq
    intro orig fresh _
    apply freshSlotObservationsV6 dom hρ
    cases orig
    · exact fun h => (u.apply A.first).distinct ((v.apply (A.second u)).keep.spin_injective h)
    · exact (v.apply (A.second u)).distinct
  have h₀ := withinMoveReplacementIntegrable_of_sections scalar q ha A sections false
  have h₁ := withinMoveReplacementIntegrable_of_sections scalar q ha A sections true
  change sourcePrefactor D true * A.integral (componentPayoff D q A strict 6) =
    sourcePrefactor D true * A.integral (replacementPayoff D q a A false) +
      sourcePrefactor D true * A.integral (replacementPayoff D q a A true)
  unfold ConnectedAppends.integral
  rw [← mul_add, withinMoveIntegral_add_of_ae _ h₀.2 h₁.2]
  exact h₀.1.map₂ h₁.1 (fun u hu hv =>
    withinMoveIntegral_add_of_ae _ hu hv (WithinMarkedRowsAEV6.of_forall (hsplit u)))

def SelectedReservedReplacementSectionsOnV6 (D : Trial) (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) (a : ℝ) : Prop :=
  ∀ᵐ z ∂π, ∀ h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1, ∀ tied : Bool,
    let A := selection z.1 z.2 h.1 h.2.1 h.2.2
    PaidReplacementSectionsOnV6 z.2 a (if tied then A.tied.val else A.strict.val)

def PairedReservedReplacementSectionsV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      SelectedReservedReplacementSectionsOnV6 D
        (protectedReuseSelectionOfRealizedV6 D source realized) π (min a 1)

theorem reservedPairedSevenPhaseSplitV6_of_sections
    (clock : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {π : Measure (Level × Level)}
    {a C G : ℝ} (dom : ReservedExteriorDomainV2 D K tag i π C G) (ha : signedMesh D ≤ a)
    {selection : ProtectedReuseSelectionV2 D}
    (sections : SelectedReservedReplacementSectionsOnV6 D selection π (min a 1)) :
    ReservedPairedSevenPhaseSplitV5 D selection π (min a 1) := by
  have domain : sourceTestDomain D K tag := ⟨dom.1.1,dom.1.2.1,dom.1⟩
  have scalar := privateForkScalarRowOnV6_of_variance clock dom.1
  have cap : 0 ≤ min a 1 := le_min ((show 0 ≤ signedMesh D by unfold signedMesh endpointWidth; positivity).trans ha)
    zero_le_one
  filter_upwards [sections] with z hz
  intro tied
  by_cases h : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · have hs := classSevenSplitOnPacketV6_of_measured_sections domain dom.2.1 scalar z.2 cap
      (if tied then (selection z.1 z.2 h.1 h.2.1 h.2.2).tied.val
        else (selection z.1 z.2 h.1 h.2.1 h.2.2).strict.val) (!tied) (hz h tied)
    have weighted := congrArg (fun x => (if tied then 1 else -1) * responseWeight D z * x) hs
    rw [mul_add] at weighted
    cases tied <;>
      simpa only [reservedPairedComponentPhaseV5, reservedPairedReplacementPhaseV5,
        protectedReuseOnV2, dite_eq_left h, ite_true, Bool.false_eq_true, ite_false,
        Bool.not_false, Bool.not_true] using weighted
  · simp [reservedPairedComponentPhaseV5, reservedPairedReplacementPhaseV5, protectedReuseOnV2, h]

theorem reservedPairedSevenPhaseSplitV6_of_realized_sections
    (clock : VarianceMapTransportStatement) (sections : PairedReservedReplacementSectionsV6Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {π : Measure (Level × Level)}
    {a C G : ℝ} (dom : ReservedExteriorDomainV2 D K tag i π C G) (ha : signedMesh D ≤ a)
    {source : SourceChoices D} (realized : RealizedSourceChoices D source) :
    ReservedPairedSevenPhaseSplitV5 D (protectedReuseSelectionOfRealizedV6 D source realized) π (min a 1) :=
  reservedPairedSevenPhaseSplitV6_of_sections clock dom ha
    (sections D K tag i π a C G dom ha source realized)

def LegacyReservedReplacementSectionsV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G V : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ReservedActualMeetCertificate D π i C V (min a 1) →
    ∀ᵐ z ∂π, z.2 < z.1 → ∀ p ∈ ({z.1,z.2} : Set Level),
      ∀ h : Nonempty (protectedAppendsChoice D p z.2),
        PaidReplacementSectionsOnV6 z.2 (min a 1) (Classical.choice h).val

theorem reservedLegacyLocalSplitV6_of_sections
    (clock : VarianceMapTransportStatement)
    (sections : LegacyReservedReplacementSectionsV6Statement) : LocalSplitStatement := by
  intro D K tag i π a C G V dom ha certificate
  have domain : sourceTestDomain D K tag := ⟨dom.1.1, dom.1.2.1, dom.1⟩
  have scalar := privateForkScalarRowOnV6_of_variance clock dom.1
  have cap : 0 ≤ min a 1 := le_min ((show 0 ≤ signedMesh D by unfold signedMesh endpointWidth; positivity).trans ha)
    zero_le_one
  filter_upwards [sections D K tag i π a C G V dom ha certificate] with z hz
  intro hqp p hp
  by_cases h : Nonempty (protectedAppendsChoice D p z.2)
  · simpa only [componentClassValue, withProtectedAppends, dif_pos h] using
      classSevenSplitOnPacketV6_of_measured_sections domain dom.2.1 scalar z.2 cap
        (Classical.choice h).val (decide (z.2 < p)) (hz hqp p hp h)
  · simp [componentClassValue, withProtectedAppends, h]

end SKUpper.ReservedClassSeven
