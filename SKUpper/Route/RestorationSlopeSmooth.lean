module
public import SKUpper.Route.RestorationSlopeAxis
public import SKUpper.Route.RestorationSlopeScheduled
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.ScheduledSignedOuterSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Topology ContDiff

namespace SKUpper.Route.RestorationSlope

open Marked.NativeSchedule
open RestorationNative (Protection)
open PrivateForkGeometry (withinMoveRankedIntegrableV6_of_bounded_sections)
open private splitSourceJet_nil_boundedAxis ActiveBoundedAxisV3.weight ActiveBoundedAxisV3.add
  ActiveBoundedAxisV3.sub ActiveBoundedAxisV3.comp ConnectedAppends.integral_contDiffOn
  from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
open private appendRestMoment_bound rawProtectedTest_bound summand_arity
  from SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
open private SKUpper.Route.rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections
open private SKUpper.Route.measurable_signedInner_slot signedInner
  from SKUpper.Route.ScheduledSignedOuterSections

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private def axisProduct {Ω : Type} (F G : ℕ → ℝ → Ω → ℝ) (n : ℕ) (t : ℝ) (z : Ω) : ℝ :=
  if n = 0 then F 0 t z * G 0 t z else F 1 t z * G 0 t z + F 0 t z * G 1 t z

private theorem axisProduct_bounded {Ω : Type} {F G : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 1 F) (hG : ActiveBoundedAxisV3 1 G) :
    ActiveBoundedAxisV3 1 (axisProduct F G) := by
  obtain ⟨a,ha,ha'⟩ := hF.1 0 (by decide)
  obtain ⟨a',hA,hA'⟩ := hF.1 1 le_rfl
  obtain ⟨b,hb,hb'⟩ := hG.1 0 (by decide)
  obtain ⟨b',hB,hB'⟩ := hG.1 1 le_rfl
  refine ⟨?_,?_,?_⟩
  · intro n hn
    interval_cases n
    · refine ⟨a*b,by positivity,fun t ht z => ?_⟩
      simp only [axisProduct,ite_true,abs_mul]
      exact mul_le_mul (ha' t ht z) (hb' t ht z) (abs_nonneg _) ha
    · refine ⟨a'*b+a*b',by positivity,fun t ht z => ?_⟩
      simp only [axisProduct,one_ne_zero,ite_false]
      have h₁ : |F 1 t z * G 0 t z| ≤ a'*b := by
        rw [abs_mul]
        exact mul_le_mul (hA' t ht z) (hb' t ht z) (abs_nonneg _) hA
      have h₂ : |F 0 t z * G 1 t z| ≤ a*b' := by
        rw [abs_mul]
        exact mul_le_mul (ha' t ht z) (hB' t ht z) (abs_nonneg _) ha
      exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  · intro n hn t ht z
    have hn' : n = 0 := by omega
    subst n
    simpa only [axisProduct,ite_true,zero_add,one_ne_zero,ite_false,Pi.mul_def] using
      (hF.2.1 0 (by decide) t ht z).mul (hG.2.1 0 (by decide) t ht z)
  · intro z
    have hcF : ContinuousOn (fun t => F 0 t z) (Icc 0 1) :=
      fun t ht => (hF.2.1 0 (by decide) t ht z).continuousWithinAt
    have hcG : ContinuousOn (fun t => G 0 t z) (Icc 0 1) :=
      fun t ht => (hG.2.1 0 (by decide) t ht z).continuousWithinAt
    simpa only [axisProduct,one_ne_zero,ite_false,Pi.mul_def,Pi.add_def] using
      ((hF.2.2 z).mul hcG).add (hcF.mul (hG.2.2 z))

private theorem value_boundedAxis {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) {Θ : Type}
    (X : Θ → SplitRawTreeTest D) {kmax : ℕ} (arity : ∀ z, (X z).arity ≤ kmax)
    {B : ℝ} (hB : 1 ≤ B) (bounded : ∀ z, BoundedFactor B (X z)) :
    ∃ F : ℕ → ℝ → Θ → ℝ, ActiveBoundedAxisV3 1 F ∧
      ∀ t z, F 0 t z = (X z).value t := by
  have test (z : Θ) (Y : SplitRawTreeTest D) (hy : Y ∈ [X z]) : BoundedFactor B Y := by
    simp only [List.mem_singleton] at hy
    subst Y
    exact bounded z
  obtain ⟨F,hF,h⟩ := splitSourceJet_nil_boundedAxis jets Marked.rawNormalizationV4 dom realized
    (n := 1) (L := kmax) (by decide) hB (fun z => [X z])
    (fun z => by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using arity z) test
  refine ⟨F,hF,fun t z => ?_⟩
  simpa only [splitSourceJet,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using h t z false

private theorem factorAxis {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (g : AllGeometry A)
    {Θ : Type} {k : ℕ} {H : Θ → HistoryTree k} (X : (z : Θ) → ConnectedSummand (H z))
    {kmax : ℕ} (arity : ∀ z, (X z).arity ≤ kmax) (left right : Fin k) (test : Protection k) :
    ∃ F : ℕ → ℝ → Θ → ℝ, ActiveBoundedAxisV3 1 F ∧
      ∀ t z, F 0 t z = term D A left right test t (X z) := by
  have pos (z : Θ) : 0 < (X z).arity := Nat.zero_lt_of_lt (X z).first.1.isLt
  let scale (z : Θ) := scalarSourceCumulant D (X z) left right * (incidentVariance D / 2)
  have hscale : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |scale z| ≤ C :=
    ⟨6 * |incidentVariance D / 2|,by positivity,fun z => by
      simp only [scale,abs_mul]
      exact mul_le_mul_of_nonneg_right
        (activeScalarCumulant_abs_le_sixV3 Marked.normalizedRowLawsV3.1 Marked.trialVarianceTransportV4
          dom (X z) left right) (abs_nonneg _)⟩
  let P (z : Θ) : SplitRawTreeTest D := restFactor (X z)
  cases test with
  | none =>
    have hP (z : Θ) : BoundedFactor 4 (P z) :=
      ⟨pos z,by simp [P,restFactor],appendRestMoment_bound (X z)⟩
    obtain ⟨F,hF,h⟩ := evaluate_boundedAxis dom jets realized g P arity (by norm_num : (1:ℝ) ≤ 4) hP 1 false
    refine ⟨_,hF.weight scale hscale,fun t z => ?_⟩
    simp only [scale,h,term,factorSlope,splitJet_one_eq,P,mul_assoc]
  | some u =>
    obtain ⟨q,i,j⟩ := u
    let A' (z : Θ) : SplitRawTreeTest D := protectedFactor (X z) q i j
    let C' (z : Θ) : SplitRawTreeTest D := combinedFactor (X z) q i j
    let M := endpointWidth D.N + |clipMean D q|
    have hM : 0 ≤ M := by dsimp [M,endpointWidth]; positivity
    let B := 4 * (1+M)
    have hB : 1 ≤ B := by dsimp [B]; linarith
    have hP (z : Θ) : BoundedFactor B (P z) :=
      ⟨pos z,by simp only [P,restFactor,abs_one,hB,implies_true],
        fun σ => (appendRestMoment_bound (X z) σ).trans (by dsimp [B]; linarith)⟩
    have hA (z : Θ) : BoundedFactor B (A' z) :=
      ⟨pos z,by simp only [A',protectedFactor,abs_one,hB,implies_true],fun σ =>
        (rawProtectedTest_bound D q _ _).trans (by dsimp [B]; linarith)⟩
    have hC (z : Θ) : BoundedFactor B (C' z) := by
      refine ⟨pos z,by simp only [C',combinedFactor,abs_one,hB,implies_true],fun σ => ?_⟩
      change |rawProtectedTest D q false (σ ((X z).original i)) (σ ((X z).original j)) *
        appendRestMoment (X z) false σ| ≤ B
      rw [abs_mul]
      exact (mul_le_mul (rawProtectedTest_bound D q _ _) (appendRestMoment_bound (X z) σ)
        (abs_nonneg _) hM).trans (by dsimp [B]; linarith)
    obtain ⟨F,hF,hFe⟩ := evaluate_boundedAxis dom jets realized g P arity hB hP 1 false
    obtain ⟨G,hG,hGe⟩ := evaluate_boundedAxis dom jets realized g A' arity hB hA 1 false
    obtain ⟨L,hL,hLe⟩ := evaluate_boundedAxis dom jets realized g C' arity hB hC 1 false
    obtain ⟨U,hU,hUe⟩ := value_boundedAxis dom jets realized P arity hB hP
    obtain ⟨V,hV,hVe⟩ := value_boundedAxis dom jets realized A' arity hB hA
    have total := hL.sub ((axisProduct_bounded hU hG).add (axisProduct_bounded hV hF))
    refine ⟨_,total.weight scale hscale,fun t z => ?_⟩
    simp only [axisProduct,ite_true,scale,hLe,hFe,hGe,hUe,hVe,term,factorSlope,splitJet_one_eq,splitJet_two_eq,P,A',C']
    ring

private theorem activeSections_of_raw {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    {A : SourceChoices D} (g : AllGeometry A) (F : Marked.NativeSchedule.HistoryFamily I k)
    (f : ScheduledMoveRows.Readout (pipeline A g F))
    (hm : ∀ J : RowIndex A F, Measurable (J.unweightedPayoff g f))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ x u v, |f x u v| ≤ M) (x : I) :
    (∀ u, RankedSourceIntegrable D (u.apply ((pipeline A g F).first x)).after.skeleton
      (activeWithinTestsV3 (f x u))) ∧
      RankedSourceIntegrable D (F.history x).skeleton
        (activeWithinTestsV3 (signedInner g F f x)) := by
  constructor
  · intro u
    exact withinMoveRankedIntegrableV6_of_bounded_sections _ hM (bound x u)
      (scheduledSignedFixedFirstSections_of_rawRows g F f hm x u)
  · let inner := signedInner g F f x
    have hPair : Measurable (fun w : ℝ × ℝ => (x,w)) := measurable_const.prodMk measurable_id
    have hs (l : MoveSlot (F.history x).vertices k) : Measurable (fun w => inner (l.sample w)) := by
      simpa only [Function.comp_def,inner] using (measurable_signedInner_slot g F f hm l).comp hPair
    have hBorel := fusionUnitMoveMeasurable_of_slotMeasurable (D := D) (F.history x) inner hs
    let B := (4 * ((k+2 : ℕ) : ℝ)^2 + 2 * ((k+2 : ℕ) : ℝ) + 1) * M
    apply withinMoveRankedIntegrableV6_of_bounded_sections (F.history x) (B := B)
      (by unfold B; positivity) _ (rankedSections_of_borel (F.history x) inner hBorel)
    intro u
    let U := u.apply ((pipeline A g F).first x)
    have h := reservedWithinMoveIntegral_abs_leV4 (D := D) U.after (Nat.zero_lt_of_lt U.first.isLt)
      (f x u) hM (fun v _ => bound x u v)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hM)
    have ha : (U.arity : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    gcongr

theorem scheduled_contDiffOn {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (jets : CompensatedSourceRepeatedSourceJetStatement) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A) (g : AllGeometry A) (F : Marked.NativeSchedule.HistoryFamily I k)
    (left right : Fin k) (test : Protection k) (x : I) :
    ContDiffOn ℝ 1 (fun t => (connectedAt A g F x).integral (readout g left right test t x))
      (Icc 0 1) := by
  let C := connectedAt A g F
  let Θ := (x : I) × (u : (C x).FirstChoice) × (C x).SecondChoice u
  let H (z : Θ) := (C z.1).base
  let X (z : Θ) : ConnectedSummand (H z) := (C z.1).summand z.2.1 z.2.2
  obtain ⟨L,hL,hLe⟩ := factorAxis (H := H) dom jets realized g X
    (fun z => (summand_arity (C z.1) z.2.1 z.2.2).2) left right test
  have sections : ActiveConnectedSectionsV3 (C x) (fun t => readout g left right test t x) := by
    intro t ht
    obtain ⟨B,hB,hb⟩ := hL.1 0 (by decide)
    exact activeSections_of_raw g F (readout g left right test t)
      (fun J => rawReadout_measurable J dom g left right test t) hB
      (fun y u v => by
        change |term D A left right test t (X ⟨y,u,v⟩)| ≤ B
        rw [← hLe t ⟨y,u,v⟩]
        exact hb t ht ⟨y,u,v⟩) x
  let axis (i : ℕ) (t : ℝ) (u : (C x).FirstChoice) (v : (C x).SecondChoice u) := L i t ⟨x,u,v⟩
  have e (t : ℝ) : axis 0 t = readout g left right test t x :=
    funext fun u => funext fun v => hLe t ⟨x,u,v⟩
  have hs : ActiveConnectedSectionsV3 (C x) (axis 0) := by
    rw [show axis 0 = (fun t => readout g left right test t x) from funext e]
    exact sections
  have hh := ConnectedAppends.integral_contDiffOn (C x) (Nat.zero_lt_of_lt left.isLt)
    (F := axis) (hL.comp fun z => (⟨x,z⟩ : Θ)) hs
  simpa only [Nat.cast_one, e] using hh

end SKUpper.Route.RestorationSlope
