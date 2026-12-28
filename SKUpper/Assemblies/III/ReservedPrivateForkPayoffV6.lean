module
public import SKUpper.Assemblies.III.ReservedPrivateForkGeometryV6
public import SKUpper.Assemblies.III.PairedReservedNetPhaseV5
public import SKUpper.Marked.GenealogyAttach
import all SKUpper.Assemblies.III.ReservedPrivateForkPrice

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped BigOperators

namespace SKUpper
namespace PrivateForkGeometry

private theorem abs_integral_le_charge {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} {B : ℝ} (hg : Integrable g μ)
    (h : ∀ᵐ z ∂μ, |f z| ≤ g z * B) :
    |∫ z, f z ∂μ| ≤ (∫ z, g z ∂μ) * B := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (f := f) (hg.mul_const B)
    (by simpa only [Real.norm_eq_abs] using h)

private theorem abs_iteratedIntegral_le_charge {Ω Γ : Type} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {μ : Measure Ω} {ν : Ω → Measure Γ} {f g : Ω → Γ → ℝ} {B : ℝ}
    (hgi : ∀ᵐ x ∂μ, Integrable (g x) (ν x))
    (hgo : Integrable (fun x => ∫ y, g x y ∂ν x) μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν x, |f x y| ≤ g x y * B) :
    |∫ x, (∫ y, f x y ∂ν x) ∂μ| ≤ (∫ x, (∫ y, g x y ∂ν x) ∂μ) * B := by
  apply abs_integral_le_charge hgo
  filter_upwards [hgi, h] with x hxi hx
  exact abs_integral_le_charge hxi hx

def withinMoveChargeIntegrable {D : Trial} {k : ℕ} (H : HistoryTree k)
    (g : WithinMove H.vertices k → ℝ) : Prop :=
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  (∀ i, Integrable (fun a => g (.oldFresh i a)) ω) ∧
  ((∀ᵐ a ∂ω, Integrable (fun b => g (.separate a b)) ω) ∧
    Integrable (fun a => ∫ b, g (.separate a b) ∂ω) ω) ∧
  Integrable (fun a => cdf D (choiceAddress D H.skeleton a).2 * g (.same a)) ω ∧
  ((∀ᵐ a ∂ω, Integrable (fun w => g (.branch a w)) (ν a)) ∧
    Integrable (fun a => ∫ w, g (.branch a w) ∂(ν a)) ω)

private theorem withinMoveIntegral_le_charge {D : Trial} {k : ℕ} (H : HistoryTree k)
    (rankLaw : AddressRankMeasureStatement) (hk : 0 < k)
    {f g : WithinMove H.vertices k → ℝ} {B : ℝ}
    (hg : withinMoveChargeIntegrable (D := D) H g)
    (h : ∀ u, ReservedMoveLegalV4 D H u → |f u| ≤ g u * B) :
    |withinMoveIntegral (D := D) H f| ≤ unsignedWithinMoveIntegral (D := D) H g * B := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hlegal : ∀ᵐ b ∂ω, legalChoice D H.skeleton b := (rankLaw D _ _ H.skeleton hk).2.1
  obtain ⟨hgFresh, hgSep, hgSame, hgBranch⟩ := hg
  have hold :
      |∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if hij : i ≠ j then f (.oldPair i j hij) else 0| ≤
        (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if hij : i ≠ j then g (.oldPair i j hij) else 0) * B := by
    simp only [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hij : i = j
    · simp [hij]
    · simpa only [hij, ite_false, dite_eq_left hij] using
        h (.oldPair i j hij) trivial
  have hfresh :
      |2 * (∑ i : Fin k, ∫ a, f (.oldFresh i a) ∂ω)| ≤
        (2 * ∑ i : Fin k, ∫ a, g (.oldFresh i a) ∂ω) * B := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    apply abs_integral_le_charge (hgFresh i)
    filter_upwards [hlegal] with a ha
    exact h (.oldFresh i a) ha
  have hsep :
      |∫ a, (∫ b, f (.separate a b) ∂ω) ∂ω| ≤
        (∫ a, (∫ b, g (.separate a b) ∂ω) ∂ω) * B := by
    apply abs_iteratedIntegral_le_charge hgSep.1 hgSep.2
    filter_upwards [hlegal] with a ha
    filter_upwards [hlegal] with b hb
    exact h (.separate a b) ⟨ha, hb⟩
  have hsame :
      |∫ a, cdf D (choiceAddress D H.skeleton a).2 * f (.same a) ∂ω| ≤
        (∫ a, cdf D (choiceAddress D H.skeleton a).2 * g (.same a) ∂ω) * B := by
    apply abs_integral_le_charge hgSame
    filter_upwards [hlegal] with a ha
    have hc : 0 ≤ cdf D (choiceAddress D H.skeleton a).2 := Paper.parisiCDF_nonneg _ _
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h (.same a) ha) hc
  have hbranch :
      |∫ a, (∫ w, f (.branch a w) ∂ν a) ∂ω| ≤
        (∫ a, (∫ w, g (.branch a w) ∂ν a) ∂ω) * B := by
    apply abs_iteratedIntegral_le_charge hgBranch.1 hgBranch.2
    filter_upwards [hlegal] with a ha
    have hmeas :
        MeasurableSet {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const
        (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    have hwr : ∀ᵐ w ∂ν a, w ∈ Ioo 0 (1 - D.s) :=
      ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hwr, ae_restrict_mem (μ := freeRanks D.s) hmeas] with w hw hlt
    exact h (.branch a w) ⟨ha, hw, hlt⟩
  have triangle (o t s c b : ℝ) : |o - t + s + c + b| ≤ |o| + |t| + |s| + |c| + |b| := by
    linarith only [abs_sub o t, abs_add_le (o - t) s,
      abs_add_le (o - t + s) c, abs_add_le (o - t + s + c) b]
  simp only [unsignedWithinMoveIntegral, withinMoveIntegral, rankedSourceEvaluation,
    integral_zero, mul_zero, add_zero, integral_neg, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
  exact (triangle _ _ _ _ _).trans (by linarith only [hold, hfresh, hsep, hsame, hbranch])

def selectedCharge (D : Trial) {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  if componentClass true O Q .thermal .prefix .privateResidual = some 3 ∨
      componentClass true O Q .prefix .thermal .privateResidual = some 3 then
    |scalarSourceCumulant D X 0 1| else 0

private def selectedMoment (D : Trial) {H : HistoryTree 4} (q : Level)
    (X : ConnectedSummand H) : ℝ :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  scalarSourceCumulant D X 0 1 *
    ((if O = .later ∧ Q = .earlier then
        physicalComponentMoment (D := D) q X .prefix .thermal .privateResidual else 0) +
      (if O = .earlier ∧ Q = .later then
        physicalComponentMoment (D := D) q X .thermal .prefix .privateResidual else 0))

private theorem selectedMoment_le_charge {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (B : ℝ)
    (h₁ : X.history.testedOrigin X.first = .later → X.history.testedOrigin X.second = .earlier →
      |physicalComponentMoment (D := D) q X .prefix .thermal .privateResidual| ≤ B)
    (h₂ : X.history.testedOrigin X.first = .earlier → X.history.testedOrigin X.second = .later →
      |physicalComponentMoment (D := D) q X .thermal .prefix .privateResidual| ≤ B) :
    |selectedMoment D q X| ≤ selectedCharge D X * B := by
  classical
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  change (O = .later → Q = .earlier → _) at h₁
  change (O = .earlier → Q = .later → _) at h₂
  unfold selectedCharge selectedMoment
  dsimp only
  simp only [classFour_selector, and_true, true_and, reduceCtorEq, and_false, or_false, false_or]
  change |scalarSourceCumulant D X 0 1 *
    ((if O = .later ∧ Q = .earlier then _ else 0) +
     (if O = .earlier ∧ Q = .later then _ else 0))| ≤
    (if (O = .earlier ∧ Q = .later) ∨ (O = .later ∧ Q = .earlier) then _ else 0) * B
  by_cases hE : O = .earlier ∧ Q = .later
  · simpa [hE.1, hE.2, abs_mul] using
      mul_le_mul_of_nonneg_left (h₂ hE.1 hE.2) (abs_nonneg (scalarSourceCumulant D X 0 1))
  · by_cases hL : O = .later ∧ Q = .earlier
    · simpa [hL.1, hL.2, abs_mul] using
        mul_le_mul_of_nonneg_left (h₁ hL.1 hL.2) (abs_nonneg (scalarSourceCumulant D X 0 1))
    · simp [hE, hL]

def privateForkUnsignedPacketMassV6 {D : Trial} (A : ConnectedAppends D 4) : ℝ :=
  sourcePrefactor D true * unsignedWithinMoveIntegral (D := D) A.base (fun u =>
    unsignedWithinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => selectedCharge D (A.summand u v)))

def PrivateForkUnsignedChargeOnV6 {D : Trial} (A : ConnectedAppends D 4) : Prop :=
  let g := fun (u : A.FirstChoice) (v : A.SecondChoice u) => selectedCharge D (A.summand u v)
  withinMoveChargeIntegrable (D := D) A.base (fun u =>
    unsignedWithinMoveIntegral (D := D) (u.apply A.first).after (g u)) ∧
  ∀ u, ReservedMoveLegalV4 D A.base u →
    withinMoveChargeIntegrable (D := D) (u.apply A.first).after (g u)

theorem privateForkPacketPriceV6
    (rankLaw : AddressRankMeasureStatement) (jointSpin : JointSpinVersionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {p q : Level} (A : protectedAppendsChoice D p q) {a : ℝ}
    (ha : signedMesh D ≤ a)
    (original : OriginalPrefixPairOnV6 (D := D) p q A.val.base.original)
    (charge : PrivateForkUnsignedChargeOnV6 A.val) :
    |componentClassValueWith D q A.val true 3| ≤ privateForkUnsignedPacketMassV6 A.val *
      (9 * a * thermalMoment D q + 2 * signedMesh D *
        Real.sqrt (thermalMoment D q) * Real.sqrt (reservedOverflowAt D a (p,q))) := by
  classical
  let W := A.val
  let B := 9 * a * thermalMoment D q + 2 * signedMesh D *
    Real.sqrt (thermalMoment D q) * Real.sqrt (reservedOverflowAt D a (p,q))
  let g := fun (u : W.FirstChoice) (v : W.SecondChoice u) => selectedCharge D (W.summand u v)
  let f := fun (u : W.FirstChoice) (v : W.SecondChoice u) => selectedMoment D q (W.summand u v)
  rw [classFour_valueWith]
  simp only [true_and]
  change |sourcePrefactor D true * W.integral f| ≤ _
  unfold privateForkUnsignedPacketMassV6
  have hpref : 0 ≤ sourcePrefactor D true := by
    have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
    unfold sourcePrefactor
    simp only [ite_true]
    exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg _))
  rw [abs_mul, abs_of_nonneg hpref, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hpref
  apply withinMoveIntegral_le_charge W.base rankLaw (by decide) charge.1
  intro u hu
  have hk : 0 < (u.apply W.first).arity := Nat.zero_lt_of_lt (u.apply W.first).first.isLt
  apply withinMoveIntegral_le_charge (u.apply W.first).after rankLaw hk (charge.2 u hu)
  intro v hv
  let X := W.summand u v
  let U := u.apply W.first
  let V := v.apply (W.second u)
  have protect : X.original 2 ≠ X.original 3 := fun h =>
    (by decide : (2 : Fin 4) ≠ 3) (U.keep.spin_injective (V.keep.spin_injective h))
  have hq : pairMeet X.history.original (X.original 2, X.original 3) = q :=
    protectedAppend_pairMeet A u v
  have pay (e : Bool)
      (early : X.history.testedOrigin (if e then X.first else X.second) = .earlier)
      (late : X.history.testedOrigin (if e then X.second else X.first) = .later) :
      |physicalComponentMoment (D := D) q X (if e then .thermal else .prefix)
        (if e then .prefix else .thermal) .privateResidual| ≤ B := by
    have he := selectedOrigin_meet sameOriginalTerminal_of_contraction A u hu v hv
      (if e then X.first else X.second) true early
    have hl := selectedOrigin_meet sameOriginalTerminal_of_contraction A u hu v hv
      (if e then X.second else X.first) false late
    have hp := privateForkPrefixPairOnV6_of_original A u hu v hv e late original
    apply privateForkActualMomentV6 jointSpin dom hρ X p q a ha e protect hq _ _ _ hp
    · cases e
      · exact V.distinct
      · exact fun h => U.distinct (V.keep.spin_injective h)
    · cases e <;> exact he
    · cases e <;> exact hl
  exact selectedMoment_le_charge X q B
    (fun h₁ h₂ => pay false h₂ h₁) (fun h₁ h₂ => pay true h₁ h₂)

def PrivateForkOriginalPrefixPairV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (p q : Level), q < p → ∀ G : OriginalTree 4,
      IsProtectedOriginal p q G → OriginalPrefixPairOnV6 (D := D) p q G

def LegacyPrivateForkUnsignedChargeV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (C G : ℝ), ReservedExteriorDomainV2 D K tag i π C G →
    ∀ᵐ z ∂π, z.2 < z.1 → ∀ h : Nonempty (protectedAppendsChoice D z.1 z.2),
      PrivateForkUnsignedChargeOnV6 (Classical.choice h).val

theorem reservedPrivateForkNativePayoffV6_of_parts
    (rankLaw : AddressRankMeasureStatement) (jointSpin : JointSpinVersionStatement)
    (readout : PrivateForkOriginalPrefixPairV6Statement)
    (unsigned : LegacyPrivateForkUnsignedChargeV6Statement) :
    ReservedPrivateForkNativePayoffStatement := by
  intro D K tag i π a C G domain ha
  have hSec := domain.1
  have dom : sourceTestDomain D K tag := ⟨hSec.1,hSec.2.1,hSec⟩
  classical
  filter_upwards [unsigned D K tag i π C G domain] with z hz
  by_cases hqp : z.2 < z.1
  · unfold componentClassValue classFourUnsignedMass withProtectedAppends
    simp only [hqp, ite_true, decide_true]
    split
    next h =>
      let A : protectedAppendsChoice D z.1 z.2 := Classical.choice h
      have this := privateForkPacketPriceV6 rankLaw jointSpin dom domain.2.1 A ha
        (readout D K tag dom z.1 z.2 hqp _ A.property.1) (hz hqp h)
      exact this
    next => simp
  · simp [classFour_value_zero_of_not_lt D z.1 z.2 hqp, classFourUnsignedMass, hqp]

end PrivateForkGeometry
end SKUpper
