module
public import SKUpper.MarkedAdapters.ActualMarkedFiniteFiveV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.FiniteProfileRegularityV4
import SKUpper.MarkedAdapters.FiniteProfileRegularityProofV5
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper SKUpper.SourceConstruction SKUpper.Marked SKUpper.Marked.FiveScore
open MeasureTheory Set Filter
open scoped Topology BigOperators
open private roundedGraft_eq_of_labeledMeets appendLabel freshLabels_injective
  future_contactTable oldFresh_labelPattern oldFresh_contactTable choice_legalAddress
  twoExit_contactTable from
  SKUpper.MarkedAdapters.RoundedRankLawV4
open private profileMoment_eq_sum_atomsV4 from SKUpper.MarkedAdapters.FiniteProfileRegularityV4
open private roundedGraftTestValue abs_roundedGraftTestValue_le from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

namespace SKUpper.Route.MarkedHeat

theorem roundedFutureGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (b : AddressChoice H.vertices) (w : ℝ)
    (hb : legalChoice D H.skeleton b) (hw : w ∈ Ioo 0 (1 - D.s))
    (hl : (choiceAddress D H.skeleton b).2 < freeQuantile D w)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    roundedGraftTestValue D (A.branch b w) η color P M j =
      roundedGraftTestValue D (B.branch b w) η color P M j := by
  have left : FutureGeometry D H b w (A.branch b w) := hA.2.2.2.2.1 b w hb hw hl
  have right : FutureGeometry D H b w (B.branch b w) := hB.2.2.2.2.1 b w hb hw hl
  have hInjective {C : AddressedAppend H} (h : FutureGeometry D H b w C) :
      Function.Injective (appendLabel C) := by
    obtain ⟨_, _, _, _, _, _, _, f₁, f₂, _, _, _⟩ := h
    exact freshLabels_injective _ f₁ f₂
  apply roundedGraft_eq_of_labeledMeets D _ _ η color P M j hR
  · intro i l
    exact ⟨fun e => congrArg _ (hInjective left e), fun e => congrArg _ (hInjective right e)⟩
  · intro i l
    exact (future_contactTable D _ b w hb left M j i l).trans
      (future_contactTable D _ b w hb right M j i l).symm

theorem roundedOldFreshGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (i : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    roundedGraftTestValue D (A.oldFresh i b) η color P M j =
      roundedGraftTestValue D (B.oldFresh i b) η color P M j := by
  have left : OldFreshGeometry D H i b (A.oldFresh i b) := hA.2.1 i b hb
  have right : OldFreshGeometry D H i b (B.oldFresh i b) := hB.2.1 i b hb
  apply roundedGraft_eq_of_labeledMeets D _ _ η color P M j hR
  · intro u v
    obtain ⟨_, _, e₁, f₁, _, _⟩ := left
    obtain ⟨_, _, e₂, f₂, _, _⟩ := right
    exact (oldFresh_labelPattern _ e₁ f₁ u v).trans (oldFresh_labelPattern _ e₂ f₂ u v).symm
  · intro u v
    exact (oldFresh_contactTable D _ i b hb left M j u v).trans
      (oldFresh_contactTable D _ i b hb right M j u v).symm

theorem roundedFutureIntegral_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (hk : 0 < k) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    let μ := (addressRankMeasure D H.skeleton).prod (freeRanks D.s)
    (∫ x, (roundedWithinTerms D A η color P M j).branch x.1 x.2 ∂μ) =
      ∫ x, (roundedWithinTerms D B η color P M j).branch x.1 x.2 ∂μ := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := SKUpper.Marked.freeRanks_finite D
  let legal : Set (AddressChoice H.vertices) := {b | legalChoice D H.skeleton b}
  let ranks : Set ℝ := Ioo 0 (1 - D.s)
  have hl : MeasurableSet legal := measurable_legalChoice D H.skeleton
  have hr : MeasurableSet ranks := measurableSet_Ioo
  have hlae : ∀ᵐ b ∂ω, b ∈ legal := (addressRankMeasureLaw D _ _ H.skeleton hk).2.1
  have hrae : ∀ᵐ w ∂ν, w ∈ ranks := ae_restrict_mem hr
  have hboth : ∀ᵐ x ∂ω.prod ν, x ∈ legal ×ˢ ranks := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hl.prod hr)).mpr
    filter_upwards [hlae] with b hb
    filter_upwards [hrae] with w hw
    exact ⟨hb, hw⟩
  apply integral_congr_ae
  filter_upwards [hboth] with x hx
  by_cases e : M.round j (choiceAddress D H.skeleton x.1).2 <
      M.round j (freeQuantile D x.2)
  · have hlt : (choiceAddress D H.skeleton x.1).2 < freeQuantile D x.2 :=
      lt_of_not_ge fun h => e.not_ge (M.monotone j h)
    simpa only [roundedWithinTerms, e, ite_true] using
      roundedFutureGraft_eq D A B hA hB x.1 x.2 hx.1 hx.2 hlt η color P M j hR
  · simp only [roundedWithinTerms, e, ite_false]

theorem roundedSeparateGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hc : legalChoice D H.skeleton c)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    roundedGraftTestValue D (A.separate b c) η color P M j =
      roundedGraftTestValue D (B.separate b c) η color P M j := by
  obtain ⟨_, _, la, ra, f₁a, f₂a, da, _, _⟩ := hA.2.2.1 b c hb hc
  obtain ⟨_, _, lb, rb, f₁b, f₂b, db, _, _⟩ := hB.2.2.1 b c hb hc
  have ainj := freshLabels_injective _ f₁a f₂a
  have binj := freshLabels_injective _ f₁b f₂b
  apply roundedGraft_eq_of_labeledMeets D _ _ η color P M j hR
  · intro i l
    exact ⟨fun e => congrArg _ (ainj e), fun e => congrArg _ (binj e)⟩
  · intro i l
    exact (twoExit_contactTable _ (choice_legalAddress hb) (choice_legalAddress hc)
      la ra f₁a f₂a da M j i l).trans
      (twoExit_contactTable _ (choice_legalAddress hb) (choice_legalAddress hc)
        lb rb f₁b f₂b db M j i l).symm

theorem roundedSameGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    roundedGraftTestValue D (A.same b) η color P M j =
      roundedGraftTestValue D (B.same b) η color P M j := by
  obtain ⟨_, la, f₁a, f₂a, da, _, _⟩ := hA.2.2.2.1 b hb
  obtain ⟨_, lb, f₁b, f₂b, db, _, _⟩ := hB.2.2.2.1 b hb
  have ainj := freshLabels_injective _ f₁a f₂a
  have binj := freshLabels_injective _ f₁b f₂b
  have legal := choice_legalAddress hb
  apply roundedGraft_eq_of_labeledMeets D _ _ η color P M j hR
  · intro i l
    exact ⟨fun e => congrArg _ (ainj e), fun e => congrArg _ (binj e)⟩
  · intro i l
    exact (twoExit_contactTable _ legal legal la la f₁a f₂a da M j i l).trans
      (twoExit_contactTable _ legal legal lb lb f₁b f₂b db M j i l).symm

open private roundedAppendMeet oldTerminal from SKUpper.MarkedAdapters.RoundedRankLawV4
open private vertexMeet_old_pair nativeMeet_eq_vertexMeet from
  SKUpper.MarkedAdapters.RoundedRankGeometryV4

theorem roundedOldPair_invariant {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (i l : Fin k) (hil : i ≠ l)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    roundedGraftTestValue D (A.oldPair i l hil) η color P M j =
      roundedGraftTestValue D (B.oldPair i l hil) η color P M j := by
  let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
  have role_eq (C : AddressedSource D H) (hc : CanonicalAppendGeometry C) (u : Fin k ⊕ Bool) :
      appendLabel (C.oldPair i l hil) u = (C.oldPair i l hil).keep.spin (owner u) := by
    rcases u with u | u
    · rfl
    · cases u
      · exact (hc.1 i l hil).1
      · exact (hc.1 i l hil).2.1
  have table (C : AddressedSource D H) (hc : CanonicalAppendGeometry C) (u w : Fin k ⊕ Bool) :
      roundedAppendMeet (C.oldPair i l hil) M j u w =
        M.round j (addressMeet H.skeleton (oldTerminal H (owner u)) (oldTerminal H (owner w))) := by
    let E := C.oldPair i l hil
    change M.round j (meetLevel E.after.original.level (E.after.original.labels (appendLabel E u))
      (E.after.original.labels (appendLabel E w))) = _
    rw [nativeMeet_eq_vertexMeet, role_eq C hc u, role_eq C hc w]
    exact congrArg (M.round j) (vertexMeet_old_pair E (owner u) (owner w))
  apply roundedGraft_eq_of_labeledMeets D _ _ η color P M j hR
  · intro u w
    rw [role_eq A hA u, role_eq A hA w, role_eq B hB u, role_eq B hB w]
    exact (A.oldPair i l hil).keep.spin_injective.eq_iff.trans
      (B.oldPair i l hil).keep.spin_injective.eq_iff.symm
  · intro u w
    exact (table A hA u w).trans (table B hB u w).symm
public theorem roundedWithinEvaluation_invariant {k : ℕ} {H : HistoryTree k}
    (D : Trial) (hk : 0 < k) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j)) :
    roundedWithinEvaluation D A η color P M j =
      roundedWithinEvaluation D B η color P M j := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let F := roundedWithinTerms D A η color P M j
  let G := roundedWithinTerms D B η color P M j
  let _ := finite_addressRankMeasure D H.skeleton
  let legal : Set (AddressChoice H.vertices) := {b | legalChoice D H.skeleton b}
  have hlegal : MeasurableSet legal := measurable_legalChoice D H.skeleton
  have hlae : ∀ᵐ b ∂ω, b ∈ legal := (addressRankMeasureLaw D _ _ H.skeleton hk).2.1
  have hboth : ∀ᵐ x ∂ω.prod ω, x ∈ legal ×ˢ legal := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hlegal.prod hlegal)).mpr
    filter_upwards [hlae] with b hb
    filter_upwards [hlae] with c hc
    exact ⟨hb, hc⟩
  have old (i l : Fin k) : F.oldPair i l = G.oldPair i l := by
    by_cases h : i ≠ l
    · simpa only [F, G, roundedWithinTerms, dite_eq_left h] using
        roundedOldPair_invariant D A B hA hB i l h η color P M j hR
    · simp only [F, G, roundedWithinTerms, dite_eq_right h]
  have fresh (i : Fin k) : (∫ b, F.oldFresh i b ∂ω) = ∫ b, G.oldFresh i b ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlae] with b hb
    exact roundedOldFreshGraft_eq D A B hA hB i b hb η color P M j hR
  have separate : (∫ z, F.separate z.1 z.2 ∂ω.prod ω) =
      ∫ z, G.separate z.1 z.2 ∂ω.prod ω := by
    apply integral_congr_ae
    filter_upwards [hboth] with z hz
    exact roundedSeparateGraft_eq D A B hA hB z.1 z.2 hz.1 hz.2 η color P M j hR
  have same : (∫ b, F.same b ∂ω) = ∫ b, G.same b ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlae] with b hb
    let mass := Paper.parisiCDF (D.profile.val.map (M.round j))
      (M.round j (choiceAddress D H.skeleton b).2)
    change mass * roundedGraftTestValue D (A.same b) η color P M j =
      mass * roundedGraftTestValue D (B.same b) η color P M j
    rw [roundedSameGraft_eq D A B hA hB b hb η color P M j hR]
  have branch : (∫ z, F.branch z.1 z.2 ∂ω.prod ν) = ∫ z, G.branch z.1 z.2 ∂ω.prod ν :=
    roundedFutureIntegral_eq D hk A B hA hB η color P M j hR
  change
    (∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else F.oldPair i l) -
      2 * (∑ i : Fin k, ∫ b, F.oldFresh i b ∂ω) +
      (∫ z, F.separate z.1 z.2 ∂ω.prod ω) +
      (∫ b, F.same b ∂ω) + (∫ z, F.branch z.1 z.2 ∂ω.prod ν) =
    (∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else G.oldPair i l) -
      2 * (∑ i : Fin k, ∫ b, G.oldFresh i b ∂ω) +
      (∫ z, G.separate z.1 z.2 ∂ω.prod ω) +
      (∫ b, G.same b ∂ω) + (∫ z, G.branch z.1 z.2 ∂ω.prod ν)
  simp only [old, fresh, separate, same, branch]

@[expose] public def FiniteFiveRemainderOn (D : Trial) (source : SourceChoices D) : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
  ∀ (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k),
  ∀ x ∈ Icc (0 : ℝ) 1,
    let M := sourceMesh H.original
    let η := sourceAxis ζ color x
    Tendsto (fun j => profileSlope (profileMoment D H ζ color P) j x -
      rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
        roundedWithinEvaluation D (source k H) η color P M j)) atTop (𝓝 0)

public theorem finiteFiveRemainder_of_oneSource
    (one : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
      ∃ source : SourceChoices D, RealizedSourceChoices D source ∧ FiniteFiveRemainderOn D source) :
    FiniteFiveRemainderV4 := by
  intro D K tag domain choices realized k H hk ζ color P x hx
  obtain ⟨source, hsource, finite⟩ := one D K tag domain
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  have row : AdmissibleRow (twoProbeRow D η) :=
    (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η
  have agree (j : ℕ) : roundedWithinEvaluation D (choices k H) η color P M j =
      roundedWithinEvaluation D (source k H) η color P M j :=
    roundedWithinEvaluation_invariant D hk (choices k H) (source k H)
      (realized k H hk).1 (hsource k H hk).1 η color P M j (admissible_rounded _ row M j)
  change Tendsto (fun j => profileSlope (profileMoment D H ζ color P) j x -
    rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
      roundedWithinEvaluation D (choices k H) η color P M j)) atTop (𝓝 0)
  simp_rw [agree]
  exact finite k H hk ζ color P x hx

public theorem profileSlope_eq_sum_atoms {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) (j : ℕ)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    profileSlope (profileMoment D H ζ color P) j x =
      ∑ σ, P σ * profileSlope (profileMoment D H ζ color (sourceSpinAtomV4 D σ)) j x := by
  classical
  have hD (σ : Fin k → SourceSpin D) :
      HasDerivWithinAt (profileMoment D H ζ color (sourceSpinAtomV4 D σ) j)
        (profileSlope (profileMoment D H ζ color (sourceSpinAtomV4 D σ)) j x) (Icc 0 1) x :=
    ((finiteProfileRegularityV5 D K tag dom k H hk ζ color (sourceSpinAtomV4 D σ) j).1
      x hx).hasDerivWithinAt
  have hEq (y : ℝ) : profileMoment D H ζ color P j y =
      ∑ σ, P σ * profileMoment D H ζ color (sourceSpinAtomV4 D σ) j y :=
    profileMoment_eq_sum_atomsV4 D H ζ color P j y
      ((physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 (sourceAxis ζ color y))
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun σ _ => (hD σ).const_mul (P σ))
  exact (h.congr (fun y _ => hEq y) (hEq x)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private theorem integral_atoms {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (P : ι → ℝ) (f : Ω → ℝ) (g : ι → Ω → ℝ)
    (hm : ∀ σ, Integrable (g σ) μ) (he : ∀ a, f a = ∑ σ, P σ * g σ a) :
    (∫ a, f a ∂μ) = ∑ σ, P σ * ∫ a, g σ a ∂μ := by
  simp_rw [he]
  rw [integral_finsetSum _ (fun σ _ => (hm σ).const_mul (P σ))]
  simp only [integral_const_mul]

private theorem roundedGraft_eq_sum_atoms (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (hr : AdmissibleRow (twoProbeRow D ζ)) :
    roundedGraftTestValue D B ζ color P M j = ∑ σ, P σ *
      roundedGraftTestValue D B ζ color (sourceSpinAtomV4 D σ) M j := by
  classical
  let G := M.tree B.after.original j
  let R := M.row (twoProbeRow D ζ) j
  let μ := rawLaw R G.level G.tree
  let read := fun y : RawSample ((D.N-1)+2) G.tree => fun i =>
    spinAt (E := QuantitativePaper.VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2
  let pair := sourcePairTest D color (sourceDefect D)
    (meetLevel G.level (G.labels B.first) (G.labels B.second))
  have hRead : Measurable read := Measurable.of_eval fun i =>
    (FourPapersCommon.measurable_observationLeafSpin _ _).comp measurable_snd
  have : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 _ _ (admissible_rounded _ hr M j)).2.2.2.2.2.2.2
    _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let test := fun (T : SourceTest D k) (τ : Fin B.arity → SourceSpin D) =>
    T (τ ∘ B.keep.spin) * pair (τ B.first) (τ B.second)
  change (∫ a, test P (read a) ∂μ) =
    ∑ σ, P σ * ∫ a, test (sourceSpinAtomV4 D σ) (read a) ∂μ
  apply integral_atoms
  · intro σ
    have hTest : Measurable (test (sourceSpinAtomV4 D σ)) := Measurable.of_discrete
    refine (integrable_const (2 : ℝ)).mono' (hTest.comp hRead).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    by_cases h : read y ∘ B.keep.spin = σ
    · simp only [test, sourceSpinAtomV4, ite_eq_left h, one_mul]
      exact abs_sourcePairTest_le _ _ _ _ _
    · simp [test, sourceSpinAtomV4, h]
  · intro a
    simp [test, sourceSpinAtomV4, mul_ite, eq_comm]

private theorem sum_atoms_comm {ι α : Type} [Fintype ι] [Fintype α]
    (P : ι → ℝ) (g : ι → α → ℝ) :
    (∑ a, ∑ σ, P σ * g σ a) = ∑ σ, P σ * ∑ a, g σ a := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

public theorem roundedWithinEvaluation_eq_sum_atoms (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (hr : AdmissibleRow (twoProbeRow D ζ))
    (sections : ∀ σ, RoundedWithinSections D A ζ color (sourceSpinAtomV4 D σ) M) :
    roundedWithinEvaluation D A ζ color P M j = ∑ σ, P σ *
      roundedWithinEvaluation D A ζ color (sourceSpinAtomV4 D σ) M j := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := by unfold ν freeRanks; infer_instance
  let F := fun T => roundedWithinTerms D A ζ color T M j
  let atom := sourceSpinAtomV4 D (k := k)
  have hg (B : AddressedAppend H) := roundedGraft_eq_sum_atoms D B ζ color P M j hr
  have hb (B : AddressedAppend H) (σ : Fin k → SourceSpin D) :
      |roundedGraftTestValue D B ζ color (atom σ) M j| ≤ 2 := by
    have h := abs_roundedGraftTestValue_le D B ζ color (atom σ) M j hr 1 zero_le_one
      (fun τ => by by_cases h : τ = σ <;> simp [atom, sourceSpinAtomV4, h])
    simpa only [one_mul] using h
  have bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (f : Ω → ℝ) (hm : AEStronglyMeasurable f μ) (h : ∀ a, |f a| ≤ 2) : Integrable f μ :=
    (integrable_const (2 : ℝ)).mono' hm (.of_forall fun a => by
      simpa only [Real.norm_eq_abs] using h a)
  have old (i l : Fin k) :
      (if i = l then 0 else (F P).oldPair i l) =
        ∑ σ, P σ * (if i = l then 0 else (F (atom σ)).oldPair i l) := by
    by_cases h : i = l
    · simp [h]
    · simpa only [F, roundedWithinTerms, ite_eq_right h, dite_eq_left h] using hg (A.oldPair i l h)
  have fresh (i : Fin k) :
      (∫ a, (F P).oldFresh i a ∂ω) = ∑ σ, P σ * ∫ a, (F (atom σ)).oldFresh i a ∂ω :=
    integral_atoms ω P _ _ (fun σ => bound ω _ ((sections σ j).1 i) (fun a => hb (A.oldFresh i a) σ))
      (fun a => hg (A.oldFresh i a))
  have separate :
      (∫ p, (F P).separate p.1 p.2 ∂ω.prod ω) =
        ∑ σ, P σ * ∫ p, (F (atom σ)).separate p.1 p.2 ∂ω.prod ω :=
    integral_atoms (ω.prod ω) P _ _ (fun σ =>
      bound _ _ (sections σ j).2.1 (fun p => hb (A.separate p.1 p.2) σ))
      (fun p => hg (A.separate p.1 p.2))
  have same :
      (∫ a, (F P).same a ∂ω) = ∑ σ, P σ * ∫ a, (F (atom σ)).same a ∂ω := by
    apply integral_atoms ω P
    · intro σ
      refine bound ω _ (sections σ j).2.2.1 (fun a => ?_)
      dsimp only [F, roundedWithinTerms]
      rw [abs_mul, abs_of_nonneg (Paper.parisiCDF_nonneg _ _), ← one_mul (2 : ℝ)]
      exact mul_le_mul (Paper.parisiCDF_le_one _ _) (hb (A.same a) σ) (abs_nonneg _) zero_le_one
    · intro a
      dsimp only [F, roundedWithinTerms]
      rw [hg (A.same a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
  have branch :
      (∫ p, (F P).branch p.1 p.2 ∂ω.prod ν) =
        ∑ σ, P σ * ∫ p, (F (atom σ)).branch p.1 p.2 ∂ω.prod ν := by
    apply integral_atoms (ω.prod ν) P
    · intro σ
      refine bound _ _ (sections σ j).2.2.2 (fun p => ?_)
      dsimp only [F, roundedWithinTerms]
      split_ifs
      · exact hb (A.branch p.1 p.2) σ
      · norm_num
    · intro p
      dsimp only [F, roundedWithinTerms]
      split_ifs
      · exact hg (A.branch p.1 p.2)
      · simp
  change (∑ i, ∑ l, if i = l then 0 else (F P).oldPair i l) -
      2 * (∑ i, ∫ a, (F P).oldFresh i a ∂ω) +
      (∫ p, (F P).separate p.1 p.2 ∂ω.prod ω) + (∫ a, (F P).same a ∂ω) +
      (∫ p, (F P).branch p.1 p.2 ∂ω.prod ν) =
    ∑ σ, P σ * ((∑ i, ∑ l, if i = l then 0 else (F (atom σ)).oldPair i l) -
      2 * (∑ i, ∫ a, (F (atom σ)).oldFresh i a ∂ω) +
      (∫ p, (F (atom σ)).separate p.1 p.2 ∂ω.prod ω) + (∫ a, (F (atom σ)).same a ∂ω) +
      (∫ p, (F (atom σ)).branch p.1 p.2 ∂ω.prod ν))
  simp_rw [old, fresh, separate, same, branch, sum_atoms_comm]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  congr 4
  exact Finset.sum_congr rfl fun σ _ => by ring

@[expose] public def AtomRemainderOn (D : Trial) (source : SourceChoices D) : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
      ∀ (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D),
      ∀ x ∈ Icc (0 : ℝ) 1,
        let M := sourceMesh H.original
        let η := sourceAxis ζ color x
        Tendsto (fun j => profileSlope (profileMoment D H ζ color (sourceSpinAtomV4 D σ)) j x -
          rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
            roundedWithinEvaluation D (source k H) η color (sourceSpinAtomV4 D σ) M j)) atTop (𝓝 0)

public theorem finiteFiveRemainderOn_of_atoms (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (source : SourceChoices D)
    (realized : RealizedSourceChoices D source)
    (atoms : AtomRemainderOn D source) :
    FiniteFiveRemainderOn D source := by
  classical
  intro k H hk ζ color P x hx
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  let Z := fun j => rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2)
  let S := fun T j => profileSlope (profileMoment D H ζ color T) j x
  let R := fun T j => roundedWithinEvaluation D (source k H) η color T M j
  let atom := sourceSpinAtomV4 D (k := k)
  have hr : AdmissibleRow (twoProbeRow D η) :=
    (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 η
  have sections σ := roundedRankSectionsV4 D K tag dom source realized k H hk η color (atom σ)
  have hAtom (σ : Fin k → SourceSpin D) :
      Tendsto (fun j => S (atom σ) j - Z j * R (atom σ) j) atTop (𝓝 0) := by
    simpa only [S, R, Z, ← mul_assoc] using atoms k H hk ζ color σ x hx
  have h := tendsto_finsetSum Finset.univ (fun σ _ => (hAtom σ).const_mul (P σ))
  simp only [mul_zero, Finset.sum_const_zero] at h
  simp only [← mul_assoc]
  apply h.congr
  intro j
  change (∑ σ, P σ * (S (atom σ) j - Z j * R (atom σ) j)) = S P j - Z j * R P j
  have hS : S P j = ∑ σ, P σ * S (atom σ) j :=
    profileSlope_eq_sum_atoms K tag dom H hk ζ color P j x hx
  have hR : R P j = ∑ σ, P σ * R (atom σ) j :=
    roundedWithinEvaluation_eq_sum_atoms D (source k H) η color P M j hr sections
  rw [hS, hR, Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

public theorem finiteFiveRemainder_of_meshwise_atoms
    (atoms : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
      ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
      ∀ (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D),
      ∀ x ∈ Icc (0 : ℝ) 1,
        ∃ A : ℕ → AddressedSource D H, (∀ j, CanonicalAppendGeometry (A j)) ∧
          let M := sourceMesh H.original
          let η := sourceAxis ζ color x
          Tendsto (fun j => profileSlope (profileMoment D H ζ color (sourceSpinAtomV4 D σ)) j x -
            rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
              roundedWithinEvaluation D (A j) η color (sourceSpinAtomV4 D σ) M j)) atTop (𝓝 0)) :
    FiniteFiveRemainderV4 := by
  intro D K tag dom source realized
  apply finiteFiveRemainderOn_of_atoms D K tag dom source realized
  intro k H hk ζ color σ x hx
  obtain ⟨A, hA, hLimit⟩ := atoms D K tag dom k H hk ζ color σ x hx
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  let P := sourceSpinAtomV4 D σ
  have hr : AdmissibleRow (twoProbeRow D η) :=
    (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 η
  have agree (j : ℕ) : roundedWithinEvaluation D (source k H) η color P M j =
      roundedWithinEvaluation D (A j) η color P M j :=
    roundedWithinEvaluation_invariant D hk (source k H) (A j) (realized k H hk).1 (hA j)
      η color P M j (admissible_rounded _ hr M j)
  change Tendsto (fun j => profileSlope (profileMoment D H ζ color P) j x -
    rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
      roundedWithinEvaluation D (source k H) η color P M j)) atTop (𝓝 0)
  simp_rw [agree]
  exact hLimit

public theorem normalizedResponse_of_oneSourceAtoms
    (one : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
      ∃ source : SourceChoices D, RealizedSourceChoices D source ∧ AtomRemainderOn D source) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement := by
  apply normalizedMarkedResponse_and_comparison_from_finiteFiveV4
  apply finiteFiveRemainder_of_oneSource
  intro D K tag dom
  obtain ⟨source,realized,atoms⟩ := one D K tag dom
  exact ⟨source,realized,finiteFiveRemainderOn_of_atoms D K tag dom source realized atoms⟩

end SKUpper.Route.MarkedHeat
