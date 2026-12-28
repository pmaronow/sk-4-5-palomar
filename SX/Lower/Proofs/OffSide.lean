module
public import SX.Lower.Statements.Off
import UQSideDeparture
import UQPanelFrame
import UQMixedFresh
import EnergyThermalSpineSlot
import ShortMixedPrefixTrim
import ShortMixedPrefixRetime
import ShortMixedForkMean
import HeatCombPanel
import EnergyDetachedSideAverage
import HeatCombPrefix
import KSitesMovingGeometry
import HeatFarSelection
import HeatTwoRetime
import ShortMixedResidualPayoff
import EnergyThermalSignedMoments
import PathAverage
import LowerTranslatedBudget
import ShortMixedAnchorForkRead
import ShortMixedForkWeighted
import ShortMixedAnchorPriceRead
import ShortMixedProjectionReadout
import UQBothExteriorSites
import UQMixedPair
import HeatTwoClassify
import HeatCombPanel

namespace SKSharp.Lower.Proofs
open SKSharp.Low
open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000

section Indep
variable {X : Type} (D : Trial)

private def topL (l r : CompactForest X) (x : X) : Prop :=
  x ∈ CompactTree.forestLabels l ∨ x ∈ CompactTree.forestLabels r

private def sameFork : Spine X → X → X → Prop
  | .hole, _, _ => False
  | .fork _ l S r, x, y => (topL l r x ∧ topL l r y) ∨ (¬ topL l r x ∧ ¬ topL l r y ∧ sameFork S x y)

private theorem sameFork_symm : ∀ (S : Spine X) {x y : X}, sameFork S x y → sameFork S y x
  | .hole, _, _, h => h
  | .fork _ l S r, _, _, h => by
    simp only [sameFork] at h ⊢
    rcases h with h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr ⟨h.2.1, h.1, sameFork_symm S h.2.2⟩

private theorem shape_forest_labels (t : CompactForest X) :
    forestShapeLabels (forestShapeOf t).1 = CompactTree.forestLabels t := by
  rw [← labels_realizeForest _ (forestShapeOf t).2, realize_forestShapeOf]

private theorem spin_fork (z : Level) (l r : CompactForest X) (S : Spine X)
    (hnd : (Spine.fork z l S r).labels.Nodup) (ζ : SideOutcome D.N (Spine.fork z l S r)) (x : X) :
    sideSpin D (Spine.fork z l S r) ζ x =
      if x ∈ CompactTree.forestLabels l then
        forestReadName (Configuration D.N) (forestShapeOf l).1 x ζ.1
      else if x ∈ CompactTree.forestLabels r then
        forestReadName (Configuration D.N) (forestShapeOf r).1 x ζ.2.1
      else sideSpin D S ζ.2.2 x := by
  let T : Spine X := .fork z l S r
  have ht : (shapeLabels (.fork T.sideShape)).count x ≤ 1 := by
    rw [shapeLabels, T.sideShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hnd x
  have hcnt : (forestShapeLabels (forestShapeOf l).1).count x +
      (forestShapeLabels (forestShapeOf r).1).count x + S.labels.count x ≤ 1 := by
    have := Multiset.nodup_iff_count_le_one.mp hnd x
    simp only [shape_forest_labels, Spine.labels, Multiset.count_add] at this ⊢
    omega
  by_cases hl : x ∈ CompactTree.forestLabels l
  · simp only [hl, ↓reduceIte]
    have hl' : x ∈ forestShapeLabels (forestShapeOf l).1 := by rwa [shape_forest_labels]
    obtain ⟨b, hb⟩ := occursForest_exists x (forestShapeOf l).1 ζ.1 hl'
    exact (readName_of_occurs (.fork T.sideShape) ζ x ht (.inl hb)).trans
      (readName_of_occurs (.fork (forestShapeOf l).1) ζ.1 x (by rw [shapeLabels]; omega) hb).symm
  · simp only [hl, ↓reduceIte]
    by_cases hr : x ∈ CompactTree.forestLabels r
    · simp only [hr, ↓reduceIte]
      have hr' : x ∈ forestShapeLabels (forestShapeOf r).1 := by rwa [shape_forest_labels]
      obtain ⟨b, hb⟩ := occursForest_exists x (forestShapeOf r).1 ζ.2.1 hr'
      exact (readName_of_occurs (.fork T.sideShape) ζ x ht (.inr (.inl hb))).trans
        (readName_of_occurs (.fork (forestShapeOf r).1) ζ.2.1 x (by rw [shapeLabels]; omega) hb).symm
    · simp only [hr, ↓reduceIte]
      by_cases hs : x ∈ S.labels
      · have hs' : x ∈ forestShapeLabels S.sideShape := by rwa [S.sideShape_labels]
        obtain ⟨b, hb⟩ := occursForest_exists x S.sideShape ζ.2.2 hs'
        have htS : (shapeLabels (.fork S.sideShape)).count x ≤ 1 := by
          rw [shapeLabels, S.sideShape_labels]; omega
        exact (readName_of_occurs (.fork T.sideShape) ζ x ht (.inr (.inr hb))).trans
          (readName_of_occurs (.fork S.sideShape) ζ.2.2 x htS hb).symm
      · have h1 : ¬ ∃ s, occurs x s (.fork T.sideShape) ζ := by
          rintro ⟨s, hs'⟩
          have := occurs_mem x s (CompactShape.fork T.sideShape) ζ hs'
          rw [shapeLabels, T.sideShape_labels] at this
          simp only [T, Spine.labels, Multiset.mem_add] at this
          tauto
        have h2 : ¬ ∃ s, occurs x s (.fork S.sideShape) ζ.2.2 := by
          rintro ⟨s, hs'⟩
          have := occurs_mem x s _ _ hs'
          rw [shapeLabels, S.sideShape_labels] at this
          exact hs this
        change readName _ _ x = readName _ _ x
        unfold readName
        split_ifs <;> first | rfl | (exfalso; tauto)

private theorem kernel_fork_apply (z : Level) (l r : CompactForest X) (S : Spine X) (ω : Sample D) :
    (Spine.fork z l S r).trialSideKernel D ω =
      (trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2 ω).prod
        ((trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2 ω).prod (S.trialSideKernel D ω)) := by
  let L := trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2
  let R := trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2
  let J := S.trialSideKernel D
  let _ : IsMarkovKernel L := trialPathForest_markov D z _ _
  let _ : IsMarkovKernel R := trialPathForest_markov D z _ _
  let _ : IsMarkovKernel J := S.trialSideKernel_markov D
  change (L ×ₖ (R ×ₖ J)) ω = (L ω).prod ((R ω).prod (J ω))
  rw [Kernel.prod_apply, Kernel.prod_apply]

private theorem integral_fork (z : Level) (l r : CompactForest X) (S : Spine X)
    (F : SideOutcome D.N (Spine.fork z l S r) → ℝ) (ω : Sample D) :
    (∫ ζ, F ζ ∂(Spine.fork z l S r).trialSideKernel D ω) =
      ∫ a, ∫ b, ∫ c, F (a, (b, c)) ∂S.trialSideKernel D ω
        ∂trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2 ω
        ∂trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2 ω := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf l).1
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf r).1
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsMarkovKernel (trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2) :=
    trialPathForest_markov D z _ _
  let _ : IsMarkovKernel (trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2) :=
    trialPathForest_markov D z _ _
  let _ : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  rw [kernel_fork_apply]
  change (∫ ζ : ForestOutcome (Configuration D.N) (forestShapeOf l).1 ×
      (ForestOutcome (Configuration D.N) (forestShapeOf r).1 × SideOutcome D.N S), F ζ
      ∂(trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2 ω).prod
        ((trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2 ω).prod (S.trialSideKernel D ω))) = _
  refine (integral_prod (fun p : ForestOutcome (Configuration D.N) (forestShapeOf l).1 ×
      (ForestOutcome (Configuration D.N) (forestShapeOf r).1 × SideOutcome D.N S) => F p)
      Integrable.of_finite).trans (integral_congr_ae (.of_forall fun a => ?_))
  exact integral_prod (fun q : ForestOutcome (Configuration D.N) (forestShapeOf r).1 × SideOutcome D.N S =>
    F (a, q)) Integrable.of_finite

private theorem integral_side_const (S : Spine X) (c : ℝ) (ω : Sample D) :
    (∫ _ζ, c ∂S.trialSideKernel D ω) = c := by
  let _ : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  simp

private theorem integral_forest_const (z : Level) (l : CompactForest X) (c : ℝ) (ω : Sample D) :
    (∫ _a, c ∂trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2 ω) = c := by
  let _ : IsMarkovKernel (trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2) :=
    trialPathForest_markov D z _ _
  simp

private def IndepAt (S : Spine X) : Prop :=
  ∀ (M1 M2 : X → Prop), (∀ x, M1 x → x ∈ S.labels) → (∀ y, M2 y → y ∈ S.labels) →
    (∀ x y, M1 x → M2 y → ¬ sameFork S x y) →
    ∀ (Φ Ψ : (X → Configuration D.N) → ℝ),
    (∀ f g, (∀ x, M1 x → f x = g x) → Φ f = Φ g) →
    (∀ f g, (∀ x, M2 x → f x = g x) → Ψ f = Ψ g) → ∀ ω : Sample D,
    (∫ ζ, Φ (sideSpin D S ζ) * Ψ (sideSpin D S ζ) ∂S.trialSideKernel D ω) =
      (∫ ζ, Φ (sideSpin D S ζ) ∂S.trialSideKernel D ω) *
        (∫ ζ, Ψ (sideSpin D S ζ) ∂S.trialSideKernel D ω)

private theorem indep_step (z : Level) (l r : CompactForest X) (S : Spine X)
    (hnd : (Spine.fork z l S r).labels.Nodup) (ih : IndepAt D S)
    (M1 M2 : X → Prop) (h1 : ∀ x, M1 x → x ∈ (Spine.fork z l S r).labels)
    (h2 : ∀ y, M2 y → y ∈ (Spine.fork z l S r).labels)
    (hd : ∀ x y, M1 x → M2 y → ¬ sameFork (Spine.fork z l S r) x y)
    (htop : ∀ x, M1 x → ¬ topL l r x)
    (Φ Ψ : (X → Configuration D.N) → ℝ)
    (hΦ : ∀ f g, (∀ x, M1 x → f x = g x) → Φ f = Φ g)
    (hΨ : ∀ f g, (∀ x, M2 x → f x = g x) → Ψ f = Ψ g) (ω : Sample D) :
    (∫ ζ, Φ (sideSpin D (Spine.fork z l S r) ζ) * Ψ (sideSpin D (Spine.fork z l S r) ζ)
        ∂(Spine.fork z l S r).trialSideKernel D ω) =
      (∫ ζ, Φ (sideSpin D (Spine.fork z l S r) ζ) ∂(Spine.fork z l S r).trialSideKernel D ω) *
        (∫ ζ, Ψ (sideSpin D (Spine.fork z l S r) ζ) ∂(Spine.fork z l S r).trialSideKernel D ω) := by
  have hS : S.labels.Nodup := by
    have h := hnd
    simp only [Spine.labels] at h
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp h).1).2.1
  have hmemS (x : X) (hx : x ∈ (Spine.fork z l S r).labels) (ht : ¬ topL l r x) : x ∈ S.labels := by
    simp only [Spine.labels, Multiset.mem_add, topL] at hx ht
    tauto
  let readTop (a : ForestOutcome (Configuration D.N) (forestShapeOf l).1)
      (b : ForestOutcome (Configuration D.N) (forestShapeOf r).1)
      (g : X → Configuration D.N) : X → Configuration D.N :=
    fun x => if x ∈ CompactTree.forestLabels l then
        forestReadName (Configuration D.N) (forestShapeOf l).1 x a
      else if x ∈ CompactTree.forestLabels r then
        forestReadName (Configuration D.N) (forestShapeOf r).1 x b
      else g x
  have hread (ζ : SideOutcome D.N (Spine.fork z l S r)) :
      sideSpin D (Spine.fork z l S r) ζ = readTop ζ.1 ζ.2.1 (sideSpin D S ζ.2.2) :=
    funext fun x => spin_fork D z l r S hnd ζ x
  have hΦ0 (ζ : SideOutcome D.N (Spine.fork z l S r)) :
      Φ (sideSpin D (Spine.fork z l S r) ζ) = Φ (sideSpin D S ζ.2.2) := by
    apply hΦ
    intro x hx
    rw [hread]
    have ht := htop x hx
    simp only [topL, not_or] at ht
    simp only [readTop, ht.1, ht.2, ↓reduceIte]
  let M2' : X → Prop := fun y => M2 y ∧ ¬ topL l r y
  have hih (a : ForestOutcome (Configuration D.N) (forestShapeOf l).1)
      (b : ForestOutcome (Configuration D.N) (forestShapeOf r).1) :=
    ih M1 M2' (fun x hx => hmemS x (h1 x hx) (htop x hx))
      (fun y hy => hmemS y (h2 y hy.1) hy.2)
      (fun x y hx hy hs => hd x y hx hy.1 (Or.inr ⟨htop x hx, hy.2, hs⟩))
      Φ (fun g => Ψ (readTop a b g)) hΦ (fun f g hfg => hΨ _ _ (fun y hy => by
        simp only [readTop]
        split_ifs with h3 h4
        · rfl
        · rfl
        · exact hfg y ⟨hy, by simp only [topL]; tauto⟩)) ω
  let μL := trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2 ω
  let μR := trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2 ω
  let μ0 := S.trialSideKernel D ω
  have _ : IsProbabilityMeasure μL := (trialPathForest_markov D z _ _).isProbabilityMeasure ω
  have _ : IsProbabilityMeasure μR := (trialPathForest_markov D z _ _).isProbabilityMeasure ω
  let E0 := ∫ c, Φ (sideSpin D S c) ∂μ0
  rw [integral_fork, integral_fork, integral_fork]
  have eΦ : (∫ a, ∫ b, ∫ c, Φ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0 ∂μR ∂μL) = E0 := by
    have h : ∀ a b, (∫ c, Φ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0) = E0 := fun a b =>
      integral_congr_ae (.of_forall fun c => hΦ0 (a, (b, c)))
    simp only [h, integral_const, probReal_univ, one_smul]
  have inner : ∀ a b, (∫ c, Φ (sideSpin D (Spine.fork z l S r) (a, (b, c))) *
      Ψ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0) =
      E0 * ∫ c, Ψ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0 := by
    intro a b
    have h := hih a b
    have e2 : (∫ c, Φ (sideSpin D (Spine.fork z l S r) (a, (b, c))) *
        Ψ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0) =
        ∫ c, Φ (sideSpin D S c) * Ψ (readTop a b (sideSpin D S c)) ∂μ0 :=
      integral_congr_ae (.of_forall fun c =>
        congrArg₂ (· * ·) (hΦ0 (a, (b, c))) (congrArg Ψ (hread (a, (b, c)))))
    have e3 : (∫ c, Ψ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0) =
        ∫ c, Ψ (readTop a b (sideSpin D S c)) ∂μ0 :=
      integral_congr_ae (.of_forall fun c => congrArg Ψ (hread (a, (b, c))))
    rw [e2, e3]
    exact h
  rw [eΦ]
  calc _ = ∫ a, ∫ b, E0 * ∫ c, Ψ (sideSpin D (Spine.fork z l S r) (a, (b, c))) ∂μ0 ∂μR ∂μL :=
        integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b => inner a b))
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun a => integral_const_mul _ _)

private theorem indep (S : Spine X) (hnd : S.labels.Nodup) : IndepAt D S := by
  induction S with
  | hole =>
    intro M1 M2 _ _ _ Φ Ψ _ _ ω
    change (∫ ζ, _ ∂(Kernel.const _ (Measure.dirac ())) ω) = (∫ ζ, _ ∂(Kernel.const _ (Measure.dirac ())) ω) *
      (∫ ζ, _ ∂(Kernel.const _ (Measure.dirac ())) ω)
    simp only [Kernel.const_apply, integral_dirac]
  | fork z l S r ih =>
    have hS : S.labels.Nodup := by
      have h := hnd
      simp only [Spine.labels] at h
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp h).1).2.1
    intro M1 M2 h1 h2 hd Φ Ψ hΦ hΨ ω
    by_cases htop : ∀ x, M1 x → ¬ topL l r x
    · exact indep_step D z l r S hnd (ih hS) M1 M2 h1 h2 hd htop Φ Ψ hΦ hΨ ω
    · obtain ⟨x0, hx0, hx0t⟩ : ∃ x, M1 x ∧ topL l r x := by
        by_contra hc
        exact htop (fun x hx ht => hc ⟨x, hx, ht⟩)
      have htop2 : ∀ y, M2 y → ¬ topL l r y := fun y hy hyt =>
        hd x0 y hx0 hy (Or.inl ⟨hx0t, hyt⟩)
      have h := indep_step D z l r S hnd (ih hS) M2 M1 h2 h1
        (fun y x hy hx hs => hd x y hx hy (sameFork_symm _ hs))
        htop2 Ψ Φ hΨ hΦ ω
      rw [mul_comm]
      simp only [mul_comm (Φ _)] at h ⊢
      exact h

private theorem sameFork_retime (σ : Times) :
    ∀ (S : Spine X) {x y : X}, sameFork (S.retimeClocks σ) x y → sameFork S x y
  | .hole, _, _, h => h
  | .fork _ l S r, _, _, h => by
    simp only [Spine.retimeClocks, sameFork, topL, CompactForest.retime_labels] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.1, sameFork_retime σ S h.2.2⟩

private theorem dep_base : ∀ (S : Spine X) (a b : Level) (x : X), x ∈ S.labels →
    exteriorDeparture a S x = exteriorDeparture b S x
  | .hole, _, _, _, hx => by simp [Spine.labels] at hx
  | .fork _ _ _ _, _, _, _, _ => rfl

private theorem sameFork_dep : ∀ (S : Spine X) (a : Level) {x y : X}, sameFork S x y →
    exteriorDeparture a S x = exteriorDeparture a S y
  | .hole, _, _, _, h => h.elim
  | .fork z l S r, a, x, y, h => by
    simp only [sameFork, topL] at h
    simp only [exteriorDeparture]
    rcases h with h | h
    · rw [ite_eq_left h.1, ite_eq_left h.2]
    · rw [ite_eq_right h.1, ite_eq_right h.2.1]
      exact sameFork_dep S z h.2.2

private theorem indep_dep (S : Spine X) (σ : Times) (hnd : S.labels.Nodup)
    (M1 M2 : X → Prop) (h1 : ∀ x, M1 x → x ∈ S.labels) (h2 : ∀ y, M2 y → y ∈ S.labels)
    (hd : ∀ x y, M1 x → M2 y → exteriorDeparture 0 S x ≠ exteriorDeparture 0 S y)
    (Φ Ψ : (X → Configuration D.N) → ℝ)
    (hΦ : ∀ f g, (∀ x, M1 x → f x = g x) → Φ f = Φ g)
    (hΨ : ∀ f g, (∀ x, M2 x → f x = g x) → Ψ f = Ψ g) (ω : Sample D) :
    (∫ ζ, Φ (sideSpin D (S.retimeClocks σ) ζ) * Ψ (sideSpin D (S.retimeClocks σ) ζ)
        ∂(S.retimeClocks σ).trialSideKernel D ω) =
      (∫ ζ, Φ (sideSpin D (S.retimeClocks σ) ζ) ∂(S.retimeClocks σ).trialSideKernel D ω) *
        (∫ ζ, Ψ (sideSpin D (S.retimeClocks σ) ζ) ∂(S.retimeClocks σ).trialSideKernel D ω) :=
  indep D (S.retimeClocks σ) (by rw [Spine.retime_labels]; exact hnd) M1 M2
    (fun x hx => by rw [Spine.retime_labels]; exact h1 x hx)
    (fun y hy => by rw [Spine.retime_labels]; exact h2 y hy)
    (fun x y hx hy hs => hd x y hx hy (sameFork_dep S 0 (sameFork_retime σ S hs)))
    Φ Ψ hΦ hΨ ω

end Indep

section Departure
variable {X : Type}

private theorem dep_trim (keep : X → Prop) : ∀ (S : Spine X) (c : Level) (x : X), keep x →
    x ∈ S.labels → exteriorDeparture c (S.trimSide keep) x = exteriorDeparture c S x
  | .hole, _, _, _, hx => by simp [Spine.labels] at hx
  | .fork z l S r, c, x, hk, hx => by
    have hL := CompactForest.trimKeep_labels keep l
    have hR := CompactForest.trimKeep_labels keep r
    by_cases ht : x ∈ CompactTree.forestLabels l ∨ x ∈ CompactTree.forestLabels r
    · have ht' : x ∈ CompactTree.forestLabels (l.trimKeep keep) ∨
          x ∈ CompactTree.forestLabels (r.trimKeep keep) := by
        rcases ht with ht | ht
        · left; rw [hL]; exact Multiset.mem_filter.mpr ⟨ht, hk⟩
        · right; rw [hR]; exact Multiset.mem_filter.mpr ⟨ht, hk⟩
      have hne : ¬ (l.trimKeep keep = .nil ∧ r.trimKeep keep = .nil) := by
        rintro ⟨h1, h2⟩
        rw [h1, h2] at ht'
        simp [CompactTree.forestLabels] at ht'
      simp only [Spine.trimSide, exteriorDeparture]
      rw [ite_eq_right hne]
      simp only [exteriorDeparture, ite_eq_left ht', ite_eq_left ht]
    · have hxS : x ∈ S.labels := by
        simp only [Spine.labels, Multiset.mem_add] at hx
        tauto
      have ht' : ¬ (x ∈ CompactTree.forestLabels (l.trimKeep keep) ∨
          x ∈ CompactTree.forestLabels (r.trimKeep keep)) := by
        rw [hL, hR]
        simp only [Multiset.mem_filter]
        tauto
      simp only [Spine.trimSide, exteriorDeparture, ite_eq_right ht]
      split_ifs
      · rw [dep_trim keep S c x hk hxS]
        exact dep_base S c z x hxS
      · simp only [exteriorDeparture, ite_eq_right ht']
        exact dep_trim keep S z x hk hxS

private theorem dep_comb : ∀ (bs : Observations X) (c : Level),
    (bs.flatMap fun z => [z.2.1, z.2.2]).Nodup → ∀ e ∈ bs,
    exteriorDeparture c (comb bs) e.2.1 = e.1 ∧ exteriorDeparture c (comb bs) e.2.2 = e.1
  | [], _, _, e, he => by cases he
  | (q, c', d) :: bs, c, hnd, e, he => by
    have hl (w : X) : w ∈ CompactTree.forestLabels
        (.cons (CompactTree.twig c') (.cons (CompactTree.twig d) .nil)) ↔ w = c' ∨ w = d := by
      simp [CompactTree.forestLabels, CompactTree.twig, CompactTree.labels]
    rcases List.mem_cons.mp he with rfl | he'
    · simp only [comb, exteriorDeparture]
      constructor
      · rw [ite_eq_left (Or.inl ((hl _).mpr (Or.inl rfl)))]
      · rw [ite_eq_left (Or.inl ((hl _).mpr (Or.inr rfl)))]
    · have hnd' := hnd
      rw [List.flatMap_cons, List.nodup_append] at hnd'
      have hnot (w : X) (hw : w ∈ [e.2.1, e.2.2]) : w ∉ ({c', d} : Multiset X) := by
        intro hm
        have hw' : w ∈ bs.flatMap fun z => [z.2.1, z.2.2] := List.mem_flatMap.mpr ⟨e, he', hw⟩
        have hm' : w ∈ [c', d] := by simpa using hm
        exact hnd'.2.2 w hm' w hw' rfl
      have h1 := hnot e.2.1 (by simp)
      have h2 := hnot e.2.2 (by simp)
      obtain ⟨ih1, ih2⟩ := dep_comb bs q hnd'.2.1 e he'
      have hn1 : ¬ (e.2.1 ∈ CompactTree.forestLabels
          (.cons (CompactTree.twig c') (.cons (CompactTree.twig d) .nil)) ∨
          e.2.1 ∈ CompactTree.forestLabels (.nil : CompactForest X)) := by
        rw [hl]; simp only [CompactTree.forestLabels, Multiset.notMem_zero, or_false]
        intro h; exact h1 (by rcases h with h | h <;> simp [h])
      have hn2 : ¬ (e.2.2 ∈ CompactTree.forestLabels
          (.cons (CompactTree.twig c') (.cons (CompactTree.twig d) .nil)) ∨
          e.2.2 ∈ CompactTree.forestLabels (.nil : CompactForest X)) := by
        rw [hl]; simp only [CompactTree.forestLabels, Multiset.notMem_zero, or_false]
        intro h; exact h2 (by rcases h with h | h <;> simp [h])
      simp only [comb, exteriorDeparture]
      exact ⟨by rw [ite_eq_right hn1]; exact ih1, by rw [ite_eq_right hn2]; exact ih2⟩

private theorem joint_nodup' {j : ℕ} (u : Fin j → Level) :
    ((jointPast u).flatMap fun z => [z.2.1, z.2.2]).Nodup := by
  unfold jointPast
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp
  · rw [List.pairwise_ofFn]
    intro a b hab x hx hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all

private theorem split_cross : ∀ (S : Spine X) (W : CompactTree X) (a : Level) {x y : X},
    (S.plug W).labels.Nodup → x ∈ W.labels → y ∈ S.labels →
    (S.plug W).sharedLevel x y = exteriorDeparture a S y
  | .hole, _, _, _, _, _, _, hy => by simp [Spine.labels] at hy
  | .fork p L S R, W, a, x, y, hn, hx, hy => by
    have hSide := (Spine.fork p L S R).omitsOutside_of_plug_nodup W hn hx
    have hx' : x ∈ (S.plug W).labels := S.mem_plug W hx
    have h₁ : ¬(x ∈ forestLabels L ∧ y ∈ forestLabels L) := fun h => hSide.1 h.1
    have h₂ : ¬(x ∈ forestLabels R ∧ y ∈ forestLabels R) := fun h => hSide.2.2 h.1
    simp only [Spine.plug, CompactTree.sharedLevel, Rearranged.append_level, Rearranged.skip _ h₁,
      CompactTree.sharedLevelForest, exteriorDeparture]
    have hN : (S.plug W).labels.Nodup := by
      simp only [Spine.plug, CompactTree.labels, Spine.append_labels, forestLabels,
        Multiset.nodup_add] at hn
      exact hn.2.1.1
    by_cases ht : y ∈ forestLabels L ∨ y ∈ forestLabels R
    · rw [ite_eq_left ht]
      have hyS : y ∉ (S.plug W).labels := by
        simp only [Spine.plug, CompactTree.labels, Spine.append_labels, forestLabels,
          Multiset.nodup_add] at hn
        rcases ht with ht | ht
        · exact fun h => Multiset.disjoint_left.mp hn.2.2 ht (Multiset.mem_add.mpr (Or.inl h))
        · exact fun h => Multiset.disjoint_left.mp hn.2.1.2.2 h ht
      rw [ite_eq_right (fun h => hyS h.2), Rearranged.skip _ h₂]
    · rw [ite_eq_right ht]
      have hyS : y ∈ S.labels := by
        simp only [Spine.labels, Multiset.mem_add] at hy
        tauto
      have hyP : y ∈ (S.plug W).labels := by
        rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inl hyS)
      rw [ite_eq_left ⟨hx', hyP⟩]
      exact split_cross S W p hN hx hyS

end Departure

section Finite
variable {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem fin_weights : ∑ z, μ.real {z} = 1 := by
  have h := integral_fintype (μ := μ) (f := fun _ => (1:ℝ)) Integrable.of_finite
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

private theorem fin_cs (f g : Ω → ℝ) :
    (∫ z, f z * g z ∂μ)^2 ≤ (∫ z, f z ^ 2 ∂μ) * (∫ z, g z ^ 2 ∂μ) := by
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul]
  have hw : ∀ z, 0 ≤ μ.real {z} := fun z => measureReal_nonneg
  have key := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => √(μ.real {z}) * f z)
    (fun z => √(μ.real {z}) * g z)
  have e (z : Ω) : √(μ.real {z}) * √(μ.real {z}) = μ.real {z} := Real.mul_self_sqrt (hw z)
  have e1 : ∑ z, μ.real {z} * (f z * g z) =
      ∑ z, (√(μ.real {z}) * f z) * (√(μ.real {z}) * g z) :=
    Finset.sum_congr rfl fun z _ => by
      rw [show √(μ.real {z}) * f z * (√(μ.real {z}) * g z) =
        (√(μ.real {z}) * √(μ.real {z})) * (f z * g z) by ring, e z]
  have e2 : ∑ z, μ.real {z} * f z ^ 2 = ∑ z, (√(μ.real {z}) * f z) ^ 2 :=
    Finset.sum_congr rfl fun z _ => by
      rw [show (√(μ.real {z}) * f z) ^ 2 = (√(μ.real {z}) * √(μ.real {z})) * f z ^ 2 by ring, e z]
  have e3 : ∑ z, μ.real {z} * g z ^ 2 = ∑ z, (√(μ.real {z}) * g z) ^ 2 :=
    Finset.sum_congr rfl fun z _ => by
      rw [show (√(μ.real {z}) * g z) ^ 2 = (√(μ.real {z}) * √(μ.real {z})) * g z ^ 2 by ring, e z]
  rw [e1, e2, e3]
  exact key

private theorem fin_amgm (f g : Ω → ℝ) :
    |∫ z, f z * g z ∂μ| ≤ (∫ z, f z ^ 2 ∂μ) / 2 + (∫ z, g z ^ 2 ∂μ) / 2 := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_div, ← integral_div, ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]

private theorem fin_jensen (f : Ω → ℝ) (n : ℕ) : |∫ z, f z ∂μ| ^ n ≤ ∫ z, |f z| ^ n ∂μ := by
  have h1 : |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 n).trans ?_
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul]
  exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun z => μ.real {z}) (fun z => |f z|)
    (fun z _ => measureReal_nonneg) fin_weights (fun z _ => abs_nonneg _) n

end Finite

private theorem add_pow_two_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmn : (max a b) ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha n]
    · rw [max_eq_left h]; linarith [pow_nonneg hb n]
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (by positivity) hm n
    _ = 2 ^ n * (max a b) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left hmn (by positivity)

section Center
open SKSharp.Heat.Spine

private theorem comb_labels' {X : Type} (B : Observations X) :
    (comb B).labels = (↑(B.flatMap fun z => [z.2.1, z.2.2]) : Multiset X) := by
  induction B with
  | nil => simp [comb, Spine.labels]
  | cons h B ih =>
      obtain ⟨q, a, b⟩ := h
      simp only [List.flatMap_cons, comb, Spine.labels,
        CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, ih,
        zero_add, add_zero, List.cons_append, List.nil_append,
        ← Multiset.cons_coe, Multiset.cons_add]

private theorem comb_locate' {X : Type} (B : Observations X) :
    ∀ z ∈ B, Nonempty (SideSlot z.1 (Spine.two z.2.1 z.2.2) (comb B)) := by
  induction B with
  | nil =>
    intro z hz
    cases hz
  | cons h s ih =>
    intro z hz
    obtain ⟨q, c, d⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨SideSlot.left (comb s) .nil⟩
    · obtain ⟨j⟩ := ih z hz'
      exact ⟨SideSlot.step j⟩

private theorem pathPairRead_known (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level)
    (F : Path.PairSpin D → ℝ) : StronglyMeasurable[Path.past D q] (pathPairRead D q F) := by
  have e : pathPairRead D q F = Path.read D q (fun b => Path.read D q (fun b' => F (b.2, b'.2)) b.1) := by
    funext ω
    unfold pathPairRead Path.read
    exact integral_prod _ Integrable.of_finite
  rw [e]
  refine Path.read_known hN hρ le_rfl (fun σ => ?_)
  exact (Path.read_known hN hρ (le_refl q) (F := fun b' : Path.Branch D => F (σ, b'.2))
    (fun τ => by dsimp only; exact measurable_const)).measurable

private theorem comb_charge_mean (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {j : ℕ}
    (u : Fin j → Level) (b : Fin j) (w : ℝ) :
    (fun ω : Path.Point D => ∫ y, (overlap D.N
        (readSideName D (comb (jointPast u)) y (.inl (some b, false)))
        (readSideName D (comb (jointPast u)) y (.inl (some b, true))) -
          expectedSelfOverlap D (u b)) / w
        ∂(comb (jointPast u)).trialSideKernel D ω) =ᵐ[Path.law D]
      fun ω => centeredSelf D (u b) ω / w := by
  let S := comb (jointPast u)
  let x : Name (JointName j) := .inl (some b, false)
  let y : Name (JointName j) := .inl (some b, true)
  have hmem : ((u b : ClockLevel), x, y) ∈ jointPast u := by
    unfold jointPast
    exact List.mem_ofFn.mpr ⟨b, rfl⟩
  obtain ⟨i⟩ := comb_locate' _ _ hmem
  have hxy : x ≠ y := by simp [x, y]
  have hn : (forestShapeLabels S.sideShape).Nodup := by
    rw [sideShape_labels, comb_labels']
    exact joint_nodup' u
  have hcnt (v : Name (JointName j)) : (forestShapeLabels S.sideShape).count v ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hn v
  have hPair : ∀ v ∈ ({x, y} : Finset (Name (JointName j))),
      (forestShapeLabels (forestShapeOf (Spine.two x y)).1).count v = 1 := by
    intro v hv
    have hv' : v = x ∨ v = y := by simpa using hv
    rcases hv' with rfl | rfl
    · simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf, forestShapeLabels,
        shapeLabels, hxy]
    · simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf, forestShapeLabels,
        shapeLabels, hxy.symm]
  have hx : x ∈ forestShapeLabels (forestShapeOf (Spine.two x y)).1 :=
    Multiset.count_pos.mp (by rw [hPair x (by simp)]; omega)
  have hy : y ∈ forestShapeLabels (forestShapeOf (Spine.two x y)).1 :=
    Multiset.count_pos.mp (by rw [hPair y (by simp)]; omega)
  let F : Path.PairSpin D → ℝ := fun z => (overlap D.N z.1 z.2 - expectedSelfOverlap D (u b)) / w
  have h1 : (fun ω : Path.Point D => ∫ z, (overlap D.N
        (readSideName D S z x) (readSideName D S z y) - expectedSelfOverlap D (u b)) / w
        ∂S.trialSideKernel D ω) = fun ω => ∫ v, F (forestReadName (Configuration D.N)
          (forestShapeOf (Spine.two x y)).1 x v, forestReadName (Configuration D.N)
          (forestShapeOf (Spine.two x y)).1 y v)
          ∂trialPathForest D (u b) (forestShapeOf (Spine.two x y)).1
            (forestShapeOf (Spine.two x y)).2 ω := by
    funext ω
    rw [← i.trialSideKernel_integral D ω]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [F]
    rw [i.readSideName_eq D z x hx (by convert hcnt x), i.readSideName_eq D z y hy (by convert hcnt y)]
  have h2 := Energy.detachedSide_average D hN hρ (le_refl (u b)) (Spine.two x y)
    ⟨trivial, trivial, trivial⟩ x y hxy (fun v hv => by convert hPair v (by convert hv))
    (.inr ⟨rfl, by simp [Spine.two, CompactTree.twig, CompactForest.trimKeep, CompactTree.trimKeep]⟩) F
  have _ : IsProbabilityMeasure (Path.law D) := by
    have : IsProbabilityMeasure (physicalLaw D) :=
      vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    unfold Path.law; infer_instance
  have hsm := pathPairRead_known D hN hρ (u b) F
  have hint : Integrable (pathPairRead D (u b) F) (Path.law D) := by
    obtain ⟨C, hC⟩ := (Set.finite_range (fun z => ‖F z‖)).bddAbove
    refine Integrable.of_bound (hsm.mono (Path.pastLe hN hρ (u b))).aestronglyMeasurable C
      (.of_forall fun ω => ?_)
    unfold pathPairRead
    have := norm_integral_le_of_norm_le_const (μ := (Path.draw D (u b) ω).prod (Path.draw D (u b) ω))
      (C := C) (.of_forall fun z => hC (Set.mem_range_self z))
    simpa using this
  rw [condExp_of_stronglyMeasurable (Path.pastLe hN hρ (u b)) hsm hint] at h2
  have h3 : pathPairRead D (u b) F = fun ω => pathPairRead D (u b) (centeredDrawOverlap D (u b)) ω / w := by
    funext ω
    unfold pathPairRead
    rw [← integral_div]
    rfl
  rw [h3] at h2
  refine (Filter.EventuallyEq.of_eq h1).trans (h2.trans ?_)
  filter_upwards [pathPairRead_centered D hρ (u b)] with ω hω
  simp only [hω]

end Center

private theorem row_depth (s : History.Word) : depth (row s) = s.length := by
  simp [depth, row]

private theorem row_length (s : History.Word) : (row s).length = s.length + 1 := by
  simp [row]

private theorem price_mono_depth {d d' : ℕ} (h : d ≤ d') (c : ℕ) :
    Sides.price d c ≤ Sides.price d' c :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem two_small {d c n : ℕ} (h : n ≤ c * (d+1)^2) :
    Sides.Small d c ((2:ℝ)^n) := ⟨by positivity, pow_le_pow_right₀ (by norm_num) h⟩

private theorem length_small (d : ℕ) : Sides.Small d 1 ((2:ℝ)^(d+1)) :=
  two_small (by simpa using (Nat.le_self_pow (by decide : 2 ≠ 0) (d+1)))

private theorem length_succ_small (d : ℕ) : Sides.Small d 1 (((d+1:ℕ):ℝ)+1) :=
  (length_small d).lower (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := d+1)))

private theorem powerset_small (s : History.Word) (A : Finset (OffIndex s)) :
    Sides.Small s.length 1 (A.powerset.card:ℝ) := by
  refine (length_small s.length).lower (by positivity) ?_
  rw [Finset.card_powerset]
  push_cast
  apply pow_le_pow_right₀ (by norm_num)
  simpa [row_length] using Finset.card_le_univ A

private theorem old_moment {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    (Ch : X.Charts) {t : History.Word} (ht : depth t ≤ X.d) {x : ℝ} (hx : x ∈ X.region)
    (a : Fin t.length) (p : ℕ) (hp : 2 ≤ p) :
    Path.replicaMoment X.D (X.past t x a) (X.widths t a) p ≤
      ((2:ℝ)^g * (p:ℝ)^7)^p :=
  G.localMoment (depth t) ht (X.offsets t a) _ ((Ch.stages t ht).1 a) x hx p hp

private theorem replica_has_small_pair (D : Trial) (q : Level) (w K : ℝ) (hK : 1 ≤ K)
    (h : Path.replicaMoment D q w 2 ≤ K^2) :
    ∃ a b : Configuration D.N, |(overlap D.N a b - expectedSelfOverlap D q)/w| ≤ 2*K := by
  classical
  by_contra! hlarge
  let μ := replicaLaw D q
  let _ : IsProbabilityMeasure μ := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  let f (v : Path.PairSpin D) := |(overlap D.N v.1 v.2 - expectedSelfOverlap D q)/w|^2
  have hf : Integrable (fun z : _ × Path.PairSpin D => f z.2) μ :=
    (Integrable.of_finite (f := f) (μ := μ.map Prod.snd)).comp_measurable measurable_snd
  have hh := integral_mono (integrable_const (μ := μ) ((2*K)^2)) hf fun z =>
    pow_le_pow_left₀ (by positivity) (hlarge z.2.1 z.2.2).le 2
  rw [integral_const, probReal_univ, one_smul] at hh
  change (2*K)^2 ≤ Path.replicaMoment D q w 2 at hh
  nlinarith

private theorem small_charges {P : Parameters} {X : Sample P} {g : ℕ} (G : X.Geo g)
    (Ch : X.Charts) {t : History.Word} (ht : depth t ≤ X.d) {x : ℝ} (hx : x ∈ X.region) :
    ∃ w : JointName t.length → Configuration X.D.N,
      ∀ a, |X.charge t a x w| ≤ (2:ℝ)^(g+8) := by
  have h (a : Fin t.length) := replica_has_small_pair X.D (X.past t x a) (X.widths t a)
    ((2:ℝ)^g * 2^7) (by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num))
    (by simpa using old_moment G Ch ht hx a 2 (by decide))
  choose l r h using h
  refine ⟨fun a => a.1.elim (fun _ => true) (fun i => if a.2 then r i else l i), fun a => ?_⟩
  have he : (2:ℝ) * (2^g * 2^7) = 2^(g+8) := by rw [pow_add]; ring
  simpa [Sample.charge, ← he] using h a

private theorem centering_bound {P : Parameters} {X : Sample P} {g m d : ℕ} (G : X.Geo g)
    (Ch : X.Charts) (M : X.Moments m) (hd : d ≤ X.d) {x : ℝ} (hx : x ∈ X.region)
    (t : History.Word) (ht : t.length ≤ d) (e : Bool) :
    |X.average t e x (X.extend t e x (X.test t x))| ≤ Sides.price d (m+g+10) := by
  let K : ℝ := (2:ℝ)^(g+8)
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have htd : depth t ≤ d := by unfold depth; omega
  have hetd : depth (e::t) ≤ d := by simpa [depth] using ht
  obtain ⟨w,hw⟩ := small_charges G Ch (hetd.trans hd) hx
  have hcast (a : Fin t.length) :
      X.charge t a x (Sample.prev w) = X.charge (e::t) a.castSucc x w := by
    simp only [Sample.charge, Sample.prev, Sample.past, Sample.offsets, Sample.widths, Fin.snoc_castSucc]
    rfl
  have hlast : X.extend t e x (X.test t x) w =
      X.test t x (Sample.prev w) * X.charge (e::t) (Fin.last t.length) x w := by
    simp only [Sample.extend, Sample.charge, Sample.past, Sample.offsets, Sample.widths,
      Fin.snoc_last, Sample.mark]
  have test_bound (u : History.Word) (hu : depth u ≤ d) (z : JointName u.length → Configuration X.D.N)
      (hz : ∀ a, |X.charge u a x z| ≤ K) :
      |X.test u x z| ≤ Sides.price d m * (2*K)^u.length := by
    refine (M.envelope u (hu.trans hd) x hx z).trans ?_
    refine mul_le_mul (price_mono_depth hu m) ?_ (by positivity) (Sides.price_pos _ _).le
    calc
        (∏ a, (1+|X.charge u a x z|)) ≤ ∏ _a : Fin u.length, (2*K) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun a _ => by linarith [hz a])
        _ = (2*K)^u.length := by simp
  have htest := test_bound t htd (Sample.prev w) (fun a => by rw [hcast]; exact hw a.castSucc)
  have hfull := test_bound (e::t) hetd w hw
  have hcenter : X.average t e x (X.extend t e x (X.test t x)) =
      X.extend t e x (X.test t x) w - X.test (e::t) x w := by simp [Sample.test]
  have hext : |X.extend t e x (X.test t x) w| ≤ Sides.price d m * (2*K)^(t.length+1) := by
    rw [hlast, abs_mul, pow_succ, ← mul_assoc]
    have hh : |X.charge (e::t) (Fin.last t.length) x w| ≤ K := hw _
    exact mul_le_mul htest (hh.trans (by linarith)) (abs_nonneg _)
      (mul_nonneg (Sides.price_pos _ _).le (pow_nonneg (by linarith) _))
  have hkpow : Sides.Small d (g+9) ((2*K)^(d+1)) := by
    have hf : 2*K = (2:ℝ)^(g+9) := by unfold K; rw [show g+9 = g+8+1 by omega, pow_succ]; ring
    rw [hf, ← pow_mul]
    exact two_small (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) (d+1)))
  have hcap := (Sides.Small.two d).mul ((Sides.Small.paid d m).mul hkpow)
  rw [hcenter]
  refine (abs_sub _ _).trans ((add_le_add hext hfull).trans ?_)
  simp only [List.length_cons]
  calc
    Sides.price d m * (2*K)^(t.length+1) + Sides.price d m * (2*K)^(t.length+1)
        = 2 * (Sides.price d m * (2*K)^(t.length+1)) := by ring
    _ ≤ 2 * (Sides.price d m * (2*K)^(d+1)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right ht 1)) (Sides.price_pos _ _).le)
        (by norm_num)
    _ ≤ Sides.price d (m+g+10) := by
      simpa only [show 1+(m+(g+9)) = m+g+10 by omega] using hcap.2

private theorem polynomial_bound {P : Parameters} (X : Sample P) (x K : ℝ) (hK : 1 ≤ K)
    {d : ℕ} (hc : ∀ t : History.Word, t.length ≤ d → ∀ e,
      |X.average t e x (X.extend t e x (X.test t x))| ≤ K) :
    ∀ (t : History.Word), t.length ≤ d+1 → ∀ (v : Fin t.length → ℝ),
      |X.offPoly t x v| ≤ ((t.length:ℝ)+1)*K * ∏ a, max 1 |v a|
  | [], _, _ => by simpa [Sample.offPoly] using hK
  | e::t, ht, v => by
    let u := fun a : Fin t.length => v a.castSucc
    let A : ℝ := ∏ a, max 1 |u a|
    let L : ℝ := max 1 |v (Fin.last t.length)|
    have hA : 1 ≤ A := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
    have hL : 1 ≤ L := le_max_left _ _
    have hAL : 1 ≤ A*L := one_le_mul_of_one_le_of_one_le hA hL
    have hi := polynomial_bound X x K hK hc t (by simp at ht; omega) u
    have hcent := hc t (by simp at ht; omega) e
    rw [Sample.offPoly]
    simp only [List.length_cons, Fin.prod_univ_castSucc, Nat.cast_succ]
    change |X.offPoly t x u * v (Fin.last t.length) - _| ≤
      ((t.length:ℝ)+1+1)*K * (A*L)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hh : |X.offPoly t x u| * |v (Fin.last t.length)| ≤ ((t.length:ℝ)+1)*K*A*L :=
      mul_le_mul hi (le_max_right _ _) (abs_nonneg _) (by positivity)
    have hKL : K ≤ K*(A*L) := le_mul_of_one_le_right (by positivity) hAL
    calc
      _ ≤ ((t.length:ℝ)+1)*K*A*L + K*(A*L) := add_le_add hh (hcent.trans hKL)
      _ = _ := by ring

private theorem product_power {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    (∏ a, max 1 |v a|)^4 ≤ 1 + ∑ a, |v a|^(4*k) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a => |v a|)
    ⟨⟨0,hk⟩, Finset.mem_univ _⟩
  have hh : (∏ a, max 1 |v a|)^4 ≤ (max 1 |v a|)^(4*k) := by
    calc
      _ ≤ (∏ _ : Fin k, max 1 |v a|)^4 := by
        refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) ?_ _
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun b hb => max_le_max le_rfl (ha b hb))
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  refine hh.trans ?_
  rcases le_total |v a| 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  · rw [max_eq_right h]
    exact (Finset.single_le_sum (f := fun b => |v b|^(4*k))
      (fun _ _ => by positivity) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

private def polynomialTerm {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (A E : Finset (OffIndex s)) (w : JointName (row s).length → Configuration X.D.N)
    (p : OffIndex s → ℝ) : ℝ :=
  (X.offCoeff s x A w * ∏ a ∈ A \ E, X.charge (row s) a x w) * ∏ a ∈ E, p a

private theorem polynomial_term_bound {P : Parameters} {X : Sample P} {g m : ℕ} (G : X.Geo g)
    (Ch : X.Charts) (M : X.Moments m) (s : History.Word) (hs : s.length < X.d)
    (x : ℝ) (hx : x ∈ X.region) (A E : Finset (OffIndex s)) (hE : E ⊆ A)
    (w : JointName (row s).length → Configuration X.D.N) (p : OffIndex s → ℝ) :
    |polynomialTerm X s x A E w p| ≤ Sides.price s.length (m+g+12) *
      ∏ a, max 1 |if a ∈ E then p a else X.charge (row s) a x w| := by
  let K := Sides.price s.length (m+g+10)
  let v := fun a => X.charge (row s) a x w
  let f := fun a => max 1 |if a ∈ E then p a else v a|
  let D := (Finset.univ : Finset (OffIndex s)) \ A
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  have h_nonneg (a) : 0 ≤ f a := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hcoeff : |X.offCoeff s x A w| ≤ (A.powerset.card:ℝ) *
      (((row s).length:ℝ)+1)*K * ∏ a ∈ D, f a := by
    unfold Sample.offCoeff
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpoint (B : Finset (OffIndex s)) :
        |(-1:ℝ)^(A.card-B.card) * X.offPoly (row s) x (fun a =>
            if a ∈ A then (if a ∈ B then 1 else 0) else v a)| ≤
        (((row s).length:ℝ)+1)*K * ∏ a ∈ D, f a := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hpol := polynomial_bound X x K hK (centering_bound G Ch M hs.le hx) (row s)
        (row_length s).le (fun a => if a ∈ A then (if a ∈ B then 1 else 0) else v a)
      refine hpol.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Finset.prod_sdiff (Finset.subset_univ A)]
      rw [Finset.prod_eq_one (s := A) fun a ha => by by_cases hb : a ∈ B <;> simp [ha, hb]]
      rw [mul_one]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro a ha
      have hn := (Finset.mem_sdiff.mp ha).2
      have hnE : a ∉ E := fun h => hn (hE h)
      simp [hn, hnE, f]
    calc
      _ ≤ ∑ _B ∈ A.powerset, (((row s).length:ℝ)+1)*K * ∏ a ∈ D, f a :=
        Finset.sum_le_sum fun b _ => hpoint b
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hk := powerset_small s A
  have hfac := (hk.mul (by rw [row_length]; exact length_succ_small s.length :
      Sides.Small s.length 1 (((row s).length:ℝ)+1))).mul (Sides.Small.paid s.length (m+g+10))
  have hc : (A.powerset.card:ℝ) * (((row s).length:ℝ)+1)*K ≤ Sides.price s.length (m+g+12) := by
    simpa only [show 1+1+(m+g+10) = m+g+12 by omega] using hfac.2
  have hD : |X.offCoeff s x A w| ≤ Sides.price s.length (m+g+12) * ∏ a ∈ D, f a :=
    hcoeff.trans (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun a _ => h_nonneg a))
  have hV : (∏ a ∈ A \ E, |v a|) ≤ ∏ a ∈ A \ E, f a :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => by
      simpa only [f, ite_eq_right (Finset.mem_sdiff.mp ha).2] using le_max_right (1:ℝ) |v a|
  have hP : (∏ a ∈ E, |p a|) ≤ ∏ a ∈ E, f a :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => by
      simpa only [f, ite_eq_left ha] using le_max_right (1:ℝ) |p a|
  unfold polynomialTerm
  simp only [abs_mul, Finset.abs_prod]
  calc
    _ ≤ (Sides.price s.length (m+g+12) * ∏ a ∈ D, f a) *
        (∏ a ∈ A \ E, f a) * ∏ a ∈ E, f a :=
      mul_le_mul (mul_le_mul hD hV (by positivity)
        (mul_nonneg (Sides.price_pos _ _).le (Finset.prod_nonneg fun a _ => h_nonneg a)))
        hP (by positivity) (mul_nonneg (mul_nonneg (Sides.price_pos _ _).le
          (Finset.prod_nonneg fun a _ => h_nonneg a)) (Finset.prod_nonneg fun a _ => h_nonneg a))
    _ = _ := by
      change _ = Sides.price s.length (m+g+12) * ∏ a, f a
      rw [mul_assoc, mul_assoc, Finset.prod_sdiff hE, Finset.prod_sdiff (Finset.subset_univ A)]

section SideSquare
variable {P : Parameters} {X : Sample P} {g m : ℕ}

private theorem offOrder_eq (s : History.Word) : offOrder s = 4 * (row s).length := by
  rw [row_length]; rfl

private theorem side_point (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) (hx : x ∈ X.region) (A : Finset (OffIndex s))
    (w : JointName (row s).length → Configuration X.D.N) (c : OffIndex s → ℝ) :
    (X.offCoeff s x A w * ∏ a ∈ A, (X.charge (row s) a x w - c a))^2 ≤
      Sides.price s.length (m+g+12)^2 * (1 + 2^(offOrder s) *
        ∑ a, (|X.charge (row s) a x w|^(offOrder s) + |c a|^(offOrder s))) := by
  set K := Sides.price s.length (m+g+12)
  have hpt := polynomial_term_bound G Ch M s hs x hx A A subset_rfl w
    (fun a => X.charge (row s) a x w - c a)
  have he : polynomialTerm X s x A A w (fun a => X.charge (row s) a x w - c a) =
      X.offCoeff s x A w * ∏ a ∈ A, (X.charge (row s) a x w - c a) := by
    unfold polynomialTerm; simp
  rw [he] at hpt
  set y : OffIndex s → ℝ := fun a => if a ∈ A then X.charge (row s) a x w - c a
    else X.charge (row s) a x w
  set t := ∏ a, max 1 |y a|
  have ht1 : 1 ≤ t := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
  have hK : 0 ≤ K := (Sides.price_pos _ _).le
  have hy (a : OffIndex s) : |y a| ≤ |X.charge (row s) a x w| + |c a| := by
    simp only [y]
    split_ifs
    · exact (abs_sub _ _).trans le_rfl
    · linarith [abs_nonneg (c a)]
  have hpow := product_power (k := (row s).length) (by rw [row_length]; omega) y
  rw [← offOrder_eq] at hpow
  have hsum : ∑ a, |y a|^(offOrder s) ≤ 2^(offOrder s) *
      ∑ a, (|X.charge (row s) a x w|^(offOrder s) + |c a|^(offOrder s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    exact (pow_le_pow_left₀ (abs_nonneg _) (hy a) _).trans
      (add_pow_two_le _ _ (abs_nonneg _) (abs_nonneg _) _)
  have ht2 : t^2 ≤ t^4 := pow_le_pow_right₀ ht1 (by norm_num)
  calc _ = |X.offCoeff s x A w * ∏ a ∈ A, (X.charge (row s) a x w - c a)|^2 := (sq_abs _).symm
    _ ≤ (K * t)^2 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
    _ = K^2 * t^2 := mul_pow _ _ _
    _ ≤ K^2 * (1 + 2^(offOrder s) *
        ∑ a, (|X.charge (row s) a x w|^(offOrder s) + |c a|^(offOrder s))) :=
      mul_le_mul_of_nonneg_left (ht2.trans (hpow.trans (by linarith))) (sq_nonneg _)

private theorem side_sq {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) (hx : x ∈ X.region) (A : Finset (OffIndex s))
    (spin : Ω → OffName s → Configuration X.D.N) (c : OffIndex s → ℝ) (W : ℝ)
    (hW : (∫ z, (1 + ∑ a, |X.charge (row s) a x (old (spin z))|^(offOrder s)) ∂μ) = W)
    (hc : ∀ a, (∫ z, X.charge (row s) a x (old (spin z)) ∂μ) = c a) :
    (∫ z, (X.offCoeff s x A (old (spin z)) *
        ∏ a ∈ A, (X.charge (row s) a x (old (spin z)) - c a))^2 ∂μ) ≤
      (Sides.price s.length (m+g+12)^2 * 2^(offOrder s + 1)) * W := by
  set K := Sides.price s.length (m+g+12)
  set n := offOrder s
  set E : OffIndex s → ℝ := fun a => ∫ z, |X.charge (row s) a x (old (spin z))|^n ∂μ
  have hE0 (a : OffIndex s) : 0 ≤ E a := integral_nonneg fun _ => by positivity
  have hW' : W = 1 + ∑ a, E a := by
    rw [← hW, integral_add (integrable_const _) Integrable.of_finite,
      integral_finsetSum _ (fun a _ => Integrable.of_finite)]
    simp [E]
  have hjen (a : OffIndex s) : |c a|^n ≤ E a := by
    rw [← hc a]; exact fin_jensen _ n
  have h1 := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun z => side_point G Ch M s hs x hx A (old (spin z)) c)
  refine h1.trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite, integral_const_mul,
    integral_finsetSum _ (fun a _ => Integrable.of_finite)]
  simp only [integral_const, probReal_univ, one_smul]
  have hs2 : ∑ a, (∫ z, (|X.charge (row s) a x (old (spin z))|^n + |c a|^n) ∂μ) ≤ 2 * ∑ a, E a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_add Integrable.of_finite (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [hjen a]
  have hS0 : 0 ≤ ∑ a, E a := Finset.sum_nonneg fun a _ => hE0 a
  have hn0 : (0:ℝ) ≤ 2^n := by positivity
  rw [hW', pow_succ]
  have hK2 : 0 ≤ K^2 := sq_nonneg _
  have key : 1 + 2^n * ∑ a, (∫ z, (|X.charge (row s) a x (old (spin z))|^n + |c a|^n) ∂μ) ≤
      2^n * 2 * (1 + ∑ a, E a) := by
    have h2n : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hs2 hn0]
  calc K^2 * (1 + 2^n * ∑ a, (∫ z, (|X.charge (row s) a x (old (spin z))|^n + |c a|^n) ∂μ))
      ≤ K^2 * (2^n * 2 * (1 + ∑ a, E a)) := mul_le_mul_of_nonneg_left key hK2
    _ = _ := by ring

end SideSquare

section Panel
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private theorem list_mem' (h : R ∈ B.list) :
    R ∈ routes B.q B.names (historyTree (offL s) (offR s) B.p (jointPast B.oldTime)) ∧
      OffPair R.tree B.p {i,j} := by
  unfold OffPanel.list at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, of_decide_eq_true h2⟩

private theorem S_nodup (hf : B.frame R S T) : S.labels.Nodup := by
  have hn := hf.names
  rw [hf.plug, Spine.plug_labels, Multiset.nodup_add] at hn
  exact hn.1

private theorem old_mem (hf : B.frame R S T) (a : OffIndex s) (b : Bool) :
    (Sum.inl (some a, b) : OffName s) ∈ S.labels := by
  refine hf.exterior _ ?_ (by simp [offL]) (by simp [offR])
  change _ ∈ (historyTree (offL s) (offR s) B.p (jointPast B.oldTime)).labels
  rw [B.comb.names]
  exact active_original _ _

private theorem dep_old (h : R ∈ B.list) (hf : B.frame R S T) (a : OffIndex s) (b : Bool) :
    exteriorDeparture 0 S (Sum.inl (some a, b)) = B.oldTime a := by
  have ht := dep_trim (fun z => z ∈ emptyNames (JointName (row s).length)) S 0 _
    (active_original _ _) (old_mem hf a b)
  rw [(B.comb.prune (list_mem' h).1 hf).1] at ht
  rw [← ht]
  have hm : ((B.oldTime a : ClockLevel), (Sum.inl (some a, false) : OffName s),
      (Sum.inl (some a, true) : OffName s)) ∈ jointPast B.oldTime := List.mem_ofFn.mpr ⟨a, rfl⟩
  have hc := dep_comb _ 0 (joint_nodup' _) _ hm
  cases b
  · exact hc.1
  · exact hc.2

private theorem oldTime_inj : Function.Injective B.oldTime := by
  have h := (List.nodup_cons.mp B.comb.unique).2
  have e : (jointPast B.oldTime).map Prod.fst = List.ofFn B.oldTime := by
    unfold jointPast; rw [List.map_ofFn]; rfl
  rw [e] at h
  exact List.nodup_ofFn.mp h

private theorem split_eq (hf : B.frame R S T) {m : ℕ} {r : Fin k} {u : OffName s}
    (he : OutsideOne S T m r u) : offSplit R.tree m = exteriorDeparture 0 S u := by
  have hn := hf.names
  rw [hf.plug] at hn
  unfold offSplit
  rw [hf.plug]
  have hW (y : OffName s) (hy : y ∈ (T r).labels) :
      y ∈ (CompactTree.fork B.p (indexedForest T)).labels :=
    (mem_indexedForest_labels T y).mpr ⟨r, hy⟩
  rcases he.arms with ⟨hl, hy⟩ | ⟨hl, hy⟩
  · rw [hl, CompactTree.sharedLevel_comm]
    exact split_cross S _ 0 hn (hW _ hy) he.exterior
  · rw [hl]
    exact split_cross S _ 0 hn (hW _ hy) he.exterior

private theorem hit_of (hf : B.frame R S T) {m : ℕ} {r : Fin k} {u : OffName s}
    (he : OutsideOne S T m r u) (hm : m = i ∨ m = j) {a : OffIndex s}
    (ha : exteriorDeparture 0 S u = B.oldTime a) : a ∈ B.hits R := by
  unfold OffPanel.hits
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [← ha, ← split_eq hf he]
  rcases hm with rfl | rfl <;> simp

private theorem old_base' (a : OffIndex s) :
    B.oldTime a ∈ (historyTree (offL s) (offR s) B.p (jointPast B.oldTime)).forkNodes := by
  refine (comb_forks _).mpr (Or.inl ?_)
  have e : (jointPast B.oldTime).map Prod.fst = List.ofFn B.oldTime := by
    unfold jointPast; rw [List.map_ofFn]; rfl
  rw [e]
  exact List.mem_ofFn.mpr ⟨a, rfl⟩

private theorem sigma_old {x : ℝ} (hx : x ∈ X.region) {σ : Times} (hal : B.aligned x σ)
    (a : OffIndex s) : σ (B.oldTime a) = X.offOld s x a :=
  (hal _ (Finset.mem_insert_of_mem (old_base' a))).trans (B.past x hx a)

private theorem frame_move' (hf : B.frame R S T) (e : Bool) (x : ℝ) (σ : Times) :
    R.tree.retimeClocks (B.atEnd e x σ) =
      physicalFork (S.retimeClocks σ) (X.offEnd s e x) (fun m => (T m).retimeClocks σ) :=
  Frame.single_move hf history_pivot σ _

private theorem fork_nodup' (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times) (t : Level) :
    (physicalFork (S.retimeClocks σ) t (fun m => (T m).retimeClocks σ)).labels.Nodup := by
  have e := Frame.single_move hf history_pivot σ t
  change ((S.retimeClocks σ).plug (.fork t (indexedForest fun m => (T m).retimeClocks σ))).labels.Nodup
  rw [← e, CompactTree.retime_labels, B.comb.route_labels (list_mem' h).1]
  exact Finset.nodup _

private theorem ordered_fork' (hf : B.frame R S T) {e : Bool} {x : ℝ} {σ : Times}
    (ho : B.ordered R e x σ) :
    StrictAt 0 (physicalFork (S.retimeClocks σ) (X.offEnd s e x) (fun m => (T m).retimeClocks σ)) := by
  have h := ho
  unfold OffPanel.ordered at h
  rwa [frame_move' hf] at h

private theorem side_ordered (hf : B.frame R S T) {x : ℝ} {σ : Times}
    (ho : B.ordered R false x σ) : (S.retimeClocks σ).sideOrdered :=
  ((Spine.clockOrdered_plug _ 0 _).mp
    (Sites.forward 0 _ (Deletion.from_strict (ordered_fork' hf ho).2))).2.1

private theorem dep_le_end (hf : B.frame R S T) {x : ℝ} {σ : Times}
    (ho : B.ordered R false x σ) (u : OffName s) :
    σ (exteriorDeparture 0 S u) ≤ X.offEnd s false x ∨ u ∉ S.labels := by
  by_cases hu : u ∈ S.labels
  · left
    have o0 := physical_frame_order _ _ _ (ordered_fork' hf ho).2
    rw [← exteriorDeparture_retime S σ 0 0 u hu]
    exact (exteriorDeparture_le_cut _ o0.1 u).trans o0.2.1
  · exact Or.inr hu

private theorem comb_retime_list (σ : Times) :
    ∀ bs : Observations (OffName s),
      (comb bs).retimeClocks σ = comb (bs.map fun e => (σ e.1, e.2))
  | [] => rfl
  | (q, c, d) :: bs => by
    simp only [comb, Spine.retimeClocks, CompactForest.retimeClocks, retimeTwig, List.map_cons,
      comb_retime_list σ bs]

private theorem comb_retime_joint {x : ℝ} (hx : x ∈ X.region) {σ : Times} (hal : B.aligned x σ) :
    (comb (jointPast B.oldTime)).retimeClocks σ = comb (jointPast (X.past (row s) x)) := by
  rw [comb_retime_list]
  congr 1
  unfold jointPast
  rw [List.map_ofFn]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [sigma_old hx hal a]
  rfl

private theorem prior_read (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (hS : (S.retimeClocks σ).sideOrdered)
    (G : (JointName (row s).length → Configuration X.D.N) → ℝ)
    (hG : ∀ f g, (∀ a b, f (some a, b) = g (some a, b)) → G f = G g) :
    ∀ᵐ ω ∂Path.law X.D, (∫ ζ, G (old (sideSpin X.D (S.retimeClocks σ) ζ))
        ∂(S.retimeClocks σ).trialSideKernel X.D ω) =
      jointSideAverage X.D (X.times (row s) false x) G ω := by
  let U : Finset (JointName (row s).length) := Finset.univ.filter fun o => o.1.isSome
  have hPT : PriorTest (offL s) (offR s) U G := by
    refine ⟨by simp [U, offL], by simp [U, offR], fun f g hfg => hG f g fun a b => hfg _ ?_⟩
    simp [U]
  have hr := CombPanel.read X.D X.ht.1 B.comb (list_mem' h).1 hf hPT hS
  rw [comb_retime_joint hx hal] at hr
  filter_upwards [hr] with ω hω
  exact hω

end Panel

section Good
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private instance pathLaw_prob' (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold Path.law
  infer_instance

private instance sideKernel_prob (D : Trial) {Y : Type} (S0 : Spine Y) (ω : Path.Point D) :
    IsProbabilityMeasure (exteriorSideKernel D S0 ω) :=
  (inferInstance : IsMarkovKernel (exteriorSideKernel D S0)).isProbabilityMeasure ω

private instance sideOutcome_singleton (D : Trial) {Y : Type} (S0 : Spine Y) :
    MeasurableSingletonClass (SideOutcome D.N S0) := forestOutcomeSingleton S0.sideShape

private theorem charge_congr' (x : ℝ) (a : OffIndex s) (f g : JointName (row s).length → Configuration X.D.N)
    (h : ∀ b, f (some a, b) = g (some a, b)) :
    X.charge (row s) a x f = X.charge (row s) a x g := by
  unfold Sample.charge; rw [h false, h true]

private theorem coeff_congr (x : ℝ) (A : Finset (OffIndex s))
    (f g : JointName (row s).length → Configuration X.D.N)
    (h : ∀ a ∉ A, X.charge (row s) a x f = X.charge (row s) a x g) :
    X.offCoeff s x A f = X.offCoeff s x A g := by
  unfold Sample.offCoeff
  refine Finset.sum_congr rfl fun C _ => ?_
  congr 2
  funext a
  split_ifs <;> first | rfl | exact h a ‹_›

private theorem side_sq_ae {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (hS : (S.retimeClocks σ).sideOrdered) (A : Finset (OffIndex s)) :
    ∀ᵐ ω ∂Path.law X.D, (∫ ζ, (X.offSide s x A (S.retimeClocks σ) ω ζ)^2
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) ≤
      (Sides.price s.length (m+g+12)^2 * 2^(offOrder s + 1)) * X.offWeight s x ω := by
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have gW := prior_read h hf hx hal hS (fun w => 1 + ∑ a, |X.charge (row s) a x w|^(offOrder s))
    (fun f g hfg => by
      simp only [charge_congr' x _ f g (fun b => hfg _ b)])
  have gc : ∀ᵐ (ω : Path.Point X.D) ∂Path.law X.D, ∀ a, (∫ ζ, X.charge (row s) a x
      (old (sideSpin X.D (S.retimeClocks σ) ζ)) ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) =
        centeredSelf X.D (X.offOld s x a) ω / X.widths (row s) a := by
    rw [ae_all_iff]
    intro a
    have h1 := prior_read h hf hx hal hS (fun w => X.charge (row s) a x w)
      (fun f g hfg => charge_congr' x a f g (fun b => hfg a b))
    have h2 := comb_charge_mean X.D hN X.ht.1 (X.past (row s) x) a (X.widths (row s) a)
    filter_upwards [h1, h2] with ω e1 e2
    exact e1.trans e2
  filter_upwards [gW, gc] with ω hW hc
  exact side_sq (exteriorSideKernel X.D (S.retimeClocks σ) ω) G Ch M s hs x hx A
    (sideSpin X.D (S.retimeClocks σ)) _ _ hW hc

private theorem marg_ae (h : R ∈ B.list) (hf : B.frame R S T) {σ : Times} {x : ℝ}
    (ho : B.ordered R false x σ) {u : OffName s} (hu : u ∈ S.labels) :
    ∀ᵐ ω ∂Path.law X.D, ∀ F : Path.Branch X.D → ℝ,
      (∫ ζ, F (ω, sideSpin X.D (S.retimeClocks σ) ζ u) ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) =
        Path.read X.D (σ (exteriorDeparture 0 S u)) F ω := by
  have hn0 := fork_nodup' h hf σ (X.offEnd s false x)
  have hcount : (S.retimeClocks σ).labels.count u = 1 := by
    rw [Spine.plug_labels, Multiset.nodup_add] at hn0
    have h1 := Multiset.nodup_iff_count_le_one.mp hn0.1 u
    have h2 := Multiset.count_pos.mpr (show u ∈ (S.retimeClocks σ).labels by
      rw [Spine.retime_labels]; exact hu)
    omega
  have hm := trialSideKernel_map_exterior X.D X.ht.1 (S.retimeClocks σ) (side_ordered hf ho) 0 u
    (by convert hcount)
  rw [exteriorDeparture_retime S σ 0 0 u hu] at hm
  filter_upwards [hm] with ω hω F
  unfold Path.read
  rw [← hω, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  rfl

private def Reads (M : OffName s → Prop) (Φ : (OffName s → Configuration X.D.N) → ℝ) : Prop :=
  ∀ f g, (∀ y, M y → f y = g y) → Φ f = Φ g

private def names (I : OffIndex s → Prop) (U : OffName s → Prop) (y : OffName s) : Prop :=
  (∃ a b, I a ∧ y = Sum.inl (some a, b)) ∨ U y

private theorem Reads.mul {M : OffName s → Prop} {Φ Ψ : (OffName s → Configuration X.D.N) → ℝ}
    (h1 : Reads M Φ) (h2 : Reads M Ψ) : Reads M (fun w => Φ w * Ψ w) :=
  fun f g h => by simp only [h1 f g h, h2 f g h]

private theorem Reads.mono {M M' : OffName s → Prop} {Φ : (OffName s → Configuration X.D.N) → ℝ}
    (h : Reads M Φ) (hM : ∀ y, M y → M' y) : Reads M' Φ :=
  fun f g hfg => h f g fun y hy => hfg y (hM y hy)

private theorem Reads.pow {M : OffName s → Prop} {Φ : (OffName s → Configuration X.D.N) → ℝ}
    (h : Reads M Φ) (n : ℕ) : Reads M (fun w => Φ w ^ n) :=
  fun f g hfg => by simp only [h f g hfg]

private theorem Reads.prod {M : OffName s → Prop} {ι : Type*} (I : Finset ι)
    {Φ : ι → (OffName s → Configuration X.D.N) → ℝ} (h : ∀ a ∈ I, Reads M (Φ a)) :
    Reads M (fun w => ∏ a ∈ I, Φ a w) :=
  fun f g hfg => Finset.prod_congr rfl fun a ha => h a ha f g hfg

private theorem reads_noise (x : ℝ) (ω : Path.Point X.D) (a : OffIndex s) (I : OffIndex s → Prop)
    (U : OffName s → Prop) (ha : I a) :
    Reads (names I U) (fun w => X.offNoise s x a (old w) ω) := fun f g hfg => by
  show X.offNoise s x a (old f) ω = X.offNoise s x a (old g) ω
  unfold Sample.offNoise
  exact congrArg (· - _) (charge_congr' x a (old f) (old g) (fun b => hfg _ (Or.inl ⟨a, b, ha, rfl⟩)))

private theorem reads_coeff (x : ℝ) (A : Finset (OffIndex s)) (I : OffIndex s → Prop)
    (U : OffName s → Prop) (hI : ∀ a, a ∉ A → I a) :
    Reads (names I U) (fun w => X.offCoeff s x A (old w)) := fun f g hfg =>
  coeff_congr x A _ _ fun a ha => charge_congr' x a (old f) (old g)
    (fun b => hfg _ (Or.inl ⟨a, b, hI a ha, rfl⟩))

private theorem reads_inc (F : Configuration X.D.N → ℝ) (I : OffIndex s → Prop)
    (U : OffName s → Prop) {u : OffName s} (hu : U u) :
    Reads (names I U) (fun w => F (w u)) := fun f g hfg => by
  show F (f u) = F (g u)
  rw [hfg u (Or.inr hu)]

private theorem indep_route (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times)
    (I1 I2 : OffIndex s → Prop) (U1 U2 : OffName s → Prop)
    (hU1 : ∀ u, U1 u → u ∈ S.labels) (hU2 : ∀ u, U2 u → u ∈ S.labels)
    (hII : ∀ a a', I1 a → I2 a' → B.oldTime a ≠ B.oldTime a')
    (hIU : ∀ a v, I1 a → U2 v → B.oldTime a ≠ exteriorDeparture 0 S v)
    (hUI : ∀ u a, U1 u → I2 a → exteriorDeparture 0 S u ≠ B.oldTime a)
    (hUU : ∀ u v, U1 u → U2 v → exteriorDeparture 0 S u ≠ exteriorDeparture 0 S v)
    (Φ Ψ : (OffName s → Configuration X.D.N) → ℝ)
    (hΦ : Reads (names I1 U1) Φ) (hΨ : Reads (names I2 U2) Ψ) (ω : Path.Point X.D) :
    (∫ ζ, Φ (sideSpin X.D (S.retimeClocks σ) ζ) * Ψ (sideSpin X.D (S.retimeClocks σ) ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) =
      (∫ ζ, Φ (sideSpin X.D (S.retimeClocks σ) ζ) ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) *
        (∫ ζ, Ψ (sideSpin X.D (S.retimeClocks σ) ζ) ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) := by
  have hm (I : OffIndex s → Prop) (U : OffName s → Prop) (hU : ∀ u, U u → u ∈ S.labels) :
      ∀ y, names I U y → y ∈ S.labels := by
    rintro y (⟨a, b, _, rfl⟩ | hy)
    · exact old_mem hf a b
    · exact hU y hy
  refine indep_dep X.D S σ (S_nodup hf) _ _ (hm I1 U1 hU1) (hm I2 U2 hU2) ?_ Φ Ψ hΦ hΨ ω
  rintro y y' (⟨a, b, ha, rfl⟩ | hy) (⟨a', b', ha', rfl⟩ | hy')
  · rw [dep_old h hf, dep_old h hf]; exact hII a a' ha ha'
  · rw [dep_old h hf]; exact hIU a y' ha hy'
  · rw [dep_old h hf]; exact hUI y a' hy ha'
  · exact hUU y y' hy hy'

private theorem part_zero_ae (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (hS : (S.retimeClocks σ).sideOrdered)
    {A I : Finset (OffIndex s)} {a0 : OffIndex s} (ha0A : a0 ∈ A) (ha0 : a0 ∈ I) :
    ∀ᵐ ω ∂Path.law X.D, (∫ ζ, X.offCoeff s x A (old (sideSpin X.D (S.retimeClocks σ) ζ)) *
        ∏ a ∈ I, X.offNoise s x a (old (sideSpin X.D (S.retimeClocks σ) ζ)) ω
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) = 0 := by
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have h1 := prior_read h hf hx hal hS (fun w => X.charge (row s) a0 x w)
    (fun f g hfg => charge_congr' x a0 f g (fun b => hfg a0 b))
  have h2 := comb_charge_mean X.D hN X.ht.1 (X.past (row s) x) a0 (X.widths (row s) a0)
  filter_upwards [h1, h2] with ω e1 e2
  have hmean : (∫ ζ, X.offNoise s x a0 (old (sideSpin X.D (S.retimeClocks σ) ζ)) ω
      ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) = 0 := by
    unfold Sample.offNoise
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
    change (∫ ζ, X.charge (row s) a0 x (old (sideSpin X.D (S.retimeClocks σ) ζ))
      ∂(S.retimeClocks σ).trialSideKernel X.D ω) - _ = 0
    rw [e1.trans e2]
    simp [Sample.offOld]
  have hind := indep_route h hf σ (fun a => a = a0) (fun a => a ≠ a0) (fun _ => False) (fun _ => False)
    (fun _ h => h.elim) (fun _ h => h.elim)
    (fun a a' (ha : a = a0) (ha' : a' ≠ a0) e => ha' ((oldTime_inj e).symm.trans ha))
    (fun _ _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun w => X.offNoise s x a0 (old w) ω)
    (fun w => X.offCoeff s x A (old w) * ∏ a ∈ I.erase a0, X.offNoise s x a (old w) ω)
    (reads_noise x ω a0 _ _ rfl)
    ((reads_coeff x A _ _ (fun a ha (e : a = a0) => ha (e ▸ ha0A))).mul
      (Reads.prod _ fun a ha => reads_noise x ω a _ _ (Finset.ne_of_mem_erase ha))) ω
  have e : ∀ ζ, X.offCoeff s x A (old (sideSpin X.D (S.retimeClocks σ) ζ)) *
        ∏ a ∈ I, X.offNoise s x a (old (sideSpin X.D (S.retimeClocks σ) ζ)) ω =
      X.offNoise s x a0 (old (sideSpin X.D (S.retimeClocks σ) ζ)) ω *
        (X.offCoeff s x A (old (sideSpin X.D (S.retimeClocks σ) ζ)) *
          ∏ a ∈ I.erase a0, X.offNoise s x a (old (sideSpin X.D (S.retimeClocks σ) ζ)) ω) := by
    intro ζ
    rw [← Finset.mul_prod_erase I _ ha0]
    ring
  simp only [e]
  rw [hind, hmean, zero_mul]

end Good

section Regular
variable {P : Parameters} {X : Sample P}

private theorem read_mb (D : Trial) (q : Level) (F : Path.Branch D → ℝ) (hF : Measurable F)
    (Bd : ℝ) (hB : ∀ b, |F b| ≤ Bd) :
    Measurable (Path.read D q F) ∧ ∀ ω, |Path.read D q F ω| ≤ Bd := by
  constructor
  · have e : Path.read D q F = fun ω => ∑ σ, Path.weight D q σ ω * F (ω, σ) :=
      funext fun ω => Path.read_sum D q F ω
    rw [e]
    refine Finset.measurable_sum _ fun σ _ => ?_
    exact ((Path.draw D q).measurable_coe (measurableSet_singleton σ)).ennreal_toReal.mul
      (hF.comp (measurable_id.prodMk measurable_const))
  · intro ω
    unfold Path.read
    have := norm_integral_le_of_norm_le_const (μ := Path.draw D q ω) (C := Bd)
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hB (ω, σ)))
    simpa using this

private def incF (X : Sample P) (s : History.Word) (x : ℝ) : Path.Branch X.D → ℝ :=
  terminalIncrement X.D (X.offEnd s false x) (X.offEnd s true x)

private theorem incF_meas (s : History.Word) (x : ℝ) : Measurable (incF X s x) :=
  terminalIncrement_measurable X.D (by rw [X.hN]; exact X.hn) X.ht.1 _ _

private theorem incF_abs (s : History.Word) (x : ℝ) (b : Path.Branch X.D) : |incF X s x b| ≤ 2 :=
  terminalIncrement_abs_le X.D _ _ b

private theorem R_mb (s : History.Word) (x : ℝ) (z : Level) :
    Measurable (Path.read X.D z (fun b => incF X s x b ^ 2)) ∧
      ∀ ω, |Path.read X.D z (fun b => incF X s x b ^ 2) ω| ≤ 4 :=
  read_mb X.D z _ ((incF_meas s x).pow_const 2) 4 fun b => by
    rw [abs_pow]
    have := incF_abs (X := X) s x b
    nlinarith [abs_nonneg (incF X s x b)]

private theorem V_mb (s : History.Word) (x : ℝ) (q : Level) :
    Measurable (Path.read X.D q (fun b => (incF X s x b - Path.read X.D q (incF X s x) b.1) ^ 2)) ∧
      ∀ ω, |Path.read X.D q (fun b => (incF X s x b - Path.read X.D q (incF X s x) b.1) ^ 2) ω| ≤ 16 := by
  have hm := read_mb X.D q (incF X s x) (incF_meas s x) 2 (incF_abs s x)
  refine read_mb X.D q (fun b => (incF X s x b - Path.read X.D q (incF X s x) b.1) ^ 2)
    (((incF_meas s x).sub (hm.1.comp measurable_fst)).pow_const 2) 16 fun b => ?_
  show |(incF X s x b - Path.read X.D q (incF X s x) b.1) ^ 2| ≤ 16
  rw [abs_pow]
  have h1 := incF_abs (X := X) s x b
  have h2 := hm.2 b.1
  have h3 : |incF X s x b - Path.read X.D q (incF X s x) b.1| ≤ 4 :=
    (abs_sub _ _).trans (by linarith)
  nlinarith [abs_nonneg (incF X s x b - Path.read X.D q (incF X s x) b.1)]

private theorem read_nonneg (D : Trial) (q : Level) (F : Path.Branch D → ℝ) (hF : ∀ b, 0 ≤ F b)
    (ω : Path.Point D) : 0 ≤ Path.read D q F ω :=
  integral_nonneg fun σ => hF (ω, σ)

private theorem weight_mb (s : History.Word) (x : ℝ) :
    Measurable (X.offWeight s x) ∧ (∃ Cw : ℝ, ∀ ω, |X.offWeight s x ω| ≤ Cw) ∧
      ∀ ω, 1 ≤ X.offWeight s x ω := by
  let S0 := comb (jointPast (X.past (row s) x))
  let G : (JointName (row s).length → Configuration X.D.N) → ℝ :=
    fun w => 1 + ∑ a, |X.charge (row s) a x w|^(offOrder s)
  have e : X.offWeight s x = fun ω => rawPrefixRead X.D S0 G ω := rfl
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) S0.sideShape
  let _ := S0.trialSideKernel_markov X.D
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact (rawPrefixRead_measurable X.D S0 G).comp (Path.measurable_sample X.D)
  · obtain ⟨Cb, hCb⟩ := (Set.finite_range (fun ζ : SideOutcome X.D.N S0 =>
      ‖G (fun o => S0.readSide ζ (.inl o))‖)).bddAbove
    refine ⟨Cb, fun ω => ?_⟩
    rw [e]
    unfold rawPrefixRead
    have _ : IsProbabilityMeasure (S0.trialSideKernel X.D ω) :=
      (S0.trialSideKernel_markov X.D).isProbabilityMeasure ω
    have := norm_integral_le_of_norm_le_const (μ := S0.trialSideKernel X.D ω) (C := Cb)
      (.of_forall fun ζ => hCb (Set.mem_range_self ζ))
    simpa using this
  · intro ω
    rw [e]
    unfold rawPrefixRead
    have _ : IsProbabilityMeasure (S0.trialSideKernel X.D ω) :=
      (S0.trialSideKernel_markov X.D).isProbabilityMeasure ω
    have h1 : (∫ _ζ, (1:ℝ) ∂S0.trialSideKernel X.D ω) = 1 := by simp
    rw [← h1]
    exact integral_mono (integrable_const _) Integrable.of_finite fun ζ =>
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private theorem integ_le (F Y : Path.Point X.D → ℝ) (s : History.Word) (x : ℝ) (K : ℝ)
    (hY : Measurable Y) (hYb : ∀ ω, |Y ω| ≤ 16)
    (h0 : ∀ᵐ ω ∂Path.law X.D, 0 ≤ F ω)
    (h : ∀ᵐ ω ∂Path.law X.D, F ω ≤ K * (X.offWeight s x ω * Y ω)) :
    (∫ ω, F ω ∂Path.law X.D) ≤ K * ∫ ω, X.offWeight s x ω * Y ω ∂Path.law X.D := by
  obtain ⟨hWm, ⟨Cw, hCw⟩, -⟩ := weight_mb (X := X) s x
  have hI : Integrable (fun ω => X.offWeight s x ω * Y ω) (Path.law X.D) := by
    refine Integrable.of_bound (hWm.mul hY).aestronglyMeasurable (Cw * 16) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCw ω) (hYb ω) (abs_nonneg _) ((abs_nonneg _).trans (hCw ω))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg h0 (hI.const_mul K) h

end Regular

private theorem fin_single {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f d : Ω → ℝ) (c : ℝ)
    (h0 : ∫ z, f z ∂μ = 0) :
    (∫ z, f z * d z ∂μ)^2 ≤ (∫ z, f z ^ 2 ∂μ) * ∫ z, (d z - c) ^ 2 ∂μ := by
  have e : (∫ z, f z * d z ∂μ) = ∫ z, f z * (d z - c) ∂μ := by
    have : (∫ z, f z * (d z - c) ∂μ) = (∫ z, f z * d z ∂μ) - c * ∫ z, f z ∂μ := by
      rw [← integral_const_mul, ← integral_sub Integrable.of_finite Integrable.of_finite]
      congr 1; funext z; ring
    rw [this, h0, mul_zero, sub_zero]
  rw [e]
  exact fin_cs f (fun z => d z - c)

section Single
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private def C1 (s : History.Word) (g m : ℕ) : ℝ := Sides.price s.length (m+g+12)^2 * 2^(offOrder s + 1)

private theorem C1_one (s : History.Word) (g m : ℕ) : 1 ≤ C1 s g m := by
  unfold C1
  have h1 : 1 ≤ Sides.price s.length (m+g+12) := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ 2^(offOrder s + 1) := one_le_pow₀ (by norm_num)
  nlinarith

private theorem thermal_nonneg (D : Trial) (q : Level) : 0 ≤ physicalThermalSquare D q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem spread_le (x : ℝ) (hPr : ∀ a, 0 ≤ X.offSpread s a x) (a0 : OffIndex s) :
    X.offSpread s a0 x ≤ X.offPrescribed s x := by
  unfold Sample.offPrescribed
  have := Finset.single_le_sum (f := fun a => X.offSpread s a x + physicalThermalSquare X.D (X.offOld s x a))
    (fun a _ => add_nonneg (hPr a) (thermal_nonneg _ _)) (Finset.mem_univ a0)
  linarith [thermal_nonneg X.D (X.offOld s x a0)]

private theorem single_main {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) {x : ℝ} (hPr : ∀ a, 0 ≤ X.offSpread s a x)
    (h : R ∈ B.list) (hf : B.frame R S T) (hx : x ∈ X.region) {σ : Times}
    (hc : B.common R x σ) {mo : ℕ} {r : Fin k} {u : OffName s} (he : OutsideOne S T mo r u)
    (hm : mo = i ∨ mo = j) :
    (∫ ω, (X.offOne s x (B.hits R) (S.retimeClocks σ) u ω)^2 ∂Path.law X.D) ≤
      C1 s g m * B.fee x σ (exteriorDeparture 0 S u) := by
  obtain ⟨hal, h0, -⟩ := hc
  have hS := side_ordered hf h0
  have hmarg := marg_ae h hf h0 he.exterior
  have hsq := side_sq_ae G Ch M hs h hf hx hal hS (B.hits R)
  have hC1 : 0 ≤ C1 s g m := zero_le_one.trans (C1_one s g m)
  have hW1 := (weight_mb (X := X) s x).2.2
  unfold OffPanel.fee
  by_cases hold : exteriorDeparture 0 S u ∈ Set.range B.oldTime
  · rw [ite_eq_left hold]
    obtain ⟨a0, ha0⟩ := hold
    have hA : a0 ∈ B.hits R := hit_of hf he hm ha0.symm
    have hzero := part_zero_ae h hf hx hal hS hA hA
    have hq : σ (exteriorDeparture 0 S u) = X.offOld s x a0 := by
      rw [← ha0]; exact sigma_old hx hal a0
    rw [hq] at hmarg
    refine (integ_le _ _ s x (C1 s g m) (V_mb s x _).1 (V_mb s x _).2
      (.of_forall fun _ => sq_nonneg _) ?_).trans
      (mul_le_mul_of_nonneg_left (spread_le x hPr a0) hC1)
    filter_upwards [hmarg, hsq, hzero] with ω hm1 hsq1 hz1
    have hdev := hm1 (fun b => (incF X s x b - Path.read X.D (X.offOld s x a0) (incF X s x) b.1) ^ 2)
    have key := fin_single (exteriorSideKernel X.D (S.retimeClocks σ) ω)
      (fun ζ => X.offSide s x (B.hits R) (S.retimeClocks σ) ω ζ)
      (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u))
      (Path.read X.D (X.offOld s x a0) (incF X s x) ω) hz1
    rw [hdev] at key
    have hV0 := read_nonneg X.D (X.offOld s x a0)
      (fun b => (incF X s x b - Path.read X.D (X.offOld s x a0) (incF X s x) b.1) ^ 2)
      (fun b => sq_nonneg _) ω
    unfold Sample.offOne
    refine key.trans ?_
    calc _ ≤ (C1 s g m * X.offWeight s x ω) *
          Path.read X.D (X.offOld s x a0)
            (fun b => (incF X s x b - Path.read X.D (X.offOld s x a0) (incF X s x) b.1) ^ 2) ω :=
          mul_le_mul_of_nonneg_right hsq1 hV0
      _ = _ := by unfold C1; ring
  · rw [ite_eq_right hold]
    have hle : σ (exteriorDeparture 0 S u) ≤ X.offEnd s false x :=
      (dep_le_end hf h0 u).resolve_right (fun hn => hn he.exterior)
    unfold Sample.offFresh
    rw [ite_eq_left hle]
    refine integ_le _ _ s x (C1 s g m) (R_mb s x _).1 (fun ω => ((R_mb s x _).2 ω).trans (by norm_num))
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hmarg, hsq] with ω hm1 hsq1
    have hsec := hm1 (fun b => incF X s x b ^ 2)
    have key := fin_cs (μ := exteriorSideKernel X.D (S.retimeClocks σ) ω)
      (fun ζ => X.offSide s x (B.hits R) (S.retimeClocks σ) ω ζ)
      (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u))
    rw [hsec] at key
    have hR0 := read_nonneg X.D (σ (exteriorDeparture 0 S u)) (fun b => incF X s x b ^ 2)
      (fun b => sq_nonneg _) ω
    unfold Sample.offOne
    refine key.trans ?_
    calc _ ≤ (C1 s g m * X.offWeight s x ω) *
          Path.read X.D (σ (exteriorDeparture 0 S u)) (fun b => incF X s x b ^ 2) ω :=
          mul_le_mul_of_nonneg_right hsq1 hR0
      _ = _ := by unfold C1 incF; ring

end Single

private theorem abs_le_of_sq (v K a b : ℝ) (hK : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : v^2 ≤ K * (a * b)) : |v| ≤ K * (a + b) := by
  have hab : a * b ≤ (a + b)^2 := by nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hKK : K ≤ K^2 := by nlinarith
  have h1 : K * (a * b) ≤ (K * (a + b))^2 :=
    (mul_le_mul hKK hab (mul_nonneg ha hb) (sq_nonneg _)).trans_eq (by ring)
  have h2 : |v|^2 ≤ (K * (a + b))^2 := by rw [sq_abs]; linarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h2

section Double
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private def sideF (x : ℝ) (A : Finset (OffIndex s)) (ω : Path.Point X.D)
    (w : OffName s → Configuration X.D.N) : ℝ :=
  X.offCoeff s x A (old w) * ∏ a ∈ A, X.offNoise s x a (old w) ω

private theorem reads_side (x : ℝ) (A : Finset (OffIndex s)) (ω : Path.Point X.D)
    (U : OffName s → Prop) : Reads (names (fun _ => True) U) (sideF (X := X) x A ω) :=
  (reads_coeff x A _ _ (fun _ _ => trivial)).mul
    (Reads.prod _ fun a _ => reads_noise x ω a _ _ trivial)

private def Yw (B : OffPanel X s i j) (S : Spine (OffName s)) (x : ℝ) (σ : Times) (w : OffName s)
    (ω : Path.Point X.D) : ℝ :=
  if exteriorDeparture 0 S w ∈ Set.range B.oldTime then
    Path.read X.D (σ (exteriorDeparture 0 S w))
      (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S w)) (incF X s x) b.1) ^ 2) ω
  else Path.read X.D (σ (exteriorDeparture 0 S w)) (fun b => incF X s x b ^ 2) ω

private theorem Yw_mb (x : ℝ) (σ : Times) (w : OffName s) :
    Measurable (Yw B S x σ w) ∧ (∀ ω, |Yw B S x σ w ω| ≤ 16) ∧ ∀ ω, 0 ≤ Yw B S x σ w ω := by
  unfold Yw
  split_ifs
  · exact ⟨(V_mb s x _).1, (V_mb s x _).2, read_nonneg _ _ _ (fun _ => sq_nonneg _)⟩
  · exact ⟨(R_mb s x _).1, fun ω => ((R_mb s x _).2 ω).trans (by norm_num),
      read_nonneg _ _ _ (fun _ => sq_nonneg _)⟩

private theorem fee_ge (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    (hPr : ∀ a, 0 ≤ X.offSpread s a x) {σ : Times} (hal : B.aligned x σ)
    (h0 : B.ordered R false x σ) {w : OffName s} (hw : w ∈ S.labels) :
    (∫ ω, X.offWeight s x ω * Yw B S x σ w ω ∂Path.law X.D) ≤ B.fee x σ (exteriorDeparture 0 S w) := by
  unfold OffPanel.fee Yw
  by_cases hold : exteriorDeparture 0 S w ∈ Set.range B.oldTime
  · simp only [ite_eq_left hold]
    obtain ⟨a, ha⟩ := hold
    rw [← ha, sigma_old hx hal a]
    exact spread_le x hPr a
  · simp only [ite_eq_right hold]
    have hle : σ (exteriorDeparture 0 S w) ≤ X.offEnd s false x :=
      (dep_le_end hf h0 w).resolve_right (fun hn => hn hw)
    unfold Sample.offFresh
    rw [ite_eq_left hle]
    rfl

private theorem integ_two (F : Path.Point X.D → ℝ) (Y1 Y2 : Path.Point X.D → ℝ) (x : ℝ) (K : ℝ)
    (hY1 : Measurable Y1) (hY1b : ∀ ω, |Y1 ω| ≤ 16) (hY2 : Measurable Y2) (hY2b : ∀ ω, |Y2 ω| ≤ 16)
    (h0 : ∀ᵐ ω ∂Path.law X.D, 0 ≤ F ω)
    (h : ∀ᵐ ω ∂Path.law X.D, F ω ≤ K * (X.offWeight s x ω * Y1 ω + X.offWeight s x ω * Y2 ω)) :
    (∫ ω, F ω ∂Path.law X.D) ≤ K * ((∫ ω, X.offWeight s x ω * Y1 ω ∂Path.law X.D) +
      ∫ ω, X.offWeight s x ω * Y2 ω ∂Path.law X.D) := by
  obtain ⟨hWm, ⟨Cw, hCw⟩, -⟩ := weight_mb (X := X) s x
  have hI (Y : Path.Point X.D → ℝ) (hY : Measurable Y) (hYb : ∀ ω, |Y ω| ≤ 16) :
      Integrable (fun ω => X.offWeight s x ω * Y ω) (Path.law X.D) := by
    refine Integrable.of_bound (hWm.mul hY).aestronglyMeasurable (Cw * 16) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCw ω) (hYb ω) (abs_nonneg _) ((abs_nonneg _).trans (hCw ω))
  rw [← integral_add (hI Y1 hY1 hY1b) (hI Y2 hY2 hY2b), ← integral_const_mul]
  exact integral_mono_of_nonneg h0 (((hI Y1 hY1 hY1b).add (hI Y2 hY2 hY2b)).const_mul K) h

private theorem noise_zero_ae (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (hS : (S.retimeClocks σ).sideOrdered) (a0 : OffIndex s) :
    ∀ᵐ ω ∂Path.law X.D, (∫ ζ, X.offNoise s x a0 (old (sideSpin X.D (S.retimeClocks σ) ζ)) ω
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) = 0 := by
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have h1 := prior_read h hf hx hal hS (fun w => X.charge (row s) a0 x w)
    (fun f g hfg => charge_congr' x a0 f g (fun b => hfg a0 b))
  have h2 := comb_charge_mean X.D hN X.ht.1 (X.past (row s) x) a0 (X.widths (row s) a0)
  filter_upwards [h1, h2] with ω e1 e2
  unfold Sample.offNoise
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
  change (∫ ζ, X.charge (row s) a0 x (old (sideSpin X.D (S.retimeClocks σ) ζ))
    ∂(S.retimeClocks σ).trialSideKernel X.D ω) - _ = 0
  rw [e1.trans e2]
  simp [Sample.offOld]

private theorem sq_mul_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) :
    (∫ z, (f z * g z) ^ 2 ∂μ) = ∫ z, f z ^ 2 * g z ^ 2 ∂μ :=
  integral_congr_ae (.of_forall fun _ => mul_pow _ _ _)

private theorem pw_FF {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (h0 : B.ordered R false x σ) {u v : OffName s}
    (hu : u ∈ S.labels) (hv : v ∈ S.labels) (hfree : exteriorDeparture 0 S u ∉ Set.range B.oldTime)
    (A : Finset (OffIndex s)) :
    ∀ᵐ ω ∂Path.law X.D, |∫ ζ, X.offSide s x A (S.retimeClocks σ) ω ζ *
        (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω| ≤
      C1 s g m * (X.offWeight s x ω *
          Path.read X.D (σ (exteriorDeparture 0 S u)) (fun b => incF X s x b ^ 2) ω +
        X.offWeight s x ω *
          Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω) := by
  have hS := side_ordered hf h0
  filter_upwards [side_sq_ae G Ch M hs h hf hx hal hS A, marg_ae h hf h0 hu, marg_ae h hf h0 hv]
    with ω hsq hm1 hm2
  have hW1 := (weight_mb (X := X) s x).2.2 ω
  have hC := C1_one s g m
  have hind := indep_route h hf σ (fun _ => True) (fun _ => False) (fun _ => False) (· = u)
    (fun _ h => h.elim) (fun w hw => hw ▸ hu) (fun _ _ _ h => h.elim)
    (fun a w _ hw => by rw [hw]; exact fun e => hfree ⟨a, e⟩) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) (fun w => sideF x A ω w ^ 2) (fun w => incF X s x (ω, w u) ^ 2)
    ((reads_side x A ω _).pow 2) (reads_inc (fun c => incF X s x (ω, c) ^ 2) _ _ rfl) ω
  have hR1 := hm1 (fun b => incF X s x b ^ 2)
  have hR2 := hm2 (fun b => incF X s x b ^ 2)
  have hR1n := read_nonneg X.D (σ (exteriorDeparture 0 S u)) (fun b => incF X s x b ^ 2)
    (fun b => sq_nonneg _) ω
  have hR2n := read_nonneg X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2)
    (fun b => sq_nonneg _) ω
  have key := fin_amgm (μ := exteriorSideKernel X.D (S.retimeClocks σ) ω)
    (fun ζ => sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ) *
      incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u))
    (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v))
  rw [sq_mul_eq, hind, hR1, hR2] at key
  change (∫ ζ, (sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ))^2
    ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) ≤ _ at hsq
  have e : (∫ ζ, X.offSide s x A (S.retimeClocks σ) ω ζ *
        (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) =
      ∫ ζ, sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ) *
        incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u) *
        incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω :=
    integral_congr_ae (.of_forall fun ζ => (mul_assoc _ _ _).symm)
  rw [e]
  refine key.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hsq hR1n
  have h2 : Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω ≤
      C1 s g m * (X.offWeight s x ω *
        Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω) := by
    have : 1 ≤ C1 s g m * X.offWeight s x ω := one_le_mul_of_one_le_of_one_le hC hW1
    nlinarith
  have hc1 : Sides.price s.length (m+g+12)^2 * 2^(offOrder s + 1) = C1 s g m := rfl
  rw [hc1] at h1
  nlinarith [mul_nonneg (zero_le_one.trans hC) (mul_nonneg (zero_le_one.trans hW1) hR1n)]

private theorem pw_PF {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (h0 : B.ordered R false x σ) {u v : OffName s}
    (hu : u ∈ S.labels) (hv : v ∈ S.labels) {A : Finset (OffIndex s)} {a1 : OffIndex s}
    (ha1 : a1 ∈ A) (hdu : exteriorDeparture 0 S u = B.oldTime a1)
    (hfree : exteriorDeparture 0 S v ∉ Set.range B.oldTime) :
    ∀ᵐ ω ∂Path.law X.D, |∫ ζ, X.offSide s x A (S.retimeClocks σ) ω ζ *
        (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω| ≤
      C1 s g m * (X.offWeight s x ω * Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω +
        X.offWeight s x ω *
          Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω) := by
  have hS := side_ordered hf h0
  filter_upwards [side_sq_ae G Ch M hs h hf hx hal hS A, marg_ae h hf h0 hu, marg_ae h hf h0 hv,
    part_zero_ae h hf hx hal hS ha1 ha1] with ω hsq hm1 hm2 hz
  have hW1 := (weight_mb (X := X) s x).2.2 ω
  have hC := C1_one s g m
  have hind := indep_route h hf σ (fun _ => True) (fun _ => False) (· = u) (· = v)
    (fun w hw => hw ▸ hu) (fun w hw => hw ▸ hv) (fun _ _ _ h => h.elim)
    (fun a w _ hw => by rw [hw]; exact fun e => hfree ⟨a, e⟩) (fun _ _ _ h => h.elim)
    (fun w w' hw hw' => by
      rw [hw, hw', hdu]; exact fun e => hfree ⟨a1, e⟩)
    (fun w => sideF x A ω w * incF X s x (ω, w u)) (fun w => incF X s x (ω, w v))
    ((reads_side x A ω _).mul (reads_inc (fun c => incF X s x (ω, c)) _ _ rfl))
    (reads_inc (fun c => incF X s x (ω, c)) _ _ rfl) ω
  have hR2 := hm2 (fun b => incF X s x b ^ 2)
  have hV1 := hm1 (fun b => (incF X s x b -
    Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2)
  have hR2n := read_nonneg X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2)
    (fun b => sq_nonneg _) ω
  have hV1n := read_nonneg X.D (σ (exteriorDeparture 0 S u))
    (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2)
    (fun b => sq_nonneg _) ω
  have k1 := fin_single (exteriorSideKernel X.D (S.retimeClocks σ) ω)
    (fun ζ => sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ))
    (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u))
    (Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) ω) hz
  rw [hV1] at k1
  have k2 := fin_jensen (μ := exteriorSideKernel X.D (S.retimeClocks σ) ω)
    (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v)) 2
  simp only [sq_abs] at k2
  rw [hR2] at k2
  change (∫ ζ, (sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ))^2
    ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) ≤ _ at hsq
  have e : (∫ ζ, X.offSide s x A (S.retimeClocks σ) ω ζ *
        (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) =
      ∫ ζ, (sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ) *
        incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u)) *
        incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω :=
    integral_congr_ae (.of_forall fun ζ => (mul_assoc _ _ _).symm)
  rw [e, hind]
  have hc1 : Sides.price s.length (m+g+12)^2 * 2^(offOrder s + 1) = C1 s g m := rfl
  rw [hc1] at hsq
  have hsq0 : 0 ≤ ∫ ζ, (sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ))^2
      ∂exteriorSideKernel X.D (S.retimeClocks σ) ω := integral_nonneg fun _ => sq_nonneg _
  have hfin : ((∫ ζ, sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ) *
        incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u) ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) *
      ∫ ζ, incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) ^ 2 ≤
      (C1 s g m * X.offWeight s x ω) * (Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω *
        Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω) := by
    rw [mul_pow]
    calc _ ≤ ((∫ ζ, (sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ))^2
            ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) * Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω) *
          Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω :=
          mul_le_mul k1 k2 (sq_nonneg _) (mul_nonneg hsq0 hV1n)
      _ ≤ ((C1 s g m * X.offWeight s x ω) * Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω) *
          Path.read X.D (σ (exteriorDeparture 0 S v)) (fun b => incF X s x b ^ 2) ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hV1n) hR2n
      _ = _ := by ring
  have := abs_le_of_sq _ _ _ _ (one_le_mul_of_one_le_of_one_le hC hW1) hV1n hR2n hfin
  calc _ ≤ _ := this
    _ = _ := by ring

private theorem pw_PP {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) (h : R ∈ B.list) (hf : B.frame R S T) {x : ℝ} (hx : x ∈ X.region)
    {σ : Times} (hal : B.aligned x σ) (h0 : B.ordered R false x σ) {u v : OffName s}
    (hu : u ∈ S.labels) (hv : v ∈ S.labels) {A : Finset (OffIndex s)} {a1 a2 : OffIndex s}
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (h12 : a1 ≠ a2) (hdu : exteriorDeparture 0 S u = B.oldTime a1)
    (hdv : exteriorDeparture 0 S v = B.oldTime a2) :
    ∀ᵐ ω ∂Path.law X.D, |∫ ζ, X.offSide s x A (S.retimeClocks σ) ω ζ *
        (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω| ≤
      C1 s g m * (X.offWeight s x ω * Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω +
        X.offWeight s x ω * Path.read X.D (σ (exteriorDeparture 0 S v))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S v)) (incF X s x) b.1) ^ 2) ω) := by
  have hS := side_ordered hf h0
  have ha1' : a1 ∈ A.erase a2 := Finset.mem_erase.mpr ⟨h12, ha1⟩
  filter_upwards [side_sq_ae G Ch M hs h hf hx hal hS A, marg_ae h hf h0 hu, marg_ae h hf h0 hv,
    part_zero_ae h hf hx hal hS ha1 ha1', noise_zero_ae h hf hx hal hS a2] with ω hsq hm1 hm2 hzG hz2
  have hW1 := (weight_mb (X := X) s x).2.2 ω
  have hC := C1_one s g m
  let Z2 : (OffName s → Configuration X.D.N) → ℝ := fun w => X.offNoise s x a2 (old w) ω
  let G1 : (OffName s → Configuration X.D.N) → ℝ := fun w =>
    X.offCoeff s x A (old w) * ∏ a ∈ A.erase a2, X.offNoise s x a (old w) ω
  have hside (w : OffName s → Configuration X.D.N) : sideF x A ω w = Z2 w * G1 w := by
    simp only [sideF, Z2, G1]
    rw [← Finset.mul_prod_erase A _ ha2]
    ring
  have rZ : Reads (names (· = a2) (fun _ => False)) Z2 := reads_noise x ω a2 _ _ rfl
  have rG : Reads (names (· ≠ a2) (fun _ => False)) G1 :=
    (reads_coeff x A _ _ (fun a ha (e : a = a2) => ha (e ▸ ha2))).mul
      (Reads.prod _ fun a ha => reads_noise x ω a _ _ (Finset.ne_of_mem_erase ha))
  have hII : ∀ a a', a = a2 → a' ≠ a2 → B.oldTime a ≠ B.oldTime a' :=
    fun a a' ha ha' e => ha' ((oldTime_inj e).symm.trans ha)
  have hind1 := indep_route h hf σ (· = a2) (· ≠ a2) (· = v) (· = u)
    (fun w hw => hw ▸ hv) (fun w hw => hw ▸ hu) hII
    (fun a w ha hw => by
      rw [hw, hdu, ha]; exact fun e => h12 (oldTime_inj e).symm)
    (fun w a hw ha => by rw [hw, hdv]; exact fun e => ha (oldTime_inj e).symm)
    (fun w w' hw hw' => by rw [hw, hw', hdu, hdv]; exact fun e => h12 (oldTime_inj e).symm)
    (fun w => Z2 w * incF X s x (ω, w v)) (fun w => G1 w * incF X s x (ω, w u))
    ((rZ.mono fun y hy => by rcases hy with hy | hy; exact Or.inl hy; exact hy.elim).mul
      (reads_inc (fun c => incF X s x (ω, c)) _ _ rfl))
    ((rG.mono fun y hy => by rcases hy with hy | hy; exact Or.inl hy; exact hy.elim).mul
      (reads_inc (fun c => incF X s x (ω, c)) _ _ rfl)) ω
  have hind2 := indep_route h hf σ (· = a2) (· ≠ a2) (fun _ => False) (fun _ => False)
    (fun _ h => h.elim) (fun _ h => h.elim) hII (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) (fun w => Z2 w ^ 2) (fun w => G1 w ^ 2) (rZ.pow 2) (rG.pow 2) ω
  have hV1 := hm1 (fun b => (incF X s x b -
    Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2)
  have hV2 := hm2 (fun b => (incF X s x b -
    Path.read X.D (σ (exteriorDeparture 0 S v)) (incF X s x) b.1) ^ 2)
  have hV1n := read_nonneg X.D (σ (exteriorDeparture 0 S u))
    (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2)
    (fun b => sq_nonneg _) ω
  have hV2n := read_nonneg X.D (σ (exteriorDeparture 0 S v))
    (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S v)) (incF X s x) b.1) ^ 2)
    (fun b => sq_nonneg _) ω
  have k1 := fin_single (exteriorSideKernel X.D (S.retimeClocks σ) ω)
    (fun ζ => Z2 (sideSpin X.D (S.retimeClocks σ) ζ))
    (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v))
    (Path.read X.D (σ (exteriorDeparture 0 S v)) (incF X s x) ω) hz2
  have k2 := fin_single (exteriorSideKernel X.D (S.retimeClocks σ) ω)
    (fun ζ => G1 (sideSpin X.D (S.retimeClocks σ) ζ))
    (fun ζ => incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u))
    (Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) ω) hzG
  rw [hV2] at k1
  rw [hV1] at k2
  have hsq' : (∫ ζ, Z2 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2 ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) *
      (∫ ζ, G1 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2 ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) ≤
      C1 s g m * X.offWeight s x ω := by
    rw [← hind2]
    refine le_trans (le_of_eq ?_) hsq
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change Z2 _ ^ 2 * G1 _ ^ 2 = (sideF x A ω _) ^ 2
    rw [hside]; ring
  have e : (∫ ζ, X.offSide s x A (S.retimeClocks σ) ω ζ *
        (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) =
      ∫ ζ, (Z2 (sideSpin X.D (S.retimeClocks σ) ζ) * incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v)) *
        (G1 (sideSpin X.D (S.retimeClocks σ) ζ) * incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u))
        ∂exteriorSideKernel X.D (S.retimeClocks σ) ω := by
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    change sideF x A ω (sideSpin X.D (S.retimeClocks σ) ζ) *
      (incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ u) *
        incF X s x (ω, sideSpin X.D (S.retimeClocks σ) ζ v)) = _
    rw [hside]; ring
  rw [e, hind1]
  have h0Z : 0 ≤ ∫ ζ, Z2 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2
      ∂exteriorSideKernel X.D (S.retimeClocks σ) ω := integral_nonneg fun _ => sq_nonneg _
  have h0G : 0 ≤ ∫ ζ, G1 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2
      ∂exteriorSideKernel X.D (S.retimeClocks σ) ω := integral_nonneg fun _ => sq_nonneg _
  refine (abs_le_of_sq _ _ _ _ (one_le_mul_of_one_le_of_one_le hC hW1) hV1n hV2n ?_).trans_eq (by ring)
  rw [mul_pow]
  calc _ ≤ ((∫ ζ, Z2 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2 ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) *
        Path.read X.D (σ (exteriorDeparture 0 S v))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S v)) (incF X s x) b.1) ^ 2) ω) *
      ((∫ ζ, G1 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2 ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) *
        Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω) :=
        mul_le_mul k1 k2 (sq_nonneg _) (mul_nonneg h0Z hV2n)
    _ = ((∫ ζ, Z2 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2 ∂exteriorSideKernel X.D (S.retimeClocks σ) ω) *
        (∫ ζ, G1 (sideSpin X.D (S.retimeClocks σ) ζ) ^ 2 ∂exteriorSideKernel X.D (S.retimeClocks σ) ω)) *
        (Path.read X.D (σ (exteriorDeparture 0 S u))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S u)) (incF X s x) b.1) ^ 2) ω *
        Path.read X.D (σ (exteriorDeparture 0 S v))
          (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S v)) (incF X s x) b.1) ^ 2) ω) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq' (mul_nonneg hV1n hV2n)

private theorem Yw_free {x : ℝ} {σ : Times} {w : OffName s}
    (hw : exteriorDeparture 0 S w ∉ Set.range B.oldTime) (ω : Path.Point X.D) :
    Yw B S x σ w ω = Path.read X.D (σ (exteriorDeparture 0 S w)) (fun b => incF X s x b ^ 2) ω := by
  unfold Yw; rw [ite_eq_right hw]

private theorem Yw_presc {x : ℝ} {σ : Times} {w : OffName s}
    (hw : exteriorDeparture 0 S w ∈ Set.range B.oldTime) (ω : Path.Point X.D) :
    Yw B S x σ w ω = Path.read X.D (σ (exteriorDeparture 0 S w))
      (fun b => (incF X s x b - Path.read X.D (σ (exteriorDeparture 0 S w)) (incF X s x) b.1) ^ 2) ω := by
  unfold Yw; rw [ite_eq_left hw]

private theorem double_main {g m : ℕ} (G : X.Geo g) (Ch : X.Charts) (M : X.Moments m)
    (hs : s.length < X.d) {x : ℝ} (hPr : ∀ a, 0 ≤ X.offSpread s a x)
    (h : R ∈ B.list) (hf : B.frame R S T) (hx : x ∈ X.region) {σ : Times}
    (hc : B.common R x σ) {r t : Fin k} {u v : OffName s} (he : OutsideOne S T i r u)
    (hl : OutsideOne S T j t v)
    (hd : exteriorDeparture 0 S u = exteriorDeparture 0 S v →
      exteriorDeparture 0 S u ∉ Set.range B.oldTime) :
    |X.offTwo s x (B.hits R) (S.retimeClocks σ) u v| ≤
      C1 s g m * (B.fee x σ (exteriorDeparture 0 S u) + B.fee x σ (exteriorDeparture 0 S v)) := by
  obtain ⟨hal, h0, -⟩ := hc
  have hu := he.exterior
  have hv := hl.exterior
  have hC : 0 ≤ C1 s g m := zero_le_one.trans (C1_one s g m)
  let Xf : Path.Point X.D → ℝ := fun ω => ∫ ζ, X.offSide s x (B.hits R) (S.retimeClocks σ) ω ζ *
    (X.offInc s x (S.retimeClocks σ) u ω ζ * X.offInc s x (S.retimeClocks σ) v ω ζ)
    ∂exteriorSideKernel X.D (S.retimeClocks σ) ω
  have hswap : ∀ ω, Xf ω = ∫ ζ, X.offSide s x (B.hits R) (S.retimeClocks σ) ω ζ *
      (X.offInc s x (S.retimeClocks σ) v ω ζ * X.offInc s x (S.retimeClocks σ) u ω ζ)
      ∂exteriorSideKernel X.D (S.retimeClocks σ) ω := fun ω =>
    integral_congr_ae (.of_forall fun ζ => by simp only [mul_comm (X.offInc s x _ u ω ζ)])
  have hpt : ∀ᵐ ω ∂Path.law X.D, |Xf ω| ≤ C1 s g m *
      (X.offWeight s x ω * Yw B S x σ u ω + X.offWeight s x ω * Yw B S x σ v ω) := by
    by_cases hU : exteriorDeparture 0 S u ∈ Set.range B.oldTime
    · obtain ⟨a1, ha1⟩ := hU
      have hA1 := hit_of hf he (Or.inl rfl) ha1.symm
      by_cases hV : exteriorDeparture 0 S v ∈ Set.range B.oldTime
      · obtain ⟨a2, ha2⟩ := hV
        have hA2 := hit_of hf hl (Or.inr rfl) ha2.symm
        have h12 : a1 ≠ a2 := by
          rintro rfl
          exact hd (ha1.symm.trans ha2) ⟨a1, ha1⟩
        filter_upwards [pw_PP G Ch M hs h hf hx hal h0 hu hv hA1 hA2 h12 ha1.symm ha2.symm] with ω hω
        rw [Yw_presc ⟨a1, ha1⟩, Yw_presc ⟨a2, ha2⟩]
        exact hω
      · filter_upwards [pw_PF G Ch M hs h hf hx hal h0 hu hv hA1 ha1.symm hV] with ω hω
        rw [Yw_presc ⟨a1, ha1⟩, Yw_free hV]
        exact hω
    · by_cases hV : exteriorDeparture 0 S v ∈ Set.range B.oldTime
      · obtain ⟨a2, ha2⟩ := hV
        have hA2 := hit_of hf hl (Or.inr rfl) ha2.symm
        filter_upwards [pw_PF G Ch M hs h hf hx hal h0 hv hu hA2 ha2.symm hU] with ω hω
        rw [Yw_free hU, Yw_presc ⟨a2, ha2⟩, hswap, add_comm]
        exact hω
      · filter_upwards [pw_FF G Ch M hs h hf hx hal h0 hu hv hU (B.hits R)] with ω hω
        rw [Yw_free hU, Yw_free hV]
        exact hω
  have hint := integ_two (fun ω => |Xf ω|) (Yw B S x σ u) (Yw B S x σ v) x (C1 s g m)
    (Yw_mb x σ u).1 (Yw_mb x σ u).2.1 (Yw_mb x σ v).1 (Yw_mb x σ v).2.1
    (.of_forall fun _ => abs_nonneg _) hpt
  unfold Sample.offTwo
  refine (abs_integral_le_integral_abs).trans (hint.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (fee_ge hf hx hPr hal h0 hu) (fee_ge hf hx hPr hal h0 hv)) hC

end Double

private theorem C1_le (s : History.Word) (g m : ℕ) :
    C1 s g m ≤ Sides.price s.length (2*(m+g+12)+6) := by
  unfold C1 Sides.price offOrder
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h1 : 4 * (s.length + 1) + 1 ≤ 6 * (s.length + 1)^2 := by nlinarith
  nlinarith

private theorem fee_nonneg {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    {B : OffPanel X s i j} {x : ℝ} (hP0 : 0 ≤ X.offPrescribed s x) (σ : Times) (w : Level) :
    0 ≤ B.fee x σ w := by
  unfold OffPanel.fee
  split_ifs
  · exact hP0
  · unfold Sample.offFresh
    split_ifs
    · exact integral_nonneg fun ω => mul_nonneg
        (zero_le_one.trans ((weight_mb (X := X) s x).2.2 ω))
        (read_nonneg _ _ _ (fun _ => sq_nonneg _) ω)
    · exact le_rfl

public theorem OffSide : SKSharp.Low.OffSideStatement := by
  intro _ P g m t
  refine ⟨2*(m+g+12)+6, Filter.Eventually.of_forall fun b =>
    Filter.Eventually.of_forall fun n => fun X _ _ G Ch M hPr _ => ⟨?_, ?_⟩⟩
  · intro s hs i j _ B R hR S u v hsing x hx σ hc
    obtain ⟨k, T, r, t', hf, _, hcase⟩ := hsing
    have hP := (hPr s hs).2 x hx
    have hPr' : ∀ a, 0 ≤ X.offSpread s a x := fun a => (hP.2 a).1
    have hfee := fee_nonneg (B := B) hP.1 σ (exteriorDeparture 0 S u)
    rcases hcase with ⟨he, -, -⟩ | ⟨he, -, -⟩
    · exact (single_main G Ch M hs hPr' hR hf hx hc he (Or.inl rfl)).trans
        (mul_le_mul_of_nonneg_right (C1_le s g m) hfee)
    · exact (single_main G Ch M hs hPr' hR hf hx hc he (Or.inr rfl)).trans
        (mul_le_mul_of_nonneg_right (C1_le s g m) hfee)
  · intro s hs i j _ B R hR S u v hdbl hd x hx σ hc
    obtain ⟨k, T, r, t', hf, _, he, hl⟩ := hdbl
    have hP := (hPr s hs).2 x hx
    have hPr' : ∀ a, 0 ≤ X.offSpread s a x := fun a => (hP.2 a).1
    exact (double_main G Ch M hs hPr' hR hf hx hc he hl hd).trans
      (mul_le_mul_of_nonneg_right (C1_le s g m)
        (add_nonneg (fee_nonneg hP.1 σ _) (fee_nonneg hP.1 σ _)))

end

end SKSharp.Lower.Proofs
