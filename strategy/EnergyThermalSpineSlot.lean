module
public import EnergyDetachedSideAverage
public import EnergyThermalProduct
public import EnergySpineStemKernel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.Spine SKSharp.Path
open scoped NNReal ENNReal Topology Classical
namespace SKSharp.Heat.Spine
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

inductive SideSlot {X : Type} (cut : Level) (R : CompactForest X) : Spine X → Type
  | left (S : Spine X) (P : CompactForest X) : SideSlot cut R (.fork cut R S P)
  | right (P : CompactForest X) (S : Spine X) : SideSlot cut R (.fork cut P S R)
  | step {a : Level} {L P : CompactForest X} {S : Spine X} :
      SideSlot cut R S → SideSlot cut R (.fork a L S P)

namespace SideSlot

variable {X : Type} {a : Level} {R : CompactForest X} {S : Spine X}

def project (n : ℕ) : {S : Spine X} → SideSlot a R S →
    SideOutcome n S → ForestOutcome (Configuration n) (forestShapeOf R).1
  | _, .left _ _ => Prod.fst
  | _, .right _ _ => fun s => s.2.1
  | _, .step j => fun s => j.project n s.2.2

theorem project_measurable (n : ℕ) (i : SideSlot a R S) : Measurable (i.project n) := by
  induction i with
  | left => exact measurable_fst
  | right => exact measurable_fst.comp measurable_snd
  | step _ hi => exact hi.comp (measurable_snd.comp measurable_snd)

theorem trialSideKernel_map (D : Trial) (i : SideSlot a R S) (ω : Sample D) :
    ((S.trialSideKernel D) ω).map (i.project D.N) =
      trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2 ω := by
  induction i with
  | left S P =>
    let L := trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2
    let M := trialPathForest D a (forestShapeOf P).1 (forestShapeOf P).2
    let K := S.trialSideKernel D
    let _ : IsMarkovKernel L := trialPathForest_markov D a _ _
    let _ : IsMarkovKernel M := trialPathForest_markov D a _ _
    let _ : IsMarkovKernel K := S.trialSideKernel_markov D
    change ((L ×ₖ (M ×ₖ K)) ω).map Prod.fst = L ω
    rw [← Kernel.fst_apply,Kernel.fst_prod]
  | right P S =>
    let L := trialPathForest D a (forestShapeOf P).1 (forestShapeOf P).2
    let M := trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2
    let K := S.trialSideKernel D
    let _ : IsMarkovKernel L := trialPathForest_markov D a _ _
    let _ : IsMarkovKernel M := trialPathForest_markov D a _ _
    let _ : IsMarkovKernel K := S.trialSideKernel_markov D
    change ((L ×ₖ (M ×ₖ K)) ω).map (Prod.fst ∘ Prod.snd) = M ω
    rw [← Measure.map_map measurable_fst measurable_snd, ← Kernel.snd_apply, Kernel.snd_prod,
      ← Kernel.fst_apply, Kernel.fst_prod]
  | @step b L P T j hj =>
    let K := T.trialSideKernel D
    let L' := trialPathForest D b (forestShapeOf L).1 (forestShapeOf L).2
    let P' := trialPathForest D b (forestShapeOf P).1 (forestShapeOf P).2
    let _ : IsMarkovKernel K := T.trialSideKernel_markov D
    let _ : IsMarkovKernel L' := trialPathForest_markov D b _ _
    let _ : IsMarkovKernel P' := trialPathForest_markov D b _ _
    change ((L' ×ₖ (P' ×ₖ K)) ω).map (j.project D.N ∘ (Prod.snd ∘ Prod.snd)) = _
    rw [← Measure.map_map (j.project_measurable D.N) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd,← Kernel.snd_apply, Kernel.snd_prod,
      ← Kernel.snd_apply,Kernel.snd_prod]
    exact hj

theorem trialSideKernel_integral (D : Trial) (i : SideSlot a R S) (ω : Sample D)
    (f : ForestOutcome (Configuration D.N) (forestShapeOf R).1 → ℝ) :
    (∫ y, f (i.project D.N y) ∂S.trialSideKernel D ω) =
      ∫ y, f y ∂trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2 ω := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf R).1
  rw [← integral_map (i.project_measurable D.N).aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    i.trialSideKernel_map D ω]

theorem pairProjection_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p q : Level) (i : SideSlot (min p q) R S) (hR : R.forward (min p q))
    (x y : X) (hxy : x ≠ y)
    (hPair : ∀ v ∈ ({x,y} : Finset X), (forestShapeLabels (forestShapeOf R).1).count v = 1)
    (hTrim : R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = delayedPairForest x y q ∨
      (min p q = q ∧ R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = Spine.two x y))
    (w : ℝ) (k : ℕ) :
    let r := fun z =>
      (overlap D.N (forestReadName (Configuration D.N) (forestShapeOf R).1 x (i.project D.N z))
        (forestReadName (Configuration D.N) (forestShapeOf R).1 y (i.project D.N z)) -
        expectedSelfOverlap D q)/w
    (fun ω : Path.Point D => ∫ z, |r z|^k ∂S.trialSideKernel D ω) =ᵐ[Path.law D]
      Sites.pairProjection D p q w k := by
  intro r
  let F : PairSpin D → ℝ := fun z =>
    |(overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^k
  have h₀ := Energy.detachedSide_average D hN ht (min_le_right p q) R hR x y hxy hPair hTrim F
  have h₁ : pathPairRead D q F = Path.sidePair D q w k := funext (pathPairRead_power D q w k)
  dsimp only at h₀
  rw [h₁] at h₀
  have h₂ : (fun ω : Path.Point D => ∫ z, |r z|^k ∂S.trialSideKernel D ω) =ᵐ[Path.law D]
      fun ω => ∫ z, F (forestReadName (Configuration D.N) (forestShapeOf R).1 x z,
        forestReadName (Configuration D.N) (forestShapeOf R).1 y z)
        ∂trialPathForest D (min p q) (forestShapeOf R).1 (forestShapeOf R).2 ω :=
    .of_forall fun ω => by
      change (∫ z, F (forestReadName (Configuration D.N) (forestShapeOf R).1 x (i.project D.N z),
        forestReadName (Configuration D.N) (forestShapeOf R).1 y (i.project D.N z)) ∂S.trialSideKernel D ω) = _
      exact i.trialSideKernel_integral D ω (fun z => F
        (forestReadName (Configuration D.N) (forestShapeOf R).1 x z,
         forestReadName (Configuration D.N) (forestShapeOf R).1 y z))
  exact h₂.trans (h₀.trans (Energy.pairProjection_eq_cut D hN ht p q w k).symm)

theorem project_occurs (n : ℕ) (i : SideSlot a R S) (z : SideOutcome n S) (x : X)
    (σ : Configuration n) (h : occursForest x σ (forestShapeOf R).1 (i.project n z)) :
    occursForest x σ S.sideShape z := by
  induction i with
  | left => exact Or.inl h
  | right => exact Or.inr (Or.inl h)
  | step _ ih => exact Or.inr (Or.inr (ih z.2.2 h))

theorem count_le (i : SideSlot a R S) (x : X) :
    (forestShapeLabels (forestShapeOf R).1).count x ≤ (forestShapeLabels S.sideShape).count x := by
  induction i with
  | left => simp only [sideShape,forestShapeLabels,shapeLabels,Multiset.count_add]; omega
  | right => simp only [sideShape,forestShapeLabels,shapeLabels,Multiset.count_add]; omega
  | step _ ih => simp only [sideShape,forestShapeLabels,shapeLabels,Multiset.count_add]; omega

theorem readSideName_eq (D : Trial) (i : SideSlot a R S) (z : SideOutcome D.N S) (x : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf R).1) (hc : (forestShapeLabels S.sideShape).count x ≤ 1) :
    readSideName D S z x = forestReadName (Configuration D.N) (forestShapeOf R).1 x (i.project D.N z) := by
  obtain ⟨σ,hσ⟩ := occursForest_exists x (forestShapeOf R).1 (i.project D.N z) hx
  exact (readName_of_occurs (.fork S.sideShape) z x hc (i.project_occurs D.N z x σ hσ)).trans
    (readName_of_occurs (.fork (forestShapeOf R).1) (i.project D.N z) x ((i.count_le x).trans hc) hσ).symm

end SideSlot

structure SidePairSlot {X : Type} (p q : Level) (S : Spine X) where
  forest : CompactForest X
  slot : SideSlot (min p q) forest S
  ordered : forest.forward (min p q)
  leftName : X
  rightName : X
  distinct : leftName ≠ rightName
  count : ∀ x ∈ ({leftName,rightName} : Finset X), (forestShapeLabels (forestShapeOf forest).1).count x = 1
  trim : forest.trimKeep (fun x => x ∈ ({leftName,rightName} : Finset X)) = delayedPairForest leftName rightName q ∨
    (min p q = q ∧ forest.trimKeep (fun x => x ∈ ({leftName,rightName} : Finset X)) = Spine.two leftName rightName)

namespace SidePairSlot

variable {X : Type} {p q : Level} {S : Spine X}

def charge (D : Trial) (s : SidePairSlot p q S) (w : ℝ) (z : SideOutcome D.N S) : ℝ :=
  let Y := s.slot.project D.N z
  let P := (forestShapeOf s.forest).1
  (overlap D.N (forestReadName (Configuration D.N) P s.leftName Y)
    (forestReadName (Configuration D.N) P s.rightName Y)-expectedSelfOverlap D q)/w

theorem charge_marginal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (s : SidePairSlot p q S) (w : ℝ) (k : ℕ) :
    (fun ω : Path.Point D => ∫ z, |s.charge D w z|^k ∂S.trialSideKernel D ω) =ᵐ[Path.law D]
      Sites.pairProjection D p q w k :=
  s.slot.pairProjection_read D hN hρ p q s.ordered s.leftName s.rightName s.distinct s.count s.trim w k

theorem charge_eq_names (D : Trial) (s : SidePairSlot p q S) (w : ℝ) (z : SideOutcome D.N S)
    (hc : (forestShapeLabels S.sideShape).Nodup) :
    s.charge D w z =
      (overlap D.N (readSideName D S z s.leftName) (readSideName D S z s.rightName)-expectedSelfOverlap D q)/w := by
  have hLeft := Multiset.count_pos.mp ((s.count s.leftName (by simp)).symm ▸ Nat.zero_lt_one)
  have hRight := Multiset.count_pos.mp ((s.count s.rightName (by simp)).symm ▸ Nat.zero_lt_one)
  unfold charge
  rw [s.slot.readSideName_eq D z s.leftName hLeft (Multiset.nodup_iff_count_le_one.mp hc _),
    s.slot.readSideName_eq D z s.rightName hRight (Multiset.nodup_iff_count_le_one.mp hc _)]

end SidePairSlot

end
end SKSharp.Heat.Spine
