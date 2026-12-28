module
public import EnergyDetachedBound
public import SpineThermal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

namespace SKSharp.Energy
noncomputable section

variable {X : Type}

def activeBranch (a i : X) : Option Level → CompactTree X
  | none => .leaf (a ::ₘ i ::ₘ 0)
  | some u => .fork u (Spine.two a i)

def activeForest (a i d c : X) (U : Option Level) : CompactForest X :=
  .cons (activeBranch a i U) (Spine.two d c)

def readActiveBranch (D : Trial) (a i : X) : (U : Option Level) →
    Outcome (Configuration D.N) (shapeOf (activeBranch a i U)).1 → SpinPair D
  | none, σ => (σ,σ)
  | some _, σ => (σ.1,σ.2.1)

def readActiveForest (D : Trial) (a i d c : X) (U : Option Level) :
    ForestOutcome (Configuration D.N) (forestShapeOf (activeForest a i d c U)).1 →
      SpinPair D × SpinPair D :=
  fun σ => (readActiveBranch D a i U σ.1,(σ.2.1,σ.2.2.1))

theorem trialTreeKernel_activeBranch (D : Trial) (p : Level) (a i : X) (U : Option Level) :
    (trialTreeKernel D p (shapeOf (activeBranch a i U)).1 (shapeOf (activeBranch a i U)).2).map
      (readActiveBranch D a i U) = rawActiveArmState D p U := by
  cases U with
  | none => rfl
  | some u =>
    let K := rawTerminalState D u
    let E := Kernel.const (VectorState D.N) (Measure.dirac ())
    let J := vectorTrialTransition D p u
    let _ : IsMarkovKernel K := inferInstance
    let _ : IsMarkovKernel E := inferInstance
    change (((K ×ₖ (K ×ₖ E)) ∘ₖ J).map
      (fun σ : Configuration D.N × Configuration D.N × Unit => (σ.1,σ.2.1))) = (K ×ₖ K) ∘ₖ J
    rw [Kernel.map_comp]
    have he : (K ×ₖ (K ×ₖ E)).map
        (fun σ : Configuration D.N × Configuration D.N × Unit => (σ.1,σ.2.1)) = K ×ₖ K := by
      change (K ×ₖ (K ×ₖ E)).map (Prod.map id Prod.fst) = _
      rw [← Kernel.map_prod_map K (K ×ₖ E) measurable_id measurable_fst,
        Kernel.map_id, ← Kernel.fst_eq, Kernel.fst_prod]
    rw [he]

private theorem trialForestKernel_two (D : Trial) (p : Level) (d c : X) :
    (trialForestKernel D p (forestShapeOf (Spine.two d c)).1 (forestShapeOf (Spine.two d c)).2).map
      (fun σ => (σ.1,σ.2.1)) = rawTerminalState D p ×ₖ rawTerminalState D p := by
  let K := rawTerminalState D p
  let E := Kernel.const (VectorState D.N) (Measure.dirac ())
  let _ : IsMarkovKernel K := inferInstance
  let _ : IsMarkovKernel E := inferInstance
  change (K ×ₖ (K ×ₖ E)).map (Prod.map id Prod.fst) = K ×ₖ K
  rw [← Kernel.map_prod_map K (K ×ₖ E) measurable_id measurable_fst,
    Kernel.map_id, ← Kernel.fst_eq, Kernel.fst_prod]

theorem trialForestKernel_activeForest (D : Trial) (p : Level) (a i d c : X) (U : Option Level) :
    (trialForestKernel D p (forestShapeOf (activeForest a i d c U)).1
      (forestShapeOf (activeForest a i d c U)).2).map (readActiveForest D a i d c U) =
      rawActiveArmState D p U ×ₖ (rawTerminalState D p ×ₖ rawTerminalState D p) := by
  let T := activeBranch a i U
  let P := Spine.two d c
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf T).1
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let L := trialTreeKernel D p (shapeOf T).1 (shapeOf T).2
  let R := trialForestKernel D p (forestShapeOf P).1 (forestShapeOf P).2
  let _ : IsMarkovKernel L := trialTreeKernel_markov D p _ _
  let _ : IsMarkovKernel R := trialForestKernel_markov D p _ _
  change (L ×ₖ R).map (Prod.map (readActiveBranch D a i U) (fun σ => (σ.1,σ.2.1))) = _
  rw [← Kernel.map_prod_map L R (measurable_of_finite _) (measurable_of_finite _)]
  change ((trialTreeKernel D p (shapeOf T).1 (shapeOf T).2).map (readActiveBranch D a i U)) ×ₖ
    (trialForestKernel D p (forestShapeOf P).1 (forestShapeOf P).2).map (fun σ => (σ.1,σ.2.1)) = _
  rw [trialTreeKernel_activeBranch D p a i U, trialForestKernel_two D p d c]
  rfl

theorem trialPathForest_activeForest (D : Trial) (p : Level) (a i d c : X) (U : Option Level)
    (ω : Path.Point D) :
    let P := forestShapeOf (activeForest a i d c U)
    (trialPathForest D p P.1 P.2 ω).map (readActiveForest D a i d c U) =
      (rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω)) := by
  let P := forestShapeOf (activeForest a i d c U)
  let _ := forestOutcomeSingleton (S := Configuration D.N) P.1
  let Xp := vectorTrialObservation D p (show Sample D from ω).1
  have hm : Measurable (readActiveForest D a i d c U) := measurable_of_finite _
  let _ : IsMarkovKernel (rawActiveArmState D p U) := by
    cases U with
    | none => exact Kernel.IsMarkovKernel.map _ (measurable_id.prodMk measurable_id)
    | some u =>
      let _ : IsMarkovKernel (vectorTrialTransition D p u) :=
        FourPapersCommon.isMarkovKernel_independentNoiseKernel _ _
          (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) p u)
      unfold rawActiveArmState
      infer_instance
  change (trialForestKernel D p P.1 P.2 Xp).map (readActiveForest D a i d c U) =
    (rawActiveArmState D p U Xp).prod ((rawTerminalState D p Xp).prod (rawTerminalState D p Xp))
  rw [← Kernel.map_apply _ hm, trialForestKernel_activeForest D p a i d c U,
    Kernel.prod_apply, Kernel.prod_apply]

private theorem activeBranch_names (D : Trial) (a i : X) (U : Option Level)
    (σ : Outcome (Configuration D.N) (shapeOf (activeBranch a i U)).1) :
    occurs a (readActiveBranch D a i U σ).1 (shapeOf (activeBranch a i U)).1 σ ∧
      occurs i (readActiveBranch D a i U σ).2 (shapeOf (activeBranch a i U)).1 σ := by
  cases U
  · exact ⟨⟨by simp,rfl⟩,⟨by simp,rfl⟩⟩
  · exact ⟨.inl ⟨by simp,rfl⟩,.inr (.inl ⟨by simp,rfl⟩)⟩

theorem readActiveForest_named (D : Trial) (a i d c : X) (U : Option Level)
    (σ : ForestOutcome (Configuration D.N) (forestShapeOf (activeForest a i d c U)).1)
    (h : ∀ v ∈ ({a,i,d,c} : Finset X), (forestShapeLabels (forestShapeOf (activeForest a i d c U)).1).count v ≤ 1) :
    let S := CompactShape.fork (forestShapeOf (activeForest a i d c U)).1
    readActiveForest D a i d c U σ = ((readName S σ a,readName S σ i),(readName S σ d,readName S σ c)) := by
  let S := CompactShape.fork (forestShapeOf (activeForest a i d c U)).1
  have hA := activeBranch_names D a i U σ.1
  have ha := readName_of_occurs S σ a (h a (by simp)) (.inl hA.1)
  have hi := readName_of_occurs S σ i (h i (by simp)) (.inl hA.2)
  have hd := readName_of_occurs S σ d (h d (by simp)) (.inr (.inl ⟨by simp,rfl⟩))
  have hc := readName_of_occurs S σ c (h c (by simp)) (.inr (.inr (.inl ⟨by simp,rfl⟩)))
  change (readActiveBranch D a i U σ.1,(σ.2.1,σ.2.2.1)) = _
  rw [ha,hi,hd,hc]
  rfl

end
end SKSharp.Energy
