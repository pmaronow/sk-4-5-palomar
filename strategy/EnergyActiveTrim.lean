module
public import EnergyActiveForest
public import EnergyPhysicalTrimNamed

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Energy
noncomputable section

variable {X : Type}

def activeNamedTest (D : Trial) (a i d c : X) (F : SpinPair D × SpinPair D → ℝ)
    (v : Assignment (Configuration D.N) ({a,i,d,c} : Finset X)) : ℝ :=
  F ((v ⟨a,by simp⟩,v ⟨i,by simp⟩),(v ⟨d,by simp⟩,v ⟨c,by simp⟩))

theorem trialActiveForest_named_read (D : Trial) (p : Level) (a i d c : X) (U : Option Level)
    (h : ∀ v ∈ ({a,i,d,c} : Finset X),
      (forestShapeLabels (forestShapeOf (activeForest a i d c U)).1).count v ≤ 1)
    (F : SpinPair D × SpinPair D → ℝ) (ω : Path.Point D) :
    trialNamedForestRead D p (activeForest a i d c U) {a,i,d,c} (activeNamedTest D a i d c F) ω =
      ∫ z, F z ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω)) := by
  let P := forestShapeOf (activeForest a i d c U)
  let _ := forestOutcomeSingleton (S := Configuration D.N) P.1
  let L := trialPathForest D p P.1 P.2 ω
  let read := readActiveForest D a i d c U
  have hr : Measurable read := measurable_of_finite _
  have hf : Measurable F := measurable_of_finite _
  have hMap : L.map read = (rawActiveArm D p U ω).prod
      ((Path.draw D p ω).prod (Path.draw D p ω)) :=
    trialPathForest_activeForest D p a i d c U ω
  rw [← hMap, integral_map hr.aemeasurable hf.aestronglyMeasurable]
  unfold trialNamedForestRead
  exact integral_congr_ae (.of_forall fun σ => congrArg F (readActiveForest_named D a i d c U σ h).symm)

theorem trialActiveRead_trim (D : Trial) (hρ : 0 < D.ρ) (p : Level) (a i d c : X) (U : Option Level)
    (P : CompactForest X) (hP : P.forward p)
    (hTrim : P.trimKeep (fun v => v ∈ ({a,i,d,c} : Finset X)) = activeForest a i d c U)
    (hMP : ∀ v ∈ ({a,i,d,c} : Finset X), (forestShapeLabels (forestShapeOf P).1).count v = 1)
    (F : SpinPair D × SpinPair D → ℝ) :
    trialNamedForestRead D p P {a,i,d,c} (activeNamedTest D a i d c F) =ᵐ[Path.law D] fun ω =>
      ∫ z, F z ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω)) := by
  let R := activeForest a i d c U
  have hTrim' : P.trimKeep (fun v => v ∈ ({a,i,d,c} : Finset X)) = R := hTrim
  have hMR (v : X) (hv : v ∈ ({a,i,d,c} : Finset X)) :
      (forestShapeLabels (forestShapeOf R).1).count v = 1 := by
    have hLabels (S : CompactForest X) :
        forestShapeLabels (forestShapeOf S).1 = CompactTree.forestLabels S := by
      rw [← labels_realizeForest _ (forestShapeOf S).2, realize_forestShapeOf]
    rw [hLabels, ← hTrim', CompactForest.trimKeep_labels]
    let keep : X → Prop := fun v => v ∈ ({a,i,d,c} : Finset X)
    refine (@Multiset.count_filter_of_pos X (Classical.decEq X) keep
      (fun v => Classical.propDecidable (keep v)) v (CompactTree.forestLabels P) hv).trans ?_
    rw [← hLabels]
    exact hMP v hv
  exact (trialNamedForest_trim D hρ p P R hP {a,i,d,c} (activeNamedTest D a i d c F) hTrim hMP hMR).trans
    (.of_forall (trialActiveForest_named_read D p a i d c U (fun v hv => (hMR v hv).le) F))

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ]

def selectedExteriorOverlap (D : Trial) (e : Configuration D.N) (g : ℝ) (z : SpinPair D × SpinPair D) : ℝ :=
  (QuantitativePaper.overlap D.N z.1.1 z.2.2-QuantitativePaper.overlap D.N z.2.1 z.2.2) *
    (QuantitativePaper.overlap D.N z.1.2 e-g)

theorem detachedPayoff_activeForest (D : Trial) (hρ : 0 < D.ρ) (p : Level) (a i d c : X) (U : Option Level)
    (P : CompactForest X) (hP : P.forward p)
    (hTrim : P.trimKeep (fun v => v ∈ ({a,i,d,c} : Finset X)) = activeForest a i d c U)
    (hMP : ∀ v ∈ ({a,i,d,c} : Finset X), (forestShapeLabels (forestShapeOf P).1).count v = 1)
    (K : Kernel (Sample D) Λ) (e : Λ → Configuration D.N) (H : Λ → ℝ) (g : ℝ) :
    (fun ω : Path.Point D => ∫ v, (H v-(∫ u, H u ∂K ω)) *
      trialNamedForestRead D p P {a,i,d,c} (activeNamedTest D a i d c (selectedExteriorOverlap D (e v) g)) ω ∂K ω) =ᵐ[Path.law D]
      detachedPayoff D p U K e H g := by
  have h (v : Λ) := trialActiveRead_trim D hρ p a i d c U P hP hTrim hMP
    (selectedExteriorOverlap D (e v) g)
  filter_upwards [ae_all_iff.mpr h] with ω hw
  unfold detachedPayoff
  apply integral_congr_ae (.of_forall fun v => ?_)
  exact congrArg (fun z : ℝ => (H v-(∫ u, H u ∂K ω))*z) (hw v)

end
end SKSharp.Energy
