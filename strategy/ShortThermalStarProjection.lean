module
public import ShortThermalNamedStar
public import ShortThermalNamedLaw

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X Y : Type}

mutual
  theorem shapeLabels_decorate (e : X → Multiset Y) (T : CompactShape X) :
      shapeLabels (decorateShape e T) = (shapeLabels T).bind e := by
    cases T with
    | leaf A => rfl
    | fork ts => exact forestShapeLabels_decorate e ts
  theorem forestShapeLabels_decorate (e : X → Multiset Y) (ts : CompactForestShape X) :
      forestShapeLabels (decorateForestShape e ts) = (forestShapeLabels ts).bind e := by
    cases ts with
    | nil => rfl
    | cons T ts =>
      simp only [decorateForestShape,forestShapeLabels,Multiset.add_bind,shapeLabels_decorate,forestShapeLabels_decorate]
end

end
end SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

def starSource (a b : Fin 5) : Fin 6 → StarName := ![(0,false),(1,false),(2,false),(3,false),(a,true),(b,true)]

def starSelected (a b : Fin 5) (k : StarName) : Multiset (Fin 6) :=
  ((Finset.univ : Finset (Fin 6)).val.filter (fun i => starSource a b i = k))

theorem mem_starSelected (a b : Fin 5) (k : StarName) (i : Fin 6) :
    i ∈ starSelected a b k ↔ starSource a b i = k := by
  simp [starSelected]

theorem starSelected_count (a b : Fin 5) (k : StarName) (i : Fin 6) :
    (starSelected a b k).count i = if starSource a b i = k then 1 else 0 := by
  by_cases he : starSource a b i = k
  · rw [starSelected,Multiset.count_filter_of_pos (p := fun j : Fin 6 => starSource a b j = k) he,ite_eq_left he]
    exact Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin 6)).nodup (Finset.mem_univ i)
  · rw [starSelected,Multiset.count_filter_of_neg (p := fun j : Fin 6 => starSource a b j = k) he,ite_eq_right he]

def selectedStarShape (U : Fin 5 → Option Level) (a b : Fin 5) : CompactShape (Fin 6) :=
  decorateShape (starSelected a b) (starShape U)

def selectedStarClocks (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) :
    clocks (selectedStarShape U a b) :=
  decorateClocks (starSelected a b) (starShape U) (starClocks p U)

theorem selectedStar_count (U : Fin 5 → Option Level) (a b : Fin 5) (i : Fin 6) :
    (shapeLabels (selectedStarShape U a b)).count i = 1 := by
  unfold selectedStarShape
  rw [shapeLabels_decorate,Multiset.count_bind]
  simp only [starSelected_count]
  let A := shapeLabels (starShape U)
  let x := starSource a b i
  have he (M : Multiset StarName) :
      (M.map (fun k => if x = k then (1:ℕ) else 0)).sum = M.count x := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons k M ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons]
      by_cases hk : x = k <;> simp [hk,add_comm]
  change (A.map (fun k => if x = k then (1:ℕ) else 0)).sum = 1
  exact (he A).trans (starShape_count U x.1 x.2)

theorem selectedStar_read {n : ℕ} (U : Fin 5 → Option Level) (a b : Fin 5)
    (σ : Outcome (Configuration n) (starShape U)) (i : Fin 6) :
    readName (selectedStarShape U a b)
      ((decorateOutcome (S := Configuration n) (starSelected a b) (starShape U)) σ) i =
      readName (starShape U) σ (starSource a b i) := by
  let x := starSource a b i
  have hx : x ∈ shapeLabels (starShape U) := Multiset.count_pos.mp (by rw [starShape_count U x.1 x.2]; decide)
  have hc : (shapeLabels (starShape U)).count x ≤ 1 := (starShape_count U x.1 x.2).le
  have hi : (shapeLabels (selectedStarShape U a b)).count i ≤ 1 := (selectedStar_count U a b i).le
  exact readName_decorate (starSelected a b) x i ((mem_starSelected a b x i).mpr rfl)
    (starShape U) σ hx (by convert hc using 2) (by convert hi using 2; rfl)

theorem selectedStar_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) (hab : a ≠ b) :
    (∫ σ, namedOverlapTest (0:Fin 6) 2 3 4 5 (expectedSelfOverlap D q) (selectedStarShape U a b) σ ∂
      spinLaw (trialCompleted D ht) D.profile.val D.s (selectedStarShape U a b) (selectedStarClocks q U a b)) =
      ∫ z, starPhysicalResponse D q U a b z ∂physicalLaw D := by
  let t := selectedStarShape U a b
  let f := namedOverlapTest (n := D.N) (0:Fin 6) 2 3 4 5 (expectedSelfOverlap D q) t
  let _ := outcomeSingleton (S := Configuration D.N) t
  have hf : Measurable f := measurable_of_finite _
  change (∫ σ, f σ ∂spinLaw (trialCompleted D ht) D.profile.val D.s
    (decorateShape (starSelected a b) (starShape U)) (decorateClocks (starSelected a b) (starShape U) (starClocks q U))) = _
  rw [← spinLaw_decorateShape (trialCompleted D ht) D.profile.val D.s (starSelected a b) (starShape U) (starClocks q U),
    integral_map (decorateOutcome (S := Configuration D.N) (starSelected a b) (starShape U)).measurable.aemeasurable hf.aestronglyMeasurable]
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (starNamed_sharedLeaf_payoff D hN ht q U hU a b hab)
  change namedOverlapTest (0:Fin 6) 2 3 4 5 (expectedSelfOverlap D q) (selectedStarShape U a b) _ = _
  simp only [namedOverlapTest,selectedStar_read]
  rfl

end
end SKSharp.Thermal
