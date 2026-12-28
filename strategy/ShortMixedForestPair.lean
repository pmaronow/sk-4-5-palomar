module
public import EnergyForestMarginal
public import KRetainedTieRun
public import HeatNativeSidePair

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

open SKSharp.Scalar SKSharp.Thermal

set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {n : ℕ}

def separatesPair (x y : X) : CompactForestShape X → Prop
  | .nil => True
  | .cons t ts => ¬(x ∈ shapeLabels t ∧ y ∈ shapeLabels t) ∧ separatesPair x y ts

theorem separatesPair_iff_realize (x y : X) (P : CompactForestShape X) (c : forestClocks P) :
    separatesPair x y P ↔ separatedAtFork x y (realizeForest P c) := by
  induction P using CompactForestShape.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact Iff.rfl
  | cons t ts _ ih =>
    rw [realizeForest,separatedAtFork,separatesPair,labels_realize,(ih c.2)]

private theorem readName_cons_left {S : Type} [Inhabited S]
    (T : CompactShape X) (P : CompactForestShape X) (σ : ForestOutcome S (.cons T P)) (x : X)
    (hx : (forestShapeLabels (.cons T P)).count x = 1) (hT : x ∈ shapeLabels T) :
    forestReadName S (.cons T P) x σ = readName T σ.1 x := by
  have hsum : (shapeLabels T).count x+(forestShapeLabels P).count x=1 := by
    simpa only [forestShapeLabels,Multiset.count_add] using hx
  have h₁ : (shapeLabels T).count x=1 := by have := Multiset.count_pos.mpr hT; omega
  obtain ⟨b,hb⟩ := occurs_exists x T σ.1 hT
  exact (readName_of_occurs (.fork (.cons T P)) σ x hx.le (.inl hb)).trans
    (readName_of_occurs T σ.1 x h₁.le hb).symm

private theorem readName_cons_right {S : Type} [Inhabited S]
    (T : CompactShape X) (P : CompactForestShape X) (σ : ForestOutcome S (.cons T P)) (x : X)
    (hx : (forestShapeLabels (.cons T P)).count x = 1) (hP : x ∈ forestShapeLabels P) :
    forestReadName S (.cons T P) x σ = forestReadName S P x σ.2 := by
  have hsum : (shapeLabels T).count x+(forestShapeLabels P).count x=1 := by
    simpa only [forestShapeLabels,Multiset.count_add] using hx
  have h₁ : (forestShapeLabels P).count x=1 := by have := Multiset.count_pos.mpr hP; omega
  obtain ⟨b,hb⟩ := occursForest_exists x P σ.2 hP
  exact (readName_of_occurs (.fork (.cons T P)) σ x hx.le (.inr hb)).trans
    (readName_of_occurs (.fork P) σ.2 x h₁.le hb).symm

theorem forestKernel_separated_pair_product (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (P : CompactForestShape X) (q : forestClocks P) (ho : forestClockOrdered a P q)
    (x y : X) (hSep : separatesPair x y P)
    (hx : (forestShapeLabels P).count x=1) (hy : (forestShapeLabels P).count y=1)
    (F G : Configuration n → ℝ) (v : AnisotropicObservationState n) :
    (∫ σ, F (forestReadName (Configuration n) P x σ)*G (forestReadName (Configuration n) P y σ)
        ∂forestKernel D μ a P q v) =
      (∫ σ, F σ ∂anisotropicObservationTerminalSpinKernel D μ a v) *
        (∫ σ, G σ ∂anisotropicObservationTerminalSpinKernel D μ a v) := by
  induction P using CompactForestShape.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [forestShapeLabels] at hx
  | cons T P _ ih =>
    change clockOrdered a T q.1 ∧ forestClockOrdered a P q.2 at ho
    change ¬(x ∈ shapeLabels T ∧ y ∈ shapeLabels T) ∧ separatesPair x y P at hSep
    let K := kernel D μ a T q.1
    let L := forestKernel D μ a P q.2
    let M := anisotropicObservationTerminalSpinKernel D μ a
    let _ := outcomeSingleton (S := Configuration n) T
    let _ := forestOutcomeSingleton (S := Configuration n) P
    let _ : IsMarkovKernel K := kernel_markov D μ a T q.1
    let _ : IsMarkovKernel L := forestKernel_markov D μ a P q.2
    let k (s : X) := fun σ : Outcome (Configuration n) T => readName T σ s
    let l (s : X) := forestReadName (Configuration n) P s
    have hMass (s : X) (hs : (forestShapeLabels (.cons T P)).count s=1) :
        (shapeLabels T).count s+(forestShapeLabels P).count s=1 := by
      simpa only [forestShapeLabels,Multiset.count_add] using hs
    have hK (s : X) (hs : (forestShapeLabels (.cons T P)).count s=1) (h : s∈shapeLabels T)
        (A : Configuration n → ℝ) :
        (∫ σ, A (k s σ) ∂K v) = ∫ z, A z ∂M v := by
      have hc := hMass s hs
      have hp := Multiset.count_pos.mpr h
      have he : (K v).map (k s) = M v := by
        rw [← Kernel.map_apply _ (measurable_of_finite _),kernel_readName D μ a T q.1 ho.1 s (by omega)]
      rw [← he,integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite A).aestronglyMeasurable]
    have hL (s : X) (hs : (forestShapeLabels (.cons T P)).count s=1) (h : s∉shapeLabels T)
        (A : Configuration n → ℝ) :
        (∫ σ, A (l s σ) ∂L v) = ∫ z, A z ∂M v := by
      have hc := hMass s hs
      have hr := Multiset.count_eq_zero_of_notMem h
      have he : (L v).map (l s) = M v := by
        rw [← Kernel.map_apply _ (measurable_of_finite _),forestKernel_readName D μ a P q.2 ho.2 s (by omega)]
      rw [← he,integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite A).aestronglyMeasurable]
    have hTail (s : X) (hs : (forestShapeLabels (.cons T P)).count s=1) (h : s∉shapeLabels T) :
        (forestShapeLabels P).count s=1 := by
      have hc := hMass s hs
      have hr := Multiset.count_eq_zero_of_notMem h
      omega
    have hRight (s : X) (hs : (forestShapeLabels (.cons T P)).count s=1) (h : s∉shapeLabels T)
        (σ : ForestOutcome (Configuration n) (.cons T P)) :
        forestReadName (Configuration n) (.cons T P) s σ = l s σ.2 :=
      readName_cons_right T P σ s hs (Multiset.count_pos.mp (by rw [hTail s hs h]; decide))
    have hProd (A : Outcome (Configuration n) T → ℝ) (B : ForestOutcome (Configuration n) P → ℝ) :
        (∫ σ, A σ.1*B σ.2 ∂(K ×ₖ L) v) = (∫ z, A z ∂K v)*(∫ z, B z ∂L v) := by
      rw [Kernel.prod_apply,integral_prod_mul]
    change ∫ σ, F (forestReadName (Configuration n) (.cons T P) x σ)*
      G (forestReadName (Configuration n) (.cons T P) y σ) ∂(K ×ₖ L) v = _
    by_cases hxt : x∈shapeLabels T
    · have hyt : y∉shapeLabels T := fun hy => hSep.1 ⟨hxt,hy⟩
      simp_rw [readName_cons_left T P _ x hx hxt,hRight y hy hyt]
      rw [hProd (fun σ => F (k x σ)) (fun σ => G (l y σ)),hK x hx hxt F,hL y hy hyt G]
    · by_cases hyt : y∈shapeLabels T
      · simp_rw [hRight x hx hxt,readName_cons_left T P _ y hy hyt]
        simp_rw [mul_comm (F _)]
        rw [hProd (fun σ => G (k y σ)) (fun σ => F (l x σ)),hK y hy hyt G,hL x hx hxt F,mul_comm]
      · simp_rw [hRight x hx hxt,hRight y hy hyt]
        have he := hProd (fun _ => 1) (fun σ => F (l x σ)*G (l y σ))
        have hRest := ih q.2 ho.2 hSep.2 (hTail x hx hxt) (hTail y hy hyt)
        simpa only [one_mul,integral_const,probReal_univ,smul_eq_mul,mul_one] using he.trans (by
          simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one,one_mul] using hRest)

theorem forestKernel_separated_pair_integral (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (P : CompactForestShape X) (q : forestClocks P) (ho : forestClockOrdered a P q)
    (x y : X) (hSep : separatesPair x y P)
    (hx : (forestShapeLabels P).count x=1) (hy : (forestShapeLabels P).count y=1)
    (F : Configuration n × Configuration n → ℝ) (v : AnisotropicObservationState n) :
    (∫ σ, F (forestReadName (Configuration n) P x σ,forestReadName (Configuration n) P y σ)
        ∂forestKernel D μ a P q v) =
      ∫ σ, F σ ∂(anisotropicObservationTerminalSpinKernel D μ a v).prod (anisotropicObservationTerminalSpinKernel D μ a v) := by
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ := forestKernel_markov D μ a P q
  let K := anisotropicObservationTerminalSpinKernel D μ a v
  let A (s z : Configuration n) : ℝ := if z=s then 1 else 0
  let L (σ : ForestOutcome (Configuration n) P) : Configuration n × Configuration n :=
    (forestReadName (Configuration n) P x σ,forestReadName (Configuration n) P y σ)
  let g (r : Configuration n × Configuration n) (s : Configuration n × Configuration n) :=
    F r*(A r.1 s.1*A r.2 s.2)
  have h (s : Configuration n × Configuration n) : F s = ∑ r, g r s := by
    rw [Finset.sum_eq_single s]
    · simp [g,A]
    · intro r _ hrs
      have hne : s.1 ≠ r.1 ∨ s.2 ≠ r.2 := by
        by_contra h
        push Not at h
        exact hrs (Prod.ext h.1 h.2).symm
      rcases hne with he|he <;> simp [g,A,he]
    · simp
  change (∫ σ, F (L σ) ∂forestKernel D μ a P q v) = ∫ σ,F σ ∂K.prod K
  calc
    _ = ∑ r, ∫ σ, g r (L σ) ∂forestKernel D μ a P q v := by
      simp_rw [h]
      exact integral_finsetSum _ (fun _ _ => Integrable.of_finite)
    _ = ∑ r, ∫ σ, g r σ ∂K.prod K := by
      apply Finset.sum_congr rfl
      intro r _
      unfold g
      rw [integral_const_mul,integral_const_mul,integral_prod_mul]
      exact congrArg (F r * ·) (forestKernel_separated_pair_product D μ a P q ho x y hSep hx hy
        (A r.1) (A r.2) v)
    _ = _ := by
      rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact integral_congr_ae (.of_forall fun σ => (h σ).symm)

end
end SKSharp.Heat.CompactShape
