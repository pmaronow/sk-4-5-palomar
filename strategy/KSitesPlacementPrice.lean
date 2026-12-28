module
public import WeakClock
public import KPlacementRectangleWeight
public import KNamedScalarCumulantMove

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames Cavity SKSharp.Scalar SKSharp.Moving Placement

variable {O : Type} [Fintype O] {n : ℕ}

theorem scalarFactor_symbolicSlot_change (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (a b : O) (hab : a≠b) (A : Labels) (T : CompactTree (Name O))
    (σ : Times) (u : ClockLevel) (hU : T.windowForks {u}=u ::ₘ 0) (hL : T.labels=(active A).val)
    (l r : Level) (hlr : l≤r)
    (hOrder : ∀ q∈Icc l r, Deletion.Ordered 0 (T.retimeClocks (Function.update σ u q)))
    (L : StieltjesFunction Level) (B : ℝ) (hB : 0≤B)
    (hφL : ∀ x y : Level, x≤y → |(Q.levelClock y:ℝ)-Q.levelClock x|≤B*(L y-L x)) :
    let C := cumulantMoveCap A.card*(scalarMovingSlopeCap (Real.sqrt Q.scalarRate) T.size T.size*B)
    Change L (max (cumulantBound A) C) (fun q =>
      scalarFactor Q μ (pair a b) A (T.retimeClocks (Function.update σ u (clampLevel l r q)))) := by
  intro C
  let G := cumulantBound A
  let C₀ := cumulantMoveCap A.card
  let C₁ := scalarMovingSlopeCap (Real.sqrt Q.scalarRate) T.size T.size
  have h₀ := cumulantMoveCap_nonneg A.card
  have h₁ := scalarMovingSlopeCap_nonneg (Real.sqrt Q.scalarRate) T.size T.size
  have hG : 0≤G := by unfold G cumulantBound; positivity
  refine ⟨hG.trans (le_max_left _ _),fun q => ?_,fun x y hxy => ?_⟩
  · exact (abs_scalarFactor Q μ (pair a b) (fun z => (pair_abs a b z).le) A _).trans (le_max_left _ _)
  · let p := clampLevel l r x
    let q := clampLevel l r y
    have hpq : p≤q := clampLevel_mono l r hxy
    have h := scalarFactor_symbolicSlot_lipschitz Q μ a b hab A T σ u p q hU hL
      (hOrder p (clampLevel_mem hlr x)) (hOrder q (clampLevel_mem hlr y))
    refine h.trans ?_
    have hφ := (hφL p q hpq).trans (mul_le_mul_of_nonneg_left (clampLevel_inc_le L l r x y hxy) hB)
    have hR := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ h₁) h₀
    exact (hR.trans_eq (by dsimp only [C,C₀,C₁]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr (L.mono hxy)))

theorem scalarFactor_trialSymbolicSlot_change (D : Trial) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (a b : O) (hab : a≠b) (A : Labels) (T : CompactTree (Name O))
    (σ : Times) (u : ClockLevel) (hU : T.windowForks {u}=u ::ₘ 0) (hL : T.labels=(active A).val)
    (l r : Level) (hlr : l≤r)
    (hOrder : ∀ q∈Icc l r, Deletion.Ordered 0 (T.retimeClocks (Function.update σ u q))) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let h := CompactRow.trialVarianceClock_properties D clock
    let L := placementVariationClock D mass.2.2.2.1 h.1 h.2.1.monotone
    let C := cumulantMoveCap A.card*(scalarMovingSlopeCap (Real.sqrt Q.scalarRate) T.size T.size*3)
    Change L (max (cumulantBound A) C) (fun q =>
      scalarFactor Q D.profile.val (pair a b) A (T.retimeClocks (Function.update σ u (clampLevel l r q)))) := by
  intro Q h L C
  exact scalarFactor_symbolicSlot_change Q D.profile.val a b hab A T σ u hU hL l r hlr hOrder L 3 (by norm_num)
    (fun x y hxy => by
      rw [show Q.levelClock=varianceMap D from CompactRow.ofTrial_levelClock D hn hρ clock]
      exact varianceMap_le_placementVariationClock D mass.2.2.2.1 h.1 h.2.1.monotone hxy)

end
end SKSharp.Heat.Sites

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Moving

theorem draws_mul_rectangle (D : Trial) (hφc : Continuous (varianceMap D))
    (hφ : StrictMono (varianceMap D)) (mass : VarianceClockMassTransport D)
    (σ : Times) (u v : ClockLevel) (l r c d : Level) (draws : List Draw)
    (K : Level → Level → ℝ) (B : ℝ)
    (hK : Rectangle (placementVariationClock D mass.2.2.2.1 hφc hφ.monotone)
      (placementVariationClock D mass.2.2.2.1 hφc hφ.monotone) B K) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let L := placementVariationClock D mass.2.2.2.1 hφc hφ.monotone
    Rectangle L L (4*((4:ℝ)^draws.length*(draws.map Draw.coefficientCap).prod)*B) (fun x y =>
      (draws.map (fun P => P.coeff w
        (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y)))).prod*K x y) :=
  (draws_coeff_rectangle D hφc hφ mass σ u v l r c d draws).mul hK

end
end SKSharp.Heat.Placement
