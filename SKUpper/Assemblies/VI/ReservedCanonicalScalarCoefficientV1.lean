module
public import SKUpper.Assemblies.VI.ReservedCanonicalScalarVariationClosedV1
public import SKUpper.Assemblies.VI.ReservedSelectedOnStemStratumV1
public import SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped ENNReal BigOperators Classical

namespace SKUpper.Route

open Marked.NativeSchedule

theorem scalarCumulant_variation_of_blocks36 {I : Type*} [LinearOrder I] (cell : Set I)
    (m : Finset (Fin 3) → I → ℝ) (bm : ∀ B q, q ∈ cell → |m B q| ≤ 1)
    (vm : ∀ B, eVariationOn (m B) cell ≤ 36) :
    let κ := fun q => m {0,1,2} q - m {0} q * m {1,2} q - m {1} q * m {0,2} q -
      m {2} q * m {0,1} q + 2 * m {0} q * m {1} q * m {2} q
    (∀ q ∈ cell, |κ q| ≤ 6) ∧ eVariationOn κ cell ≤ 468 := by
  intro κ
  let f := fun q => m {0,1,2} q
  let c₀ := fun q => m {0} q * m {1,2} q
  let c₁ := fun q => m {1} q * m {0,2} q
  let c₂ := fun q => m {2} q * m {0,1} q
  let t := fun q => m {0} q * m {1} q * m {2} q
  have cB {A B : Finset (Fin 3)} (q) (hq : q ∈ cell) : |m A q * m B q| ≤ 1 :=
    abs_mul_unit (bm A q hq) (bm B q hq)
  have tB (q) (hq : q ∈ cell) : |t q| ≤ 1 := abs_mul_unit (cB q hq) (bm _ q hq)
  have cV (A B : Finset (Fin 3)) : eVariationOn (fun q => m A q * m B q) cell ≤ 72 := by
    refine (eVariationOn_mul_unit_bound cell (bm A) (bm B)).trans ((add_le_add (vm A) (vm B)).trans ?_)
    norm_num
  have tV : eVariationOn t cell ≤ 108 := by
    refine (eVariationOn_mul_unit_bound cell cB (bm {2})).trans ((add_le_add (cV {0} {1}) (vm {2})).trans ?_)
    norm_num
  have stV : eVariationOn (fun q => (2 : ℝ) * t q) cell ≤ 216 := by
    have bT (q : I) (hq : q ∈ cell) : ‖t q‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (tB q hq)
    have h := eVariationOn_fun_mul_le (s := cell) (f := fun _ => (2 : ℝ)) (g := t)
      (C := 2) (fun _ _ => by norm_num [Real.enorm_eq_ofReal_abs]) bT
    refine h.trans ?_
    have hconst : eVariationOn (fun _ : I => (2 : ℝ)) cell = 0 := by simp [eVariationOn]
    simp only [hconst, mul_zero, add_zero]
    exact (mul_le_mul' (le_refl (2 : ℝ≥0∞)) tV).trans (by norm_num)
  have eq : κ = fun q => f q - c₀ q - c₁ q - c₂ q + 2 * t q := by
    funext q
    dsimp [κ, f, c₀, c₁, c₂, t]
    ring
  rw [eq]
  constructor
  · intro q hq
    have ht : |2 * t q| ≤ 2 := by simpa using mul_le_mul_of_nonneg_left (tB q hq) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [abs_add_le (f q - c₀ q - c₁ q - c₂ q) (2 * t q),
      abs_sub (f q - c₀ q - c₁ q) (c₂ q), abs_sub (f q - c₀ q) (c₁ q),
      abs_sub (f q) (c₀ q), bm {0,1,2} q hq,
      (show |c₀ q| ≤ 1 from cB q hq), (show |c₁ q| ≤ 1 from cB q hq),
      (show |c₂ q| ≤ 1 from cB q hq), ht]
  · have h₀ := eVariationOn_sub_bound cell f c₀
    have h₁ := eVariationOn_sub_bound cell (fun q => f q - c₀ q) c₁
    have h₂ := eVariationOn_sub_bound cell (fun q => f q - c₀ q - c₁ q) c₂
    have h₃ := eVariationOn_add_bound cell (fun q => f q - c₀ q - c₁ q - c₂ q) (fun q => 2 * t q)
    refine h₃.trans ?_
    grw [h₂, h₁, h₀, show eVariationOn f cell ≤ 36 from vm _,
      show eVariationOn c₀ cell ≤ 72 from cV _ _, show eVariationOn c₁ cell ≤ 72 from cV _ _,
      show eVariationOn c₂ cell ≤ 72 from cV _ _, stV]
    norm_num

theorem canonicalShapePoint_scalarCumulant_bounds
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (block : ScalarConnectedBlockVariation D 0 1)
    {F : HistoryFamily I 4} (J : RowIndex choices F) (g : AllGeometry choices)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied) :
    let M := fun t => scheduledRowMovesV1 (J.row g) (shapePoint x a b (w t))
    (∀ t ∈ s, |scalarSourceCumulant D (M t).reservedSummand 0 1| ≤ 6) ∧
      eVariationOn (fun t => scalarSourceCumulant D (M t).reservedSummand 0 1) s ≤ 468 := by
  intro M
  have hMoment (B : Finset (Fin 3)) (t : ℝ) (_ : t ∈ s) :
      |scalarPairMoment D (M t).reservedSummand 0 1 B| ≤ 1 := by
    let Y := (M t).reservedSummand
    let G := Y.history.original
    have zero := clock.2.2.2.2.2.1
    have one := clock.2.2.2.2.2.2.1
    have prob : IsProbabilityMeasure
        (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) :=
      (rows 1 _ (responseScalarRow_admissibleV5 D clock mass)).2.2.2.2.2.2.2
        G.depth _ G.tree (by simp [G.schedule.2.1,one])
        (clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1) (by simp [G.schedule.2.2,zero])
    exact reservedScalarMoment_le_one Y 0 1 B prob
  have hV (B : Finset (Fin 3)) :
      eVariationOn (fun t => scalarPairMoment D (M t).reservedSummand 0 1 B) s ≤ 36 := by
    have h := canonicalShapePoint_scalarPairMoment_variation rows clock mass 1 le_rfl block
      J g x a b s w hw domain 0 1 B
      (fun t => scalarPairMoment D (M t).reservedSummand 0 1 B) (fun _ _ => rfl)
    simpa using h
  exact scalarCumulant_variation_of_blocks36 s (fun B t => scalarPairMoment D (M t).reservedSummand 0 1 B)
    hMoment hV

theorem canonicalShapePoint_zeroExtendedCoefficient_bounds
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (block : ScalarConnectedBlockVariation D 0 1)
    {F : HistoryFamily I 4} (J : RowIndex choices F) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (z : Level × Level) (weight : |responseWeight D z| ≤ 2)
    (x : I) (s : Set ℝ) (ordered : s.OrdConnected) (w : ℝ → Fin key.rankCount → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x key.first key.second (w r) ∈ J.occupied) :
    let M := fun t => scheduledRowMovesV1 (J.row g) (shapePoint x key.first key.second (w t))
    let f := s.indicator (fun t => key.outside D z (M t) * (M t).coefficient)
    let A := 144 * D.β^4
    (∀ t, |f t| ≤ A*6) ∧ eVariationOn f univ ≤ ENNReal.ofReal (486*A) := by
  intro M f A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let c := (if key.tied then (1 : ℝ) else -1) * responseWeight D z * sourcePrefactor D true
  let k := fun t => c * (M t).coefficient
  let κ := fun t => scalarSourceCumulant D (M t).reservedSummand 0 1
  have hMono : CdfMonomialOn D s k 4 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := canonicalShapePoint_rankCoordinates_on x key.first key.second s w hw
    have h : CdfMonomialOn D s (fun t => (M t).coefficient) 4 :=
      canonicalScheduledRow_weight_monomial_on g J x
        (fun t => (shapePoint x key.first key.second (w t)).1.2)
        (fun t => (shapePoint x key.first key.second (w t)).2) s domain h₁ h₂ h₃
    exact (CdfMonomialOn.const (D := D) (s := s) c).mul h
  have hK (t : ℝ) (_ : t ∈ s) : |k t| ≤ A := by
    have hc : |c| ≤ D.β^4/4 := by
      have hsign : |(if key.tied then (1:ℝ) else -1)| = 1 := by cases key.tied <;> norm_num
      have hPref := reservedPrefactorBound D
      simp only [c,abs_mul,hsign,one_mul,abs_of_nonneg hPref.1]
      calc
        _ ≤ 2 * (D.β^4/8) := mul_le_mul weight hPref.2 hPref.1 (by norm_num)
        _ = _ := by ring
    rw [show |k t| = |c| * |(M t).coefficient| from abs_mul _ _]
    exact (mul_le_mul hc (reservedSourceWeightBound (M t)) (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [A]; ring)
  have hV := eVariation_monomial_bound hMono hK
  obtain ⟨hScalar,hScalarVar⟩ := canonicalShapePoint_scalarCumulant_bounds rows clock mass block J g
    x key.first key.second s w hw domain
  have hAmp (t : ℝ) (ht : t ∈ s) : |k t * κ t| ≤ A*6 := by
    rw [abs_mul]
    exact mul_le_mul (hK t ht) (hScalar t ht) (abs_nonneg _) hA
  have hProd : eVariationOn (fun t => k t * κ t) s ≤ ENNReal.ofReal (474*A) := by
    have hn₁ (t : ℝ) (ht : t ∈ s) : ‖k t‖ₑ ≤ ENNReal.ofReal A := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hK t ht)
    have hn₂ (t : ℝ) (ht : t ∈ s) : ‖κ t‖ₑ ≤ 6 := by
      rw [Real.enorm_eq_ofReal_abs, ← (show ENNReal.ofReal (6:ℝ) = 6 by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hScalar t ht)
    refine (eVariationOn_fun_mul_le hn₁ hn₂).trans ?_
    calc
      _ ≤ ENNReal.ofReal A * 468 + 6 * ENNReal.ofReal A := by gcongr
      _ = _ := by
        rw [show (474:ℝ)*A = A*468+6*A by ring,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
        norm_num
  have hf : f = s.indicator (fun w => k w * κ w) := by
    change s.indicator _ = _
    congr 1
    funext t
    rw [ReservedSourceKeyV2.outside]
    dsimp only [k, κ, c, M]
    ring
  rw [hf]
  have h := singleForkOrderedCell_indicator_variation ordered _ (by positivity : 0 ≤ A*6)
    (by positivity : 0 ≤ 474*A) hAmp hProd
  exact ⟨h.1,h.2.trans_eq (congrArg ENNReal.ofReal (by ring))⟩

end SKUpper.Route
