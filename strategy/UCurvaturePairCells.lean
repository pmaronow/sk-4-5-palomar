module
public import UActualPairAxes

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def actualPairCurvatureAxis (D : Trial) (i : ℕ) (far : ℝ) (q : Level) : ℝ :=
  let I := scalarNearBand D i far
  (closure I).indicator (nearVariation D I) (varianceMap D q)

def actualCurvaturePairAxes (D : Trial) (i : ℕ) (far : ℝ) : Option (Fin 5) → Level → ℝ :=
  fun j => j.elim (actualPairCurvatureAxis D i far) (actualPairAxes D)

def actualCurvaturePairWidths (H W B : ℝ) : Option (Fin 5) → ℝ :=
  fun j => j.elim (B/4) (actualPairWidths H W)

def actualCurvaturePairRadii (Q far v C : ℝ) : Option (Fin 5) → ℝ :=
  fun j => j.elim (C*v) (actualPairRadii Q far v)

def actualCurvaturePairCount (Q far v C H W B : ℝ) : ℕ :=
  commonCellCount (actualCurvaturePairWidths H W B) (actualCurvaturePairRadii Q far v C)

def actualCurvaturePairCell (D : Trial) (i : ℕ) (S : Set Level) (Q far C H W B : ℝ)
    (a : Fin (actualCurvaturePairCount Q far (bandValue D.s i) C H W B)) : Set Level :=
  commonCell (actualCurvaturePairAxes D i far) (actualCurvaturePairWidths H W B) S a.val

private theorem commonCell_axisIndex_eq {I : Type*} [Fintype I] {f : I → Level → ℝ} {W : I → ℝ}
    {S : Set Level} (hW : ∀ a, 0 ≤ W a) (hF : ∀ a, MonotoneOn (f a) S) {i : ℕ} {q p : Level}
    (hq : q ∈ commonCell f W S i) (hp : p ∈ commonCell f W S i) (hqp : q ≤ p) (a : I) :
    cellIndex (W a) (f a q) = cellIndex (W a) (f a p) := by
  have he : commonCellKey f W q = commonCellKey f W p :=
    (mem_singleton_iff.mp hq.2).trans (mem_singleton_iff.mp hp.2).symm
  have h (b : I) : cellIndex (W b) (f b q) ≤ cellIndex (W b) (f b p) :=
    cellIndex_mono (hW b) (hF b hq.1 hp.1 hqp)
  exact (h a).antisymm (le_of_not_gt (fun ha => (ne_of_lt
    (Finset.sum_lt_sum (fun j _ => h j) ⟨a,Finset.mem_univ a,ha⟩)) he))

theorem actualPairCells_withCurvature {D : Trial} (hN : 2 ≤ D.N) (hρ : D.ρ ≤ 1/2)
    (clock : VarianceClockGeometry D) (i : ℕ) {Q far C H W B : ℝ}
    (hQ : 0 ≤ Q) (hFar : 0 ≤ far) (hC : 0 < C)
    (hH : 0 < H) (hW : 0 < W) (hB : 0 < B) (S : Set Level) (hS : MeasurableSet S)
    (hSub : S ⊆ hardNear D i far ∩ freeSupport D) (hPhys : ∀ q ∈ S, (q:ℝ) ≤ Q*bandValue D.s i)
    (hNear : ScalarNearBandOn D i far C) :
    let v := bandValue D.s i
    let m := actualCurvaturePairCount Q far v C H W B
    let L := actualCurvaturePairCell D i S Q far C H W B
    let I := scalarNearBand D i far
    (∀ a, MeasurableSet (L a)) ∧
    Pairwise (fun a b => Disjoint (L a) (L b)) ∧
    (⋃ a, L a) = S ∧
    (m:ℝ) ≤ 1+(Q+4*far+2)*v/H+Q*v/W+4*C*v/B ∧
    ∀ a (p q : Level), p ∈ L a → q ∈ L a → q ≤ p →
      |(p:ℝ)-(q:ℝ)| ≤ H ∧ |(p:ℝ)-(q:ℝ)| ≤ W ∧
      |expectedSelfOverlap D p-expectedSelfOverlap D q| ≤ H ∧
      |(varianceMap D p:ℝ)-(varianceMap D q:ℝ)| ≤ H ∧ |cdf D p-cdf D q| ≤ H ∧
      ∃ j : ℕ, varianceMap D q ∈ variationCell D I B j ∧ varianceMap D p ∈ variationCell D I B j := by
  intro v m L I
  let f := actualCurvaturePairAxes D i far
  let w := actualCurvaturePairWidths H W B
  let R := actualCurvaturePairRadii Q far v C
  have hv := Geometry.bandValue_pos D i
  obtain ⟨oldMono,oldPos,oldBound⟩ := actualPairAxisData hN hρ clock i S hSub hPhys
  obtain ⟨hc,hm,hIncr,_⟩ := curvatureCutsVariationThresholdMesh_of_deps D I C v hC hv hNear.1
  have hSc {p : Level} (hp : p ∈ S) : varianceMap D p ∈ I := ⟨p,(hSub hp).1,rfl⟩
  have he {p : Level} (hp : p ∈ S) : f none p = nearVariation D I (varianceMap D p) :=
    indicator_of_mem (subset_closure (hSc hp)) _
  have hf₀ : Measurable (f none) := by
    have h : Measurable ((closure I).indicator (nearVariation D I)) :=
      hc.measurable_piecewise continuous_const.continuousOn isClosed_closure.measurableSet
    exact h.comp clock.2.2.2.2.1.monotone.measurable
  have hF : ∀ j, Measurable (f j) := fun j => j.rec hf₀ (fun j => (oldMono j).measurable)
  have hMon (j : Option (Fin 5)) : MonotoneOn (f j) S := by
    cases j with
    | some j => exact (oldMono j).monotoneOn S
    | none =>
      intro p hp q hq hpq
      rw [he hp,he hq]
      exact hm (subset_closure (hSc hp)) (subset_closure (hSc hq)) (hNear.2.1.monotone hpq)
  have hPos (p : Level) (hp : p ∈ S) (j : Option (Fin 5)) : 0 ≤ f j p := by
    cases j with
    | some j => exact oldPos p hp j
    | none => rw [he hp]; exact ENNReal.toReal_nonneg
  have hBound (p : Level) (hp : p ∈ S) (j : Option (Fin 5)) : f j p ≤ R j := by
    cases j with
    | some j => exact oldBound p hp j
    | none =>
      rw [he hp]
      let x := varianceMap D p
      have hx : x ∈ I := hSc hp
      have hSubVar : {y : Level | sInf {z : ℝ | ∃ q ∈ I, (q:ℝ) = z} ≤ (y:ℝ) ∧ y ≤ x} ⊆ closure I := by
        intro y hy
        have hI : OrdConnected (closure I) :=
          isPreconnected_iff_ordConnected.mp (isPreconnected_iff_ordConnected.mpr ⟨hNear.1.2.1⟩).closure
        have hIN : I.Nonempty := ⟨x,hx⟩
        let lower : Level := sInf I
        have infIn : lower ∈ closure I := sInf_mem_closure hIN
        have hInf : (lower : ℝ) = sInf {z : ℝ | ∃ q ∈ I, (q:ℝ) = z} := by
          rw [Set.Icc.coe_sInf (by norm_num : (0:ℝ) ≤ 1) hIN]
          rfl
        have hLower : (lower : ℝ) ≤ (y:ℝ) := hInf.trans_le hy.1
        exact hI.out infIn (subset_closure hx) ⟨Subtype.mk_le_mk.mpr hLower,hy.2⟩
      have hV := ENNReal.toReal_mono hNear.1.2.2.2.2.1.ne (eVariationOn.mono _ hSubVar)
      exact hV.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hNear.1.2.2.2.2.2.1 x (subset_closure hx)))
  have hw (j : Option (Fin 5)) : 0 < w j := by
    cases j with
    | none => exact div_pos hB (by norm_num)
    | some j => fin_cases j <;> first | exact hH | exact hW
  have hR (j : Option (Fin 5)) : 0 ≤ R j := by
    cases j with
    | none => exact mul_nonneg hC.le hv.le
    | some j => fin_cases j <;> dsimp [R,actualCurvaturePairRadii,actualPairRadii] <;> positivity
  refine ⟨fun a => commonCell_measurable hF hS a.val,
    fun a b h => commonCell_disjoint f w S (fun e => h (Fin.ext e)),
    commonCell_cover (fun a => (hw a).le) hBound,?_ ,?_⟩
  · have h := commonCell_count (fun a => (hw a).le) hR
    change (m:ℝ) ≤ _ at h
    refine h.trans_eq ?_
    simp [R,w,actualCurvaturePairRadii,actualCurvaturePairWidths,actualPairRadii,actualPairWidths,
      Fintype.sum_option,Fin.sum_univ_succ]
    ring
  · intro a p q hp hq hpq
    have h := commonCell_span hw hMon hPos hq hp
    refine ⟨h (some 0),h (some 1),h (some 2),h (some 3),h (some 4),?_⟩
    have heq := commonCell_axisIndex_eq (fun j => (hw j).le) hMon hq hp hpq none
    have hqS : q ∈ S := hq.1
    have hpS : p ∈ S := hp.1
    rw [he hqS,he hpS] at heq
    change cellIndex (B/4) _ = cellIndex (B/4) _ at heq
    have hq' := mem_cellIndex_bin (div_pos hB (by norm_num : 0 < (4:ℝ)))
      (show 0 ≤ nearVariation D I (varianceMap D q) from ENNReal.toReal_nonneg)
    have hp' := mem_cellIndex_bin (div_pos hB (by norm_num : 0 < (4:ℝ)))
      (show 0 ≤ nearVariation D I (varianceMap D p) from ENNReal.toReal_nonneg)
    rw [← heq] at hp'
    let j := cellIndex (B/4) (nearVariation D I (varianceMap D q))
    refine ⟨j,⟨hSc hqS,hq'.1,?_⟩,⟨hSc hpS,hp'.1,?_⟩⟩
    · simpa only [Nat.cast_add,Nat.cast_one] using hq'.2
    · simpa only [Nat.cast_add,Nat.cast_one] using hp'.2

end
end SKSharp.UpperFlank
