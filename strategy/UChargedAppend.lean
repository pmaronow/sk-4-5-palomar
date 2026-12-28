module
public import SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal BigOperators Classical

namespace SKSharp
noncomputable section

open private rank_vertex_fiber_mass outgoing_excess_le_arity keep_vertex_level
  singleForkVertexWeightV4_integral singleForkVertexWeightV4_nonneg
  singleForkAddressOccurrencesV4_nonneg singleForkAddressOccurrencesV4_mul
  within_move_abs_le_with_address_weight within_move_integral_mask
  from SKUpper.Assemblies.III.SingleForkRawParityV4

private theorem updated_vertex_fiber_bound (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {r : ℝ} {q : Level} (hRank : cdf D q ≤ 4*r) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (i : Fin (B.after.vertices + 1))
    (hi : B.after.skeleton.level i = q) :
    (addressRankMeasure D B.after.skeleton).real {a | choiceAddress D B.after.skeleton a = (i, q)} ≤
      4 * r * ((k : ℝ) + 1) := by
  rw [← hi, rank_vertex_fiber_mass D B.after.skeleton clock mass, hi]
  have hdegree := outgoing_excess_le_arity B.after.skeleton i
  have hsize : (B.arity : ℝ) ≤ (k : ℝ) + 2 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds B).2
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  calc
    _ ≤ ((k : ℝ) + 1) * cdf D q := mul_le_mul_of_nonneg_right
      (by linarith) (Paper.parisiCDF_nonneg _ _)
    _ ≤ _ := by
      rw [mul_comm _ ((k : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left hRank hk

theorem chargedTwoAppend_le (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {r : ℝ} (hr : 0 ≤ r)
    {q : Level} (hRank : cdf D q ≤ 4*r) (A : ConnectedAppends D 2)
    (i : Fin (A.base.vertices + 1)) (hi : A.base.skeleton.level i = q)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (M V : ℝ) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hF : ∀ u v, singleForkLegalMoveV4 D A.base u → singleForkLegalMoveV4 D (u.apply A.first).after v →
      let B := u.apply A.first
      |F u v| ≤ M + V * (singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u +
        singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v)) :
    |A.integral F| ≤ 1533 * M + 7456 * V * r := by
  let w := singleForkVertexWeightV4 D A.base.skeleton i
  let projected (u : A.FirstChoice) := withinMoveIntegral (D := D) (u.apply A.first).after (F u)
  let G := 73 * M + 216 * V * r
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hInner (u : A.FirstChoice) (hu : singleForkLegalMoveV4 D A.base u) :
      |projected u| ≤ G + singleForkAddressOccurrencesV4 (fun a => (73 * V) * w a) u := by
    let B := u.apply A.first
    let t := B.keep.vertex i
    let w' := singleForkVertexWeightV4 D B.after.skeleton t
    have h' (a : AddressChoice B.after.vertices) : 0 ≤ w' a := singleForkVertexWeightV4_nonneg D _ _ a
    have hlevel : B.after.skeleton.level t = q := (keep_vertex_level B i).trans hi
    have hw' : (∫ a, w' a ∂addressRankMeasure D B.after.skeleton) ≤ 12 * r := by
      rw [(singleForkVertexWeightV4_integral D B.after.skeleton t).2, hlevel]
      refine (updated_vertex_fiber_bound D clock mass hRank B t hlevel).trans_eq ?_
      ring
    let base := M + V * singleForkAddressOccurrencesV4 w u
    have hbase : 0 ≤ base := add_nonneg hM (mul_nonneg hV
      (singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) u))
    have hk := Marked.addressedAppend_arity_bounds B
    have hkpos : 0 < B.arity := by omega
    have hb : (B.arity : ℝ) ≤ 4 := by exact_mod_cast hk.2
    have hb₀ : (0 : ℝ) ≤ B.arity := Nat.cast_nonneg _
    let F' (v : A.SecondChoice u) := if singleForkLegalMoveV4 D B.after v then F u v else 0
    have hF' (v : A.SecondChoice u) : |F' v| ≤ base + singleForkAddressOccurrencesV4 (fun a => V * w' a) v := by
      rw [singleForkAddressOccurrencesV4_mul]
      by_cases hv : singleForkLegalMoveV4 D B.after v
      · simp only [F', hv, ite_true]
        exact (hF u v hu hv).trans_eq (by dsimp only [base]; ring)
      · simp only [F', hv, ite_false, abs_zero]
        exact add_nonneg hbase (mul_nonneg hV (singleForkAddressOccurrencesV4_nonneg h' v))
    have hh := within_move_abs_le_with_address_weight B.after hkpos F' base hbase
      (fun a => V * w' a) ((singleForkVertexWeightV4_integral D B.after.skeleton t).1.const_mul V)
      (fun a => mul_nonneg hV (h' a)) hF'
    rw [integral_const_mul] at hh
    have hs₁ : 4 * (B.arity : ℝ)^2 + 2 * (B.arity : ℝ) + 1 ≤ 73 :=
      by nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hb)]
    have hs₂ : 4 * (B.arity : ℝ) + 2 ≤ 18 := by linarith
    have hvw : 0 ≤ V * (∫ a, w' a ∂addressRankMeasure D B.after.skeleton) :=
      mul_nonneg hV (integral_nonneg h')
    change |withinMoveIntegral B.after (F u)| ≤ _
    rw [within_move_integral_mask B.after hkpos (F u)]
    calc
      _ ≤ _ := hh
      _ ≤ 73 * base + 18 * (V * (12 * r)) := add_le_add (mul_le_mul_of_nonneg_right hs₁ hbase)
        (mul_le_mul hs₂ (mul_le_mul_of_nonneg_left hw' hV) hvw (by norm_num))
      _ = _ := by rw [singleForkAddressOccurrencesV4_mul]; dsimp only [G, base]; ring
  let p (u : A.FirstChoice) := if singleForkLegalMoveV4 D A.base u then projected u else 0
  have hp (u : A.FirstChoice) : |p u| ≤ G + singleForkAddressOccurrencesV4 (fun a => (73 * V) * w a) u := by
    by_cases h : singleForkLegalMoveV4 D A.base u
    · simpa only [p, h, ite_true] using hInner u h
    · simp only [p, h, ite_false, abs_zero, singleForkAddressOccurrencesV4_mul]
      exact add_nonneg hG (mul_nonneg (by positivity)
        (singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) u))
  have hw : (∫ a, w a ∂addressRankMeasure D A.base.skeleton) ≤ 4 * r := by
    rw [(singleForkVertexWeightV4_integral D A.base.skeleton i).2,
      rank_vertex_fiber_mass D A.base.skeleton clock mass, hi]
    calc
      _ ≤ 1 * cdf D q := mul_le_mul_of_nonneg_right
        ((outgoing_excess_le_arity A.base.skeleton i).trans_eq (by norm_num))
        (Paper.parisiCDF_nonneg _ _)
      _ ≤ _ := by simpa only [one_mul] using hRank
  change |withinMoveIntegral A.base projected| ≤ _
  rw [within_move_integral_mask A.base (by norm_num) projected]
  have h := within_move_abs_le_with_address_weight A.base (by norm_num) p G hG
    (fun a => (73 * V) * w a) ((singleForkVertexWeightV4_integral D A.base.skeleton i).1.const_mul _)
    (fun a => mul_nonneg (by positivity) (singleForkVertexWeightV4_nonneg D _ _ a)) hp
  rw [integral_const_mul] at h
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at h
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 73 * V by positivity)) (show 0 ≤ (4 * (2 : ℝ) + 2) by norm_num)
  dsimp only [G] at h ⊢
  change 21 * (73 * M + 216 * V * r) +
      10 * (73 * V * ∫ a, w a ∂addressRankMeasure D A.base.skeleton)
        ≤ 1533 * M + 7456 * V * r
  linarith only [hh]

end
end SKSharp
