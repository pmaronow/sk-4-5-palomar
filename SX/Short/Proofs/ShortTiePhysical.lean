module
public import SX.Short.Statements.TiesExterior
public import UQPhysicalPrices
public import UQExteriorRaw
public import UQActualExterior
public import UQClipExterior

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape SKSharp.UpperFlank
open scoped Classical

variable {X : Type}

private theorem shortTieQuietOrdered {q b : Level} (U : CompactTree X)
    (hBefore : Sites.Before q U) (hQuiet : U.windowForks (Ioc q b) = 0) :
    clockOrdered b (shapeOf U).1 (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) := by
  cases U with
  | leaf A => trivial
  | fork r P =>
    have hr : q < r := hBefore r P rfl
    have hrb : b ≤ r := by
      by_contra! hn
      have he : r ∈ (CompactTree.fork r P).windowForks (Ioc q b) :=
        ((CompactTree.fork r P).mem_windowForks (Ioc q b) r).mpr
          ⟨⟨hr,hn.le⟩,by simp [CompactTree.forkNodes]⟩
      rw [hQuiet] at he
      exact Multiset.notMem_zero _ he
    exact ⟨hrb.trans (le_max_right _ _),(clip_ordered q (shapeOf (.fork r P)).1 (shapeOf (.fork r P)).2).2⟩

public theorem ShortTiePhysical : SKSharp.ShortTiePhysicalStatement := by
  unfold SKSharp.ShortTiePhysicalStatement
  intro X D hN hρ q p b u v H L hqp hqb hu hv hSince hCDF hWidth hL old x y R T F f

  have hC := exterior_mean_thermal_clock D hN hρ hqp hqb hu hv hSince hCDF hWidth
  have hT₀ : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  have hR₀ : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans hC.1
  have hT : 0 ≤ T := by
    show 0 ≤ 8*physicalThermalSquare D q+2*R
    linarith
  have hSmall : 4*physicalThermalSquare D q ≤ T := by
    show 4*physicalThermalSquare D q ≤ 8*physicalThermalSquare D q+2*R
    linarith

  have hG : Measurable (clippedExteriorWeight D L q) := clippedExteriorWeight_measurable D L q
  have hGb : ∀ z, |clippedExteriorWeight D L q z| ≤ 2*L := clippedExteriorWeight_bound D hL q
  have hL2 : 0 ≤ 2*L := by linarith
  have hfP : |f| ≤ 2*L*T :=
    frozenExteriorPayoff_price D hN hρ hqp hqb hu hv hSince hCDF hWidth (G := clippedExteriorWeight D L q) hL2 hGb
  refine ⟨hT, ?_, hfP, ?_, ?_⟩
  · exact sameChildPhysical_measurable D hρ q p b old x y hG hL2 hGb
  ·
    intro U
    by_cases hU : exteriorValid q old x y U
    · have hA : shapeLabels (shapeOf U).1 = U.labels := by
        rw [← labels_realize (shapeOf U).1 (shapeOf U).2, realize_shapeOf]
      have hxs : (shapeLabels (shapeOf U).1).count x = 1 := by
        rw [hA]; exact hU.2.2.1
      have hys : (shapeLabels (shapeOf U).1).count y = 1 := by
        rw [hA]; exact hU.2.2.2
      have hF : F U = rawExteriorPayoff D q p (shapeOf U).1
          (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) old x y (clippedExteriorWeight D L q) := by
        show sameChildPhysical D q p b old x y (clippedExteriorWeight D L q) U = _
        unfold sameChildPhysical
        rw [ite_eq_left hU]
      have h := rawExteriorPayoff_thermal D hN hρ hqp (shapeOf U).1
        (CompactShape.clip q (shapeOf U).1 (shapeOf U).2)
        (clip_ordered q (shapeOf U).1 (shapeOf U).2) old x y hxs hys hG hL2 hGb
      rw [hF]
      refine (abs_sub _ _).trans ?_
      have hr : |rawExteriorPayoff D q p (shapeOf U).1
          (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) old x y (clippedExteriorWeight D L q)| ≤ 2*L*T :=
        h.trans (mul_le_mul_of_nonneg_left hSmall hL2)
      have hs : 2*(2*L)*T = 2*L*T + 2*L*T := by ring
      linarith [hfP, hr]
    · have hF : F U = f := by
        show sameChildPhysical D q p b old x y (clippedExteriorWeight D L q) U =
          frozenExteriorPayoff D q p b (clippedExteriorWeight D L q)
        unfold sameChildPhysical
        rw [ite_eq_right hU]
      rw [hF, sub_self, abs_zero]
      exact mul_nonneg (by linarith) hT
  ·
    intro U hQuiet
    by_cases hU : exteriorValid q old x y U
    · have hA : shapeLabels (shapeOf U).1 = U.labels := by
        rw [← labels_realize (shapeOf U).1 (shapeOf U).2, realize_shapeOf]
      have hos : (shapeLabels (shapeOf U).1).count old = 1 := by
        rw [hA]; exact hU.2.1
      have hxs : (shapeLabels (shapeOf U).1).count x = 1 := by
        rw [hA]; exact hU.2.2.1
      have hys : (shapeLabels (shapeOf U).1).count y = 1 := by
        rw [hA]; exact hU.2.2.2
      have hF : F U = rawExteriorPayoff D q p (shapeOf U).1
          (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) old x y (clippedExteriorWeight D L q) := by
        show sameChildPhysical D q p b old x y (clippedExteriorWeight D L q) U = _
        unfold sameChildPhysical
        rw [ite_eq_left hU]
      rw [hF]
      exact rawExteriorPayoff_replace D hN hρ hqp hqb hu hv hSince hCDF hWidth
        (shapeOf U).1 (CompactShape.clip q (shapeOf U).1 (shapeOf U).2)
        (shortTieQuietOrdered U hU.1 hQuiet) old x y hos hxs hys hG hL2 hGb
    · have hF : F U = f := by
        show sameChildPhysical D q p b old x y (clippedExteriorWeight D L q) U =
          frozenExteriorPayoff D q p b (clippedExteriorWeight D L q)
        unfold sameChildPhysical
        rw [ite_eq_right hU]
      have h1 : 0 ≤ 2*(2*L) := by linarith
      rw [hF, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end SKSharp.Short.Proofs
