module
public import SX.Short.Statements.PrimitiveArms
public import HeatShiftPanelClip
public import HeatCubicArmSum
public import HeatCubicThreeBudget
public import MovingPrice
public import UShortRecurrence

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

public theorem PrimitivePhysicalSum : SKSharp.Primitive.PhysicalSumStatement := by
  unfold SKSharp.Primitive.PhysicalSumStatement
  intro β r o Z _ T d R hF σ hE hS
  unfold SKSharp.Primitive.Framework at hF
  obtain ⟨hSt, -, -, -⟩ := hF
  unfold SKSharp.Primitive.Family.Strict at hSt
  have hGb : ∀ z y, |d.G z y| ≤ o.C := fun z y => (hSt.2 z).2 y
  have : IsFiniteMeasure d.χ := d.fin
  have hΞ : Measurable (T.lift ∘ d.x) := T.mlift.comp d.mx

  have hmeas : Measurable (fun z : Z => T.physical d R (z, σ)) :=
    (SKSharp.Heat.Sites.clippedShiftPanel_measurable r.D r.ht.1 o.b d.G d.mG
      (SKSharp.Primitive.marksA o) 0 T.pivotStamp T.tree R (T.lift ∘ d.x) hΞ
      d.t d.lo d.hi d.mt d.ml d.mh).comp (measurable_id.prodMk measurable_const)

  have hbd : ∀ z : Z, ‖T.physical d R (z, σ)‖ ≤ 2 * (o.C * 2 ^ (SKSharp.Primitive.marksA o).card) :=
    fun z => SKSharp.Heat.Sites.clippedShiftPanel_bound r.D r.ht.1 o.pos.le o.nonneg d.G hGb
      (SKSharp.Primitive.marksA o) 0 T.pivotStamp T.tree R (T.lift ∘ d.x) d.t d.lo d.hi (z, σ)
  have hint : Integrable (fun z : Z => T.physical d R (z, σ)) d.χ :=
    (integrable_const (2 * (o.C * 2 ^ (SKSharp.Primitive.marksA o).card))).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => hbd z)

  have hAM : MeasurableSet (SKSharp.Primitive.away T d R σ) :=
    (SKSharp.Heat.Placement.shiftAwaySet_measurable 0 T.pivotStamp T.tree R (T.lift ∘ d.x) hΞ
      d.t d.lo d.hi d.mt d.ml d.mh).preimage (measurable_id.prodMk measurable_const)
  have hFz : ∀ z : Z, z ∉ SKSharp.Primitive.away T d R σ → T.physical d R (z, σ) = 0 := by
    intro z hz
    have hn : (z, σ) ∉ SKSharp.Heat.Placement.shiftAwaySet 0 T.pivotStamp T.tree R (T.lift ∘ d.x)
        d.t d.lo d.hi := hz
    exact Set.indicator_of_notMem hn _

  have hEq : ∫ z, |T.physical d R (z, σ)| ∂d.χ
      = ∫ z, |T.physical d R (z, σ)| ∂(d.χ.restrict (SKSharp.Primitive.away T d R σ)) := by
    rw [← integral_indicator hAM]
    congr 1
    funext z
    by_cases hz : z ∈ SKSharp.Primitive.away T d R σ
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hFz z hz, abs_zero]

  have hamt : 0 ≤ SKSharp.Primitive.amount o := mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
  have htot : 0 ≤ SKSharp.Primitive.total o R σ :=
    SKSharp.Heat.Sites.frozenReplicaTotal_nonneg r.D R.tree (SKSharp.Primitive.marksA o) σ 1
  have hc : 0 ≤ 4 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hamt) d.he) htot
  have hc64 : 0 ≤ 64 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hamt) d.he) htot
  unfold SKSharp.Primitive.EmptyOrSplit at hE

  have hbound : ∫ z, |T.physical d R (z, σ)| ∂(d.χ.restrict (SKSharp.Primitive.away T d R σ))
      ≤ 64 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ := by
    rcases hE with hE0 | hne
    · rw [Measure.restrict_eq_zero.mpr hE0, integral_zero_measure]
      exact hc64
    · obtain ⟨u⟩ := hne
      obtain ⟨hLC, hPB, hCh⟩ := hS u
      unfold SKSharp.Primitive.LocalChange at hLC
      unfold SKSharp.Primitive.PairBudget at hPB
      unfold SKSharp.Primitive.Charges at hCh

      have hK : ∀ K ∈ u.changes,
          SKSharp.Moving.Majorant (d.χ.restrict (SKSharp.Primitive.away T d R σ))
            (fun z => |SKSharp.Primitive.change u K z|)
            (4 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ) := by
        intro K hK
        have hK2 : 2 ≤ K.card := (Finset.mem_filter.mp hK).2
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < K.card by omega)
        exact SKSharp.Moving.Majorant.enlarge (hPB K hK i hi j hj hij) (hCh.2 K hK i hi j hj hij)

      have hsum := SKSharp.Heat.Cubic.abs_sum_majorant (d.χ.restrict (SKSharp.Primitive.away T d R σ))
        u.changes (fun K z => SKSharp.Primitive.change u K z)
        (fun _ => 4 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ) hK
        (fun z => T.physical d R (z, σ)) hLC
      have hcard : ((u.changes.card : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hCh.1
      have hle : ∑ K ∈ u.changes, (4 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ)
          ≤ 64 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((u.changes.card : ℕ) : ℝ) * (4 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ)
            ≤ 16 * (4 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ) :=
              mul_le_mul_of_nonneg_right hcard hc
          _ = 64 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ := by ring
      exact SKSharp.Moving.Majorant.bound (hsum.enlarge hle)
        (Filter.Eventually.of_forall fun z => abs_nonneg _)
  unfold SKSharp.Primitive.FixedTree
  refine ⟨hint, ?_⟩
  show ∫ z, |T.physical d R (z, σ)| ∂d.χ
      ≤ 64 * SKSharp.Primitive.amount o * d.e * SKSharp.Primitive.total o R σ
  rw [hEq]
  exact hbound

end SKSharp.Short.Proofs
