module
public import SX.Errors.Statements.Scalar

public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Scalar Thermal

theorem errZero_of_reflection (h : ErrReflectionStatement) : ErrOddZeroStatement := by
  intro β hb μ q X T k hk
  have e := h β hb μ q X (selectTreeMarks k T) 0
  unfold errOddChild at hk
  rw [neg_zero, hk.neg_one_pow, neg_one_mul] at e
  exact eq_zero_of_neg_eq e.symm

theorem errSlope_of_parts (h : ErrOddZeroStatement) (l : ErrSpatialStatement) :
    ErrOddSlopeStatement :=
  fun b hb μ q X n T hT k hk => l b hb μ q X n T hT k (h b hb μ q X T k hk)

theorem errFork_of_parts (l : ErrOddSlopeStatement) (t : ErrOddTransportStatement)
    (m : ErrFieldMomentStatement) : ErrOddForkStatement := by
  intro β hb μ X S ho q hq n U V hu hv k ku kv
  exact (t β hb μ X S ho q hq n U V k (l β hb μ q X n U hu k ku)
    (l β hb μ q X n V hv k kv)).trans (m β hb μ q n)

theorem errConnected_of_parts (p : ErrOddForkStatement) (a : ErrConnectedArithmeticStatement) :
    ErrConnectedStatement := by
  intro β hb μ X q n U V hu hv A B C hA hB hC hABC
  let f := fun k => scalarSelected β μ k (fork₂ q U V)
  have h (k) (hk : errOddBoth U V k) : |f k| ≤ errOddCap β n * (q:ℝ) :=
    p β hb μ X .hole trivial q (show (0:Level) ≤ q from bot_le)
      n U V hu hv k hk.1 hk.2
  exact a X A B C f _ (fun k => (Real.norm_eq_abs _).symm.trans_le
    (scalarSelected_bound β μ k _)) (h A hA) (h B hB) (h C hC) (h _ hABC)

theorem errFresh_of_parts (p : ErrOddForkStatement) (a : ErrFreshParityStatement) :
    ErrFreshTestStatement := by
  intro β hb μ X S ho q hq n U V hu hv r k c hc hk
  obtain ⟨i,hi⟩ := a X U V r k c hc hk
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans
    (p β hb μ X S ho q hq n U V hu hv (k i) hi.1 hi.2)
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ =>
    (Real.norm_eq_abs _).symm.trans_le (scalarSelected_bound β μ (k j) _)

theorem errRepeated : ErrRepeatedTestStatement := by
  intro D hc hm X q old x y keep ho hx hy v b p a Z
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr hc.2.2.1).ne'
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  unfold Z
  rw [trial_signed_run_retime D hc hm q [x,y] (.twig old) trivial (by intro r P he; cases he)
    (fun U => maskedScalarTree b (imageProfile D) p keep U v)]
  have he : a = Paper.parisiCDF (imageProfile D) p := (hm.1 q).1.symm
  rw [he]
  exact ⟨UpperFlank.exteriorTwig_two_choices b hb _ _ hs hm.2.1 p keep old x y ho hx hy v,
    UpperFlank.exteriorTwig_two_choices_between b hb _ _ hs hm.2.1 p keep old x y ho hx hy v⟩

end
end SKSharp
