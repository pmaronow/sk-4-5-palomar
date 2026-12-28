module
public import SX.Errors.Statements.Current
public import SX.Errors.Assembly.Run
public import SX.Errors.Assembly.Scalar

public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Heat.CompactRow Heat.Placement
open Heat.CompactTree Cavity Scalar

theorem errFrame_of_parts (c : ErrClocksStatement) (n : ErrNamesStatement)
    (w : ErrWeightsStatement) : ErrFrameStatement := by
  intro r
  obtain ⟨hp,hs,hd,he,hc,ho⟩ := c r
  obtain ⟨hn,hg,hr⟩ := n r
  obtain ⟨ha,hw⟩ := w r.D r.hc r.mass
  exact ⟨hp,hs,hd,he,hc,ho,hn,hg,hr,ha r.p,hw r.p⟩

theorem errLocalize_of_subtract (s : ErrSubtractStatement) : ErrLocalizeStatement := by
  intro r h i l hil
  have hf (k : ℕ) (e : Bool) : mark k e ∉ r.tree.labels := by
    rw [h.names]
    exact fun he => Finset.notMem_empty k ((active_mark ∅ k e).mp he)
  rw [s r h i l hil]
  exact doubleRetained_run_local (errWeights r.D) r.p h.hp.2 h.atom r.S h.hClock
    r.P h.ho (show (fork r.p r.P).orderedForks from ⟨(by intro _ _ hh; cases hh),
      trivial, (by intro _ _ hh; cases hh), trivial, trivial⟩)
    ⟨trivial,trivial,trivial⟩ i l hil (hf i) (hf l)
    (fun U => r.coeff i l U * (r.moment i l U - r.I))

theorem errPhysical : ErrPhysicalStatement := by
  intro r h i l hil U _ a
  have hi : i ∈ ({i,l} : Labels) := Finset.mem_insert_self _ _
  have hl : l ∈ ({i,l} : Labels) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact productMoment_twiceRetained_price r.D r.ht.1 r.S h.hS h.hCut U
    (forwardForest _ U (Deletion.from_strict
      (r.S.strict_plug_split (.fork r.p U) a.ordered)).2)
    i l hil r.G r.side h.hG h.hR a.names a.members a.first a.second
    (a.leaf i hi) (a.leaf l hl) (a.clock i hi) (a.clock l hl)

theorem errBinaryPrice_of_parts (e : ErrSpineEraseStatement) (b : ErrBinaryStatement)
    (c : ErrConnectedStatement) : ErrBinaryPriceStatement := by
  intro r h i l hil U ho ha h2
  obtain ⟨Y,Z,he,hy,hz,hA,hB,hC,hABC⟩ := b r i l hil U ho ha h2
  rw [e r h i l hil U ho ha,he]
  exact c _ (Real.sqrt_pos.mpr r.hc.2.2.1).ne' (imageProfile r.D)
    _ _ 11 Y Z hy hz _ _ _ hA hB hC hABC

theorem errCoefficient_of_parts (b : ErrBinaryPriceStatement) (s : ErrSpeedCapStatement) :
    ErrCoefficientStatement := by
  intro r h i l hil U ho ha
  have hn : 2 ≤ r.D.N := by rw [r.hN]; have := r.hm; omega
  obtain ⟨hk,hk'⟩ := s _ _ r.beta (speedBounds r.D hn)
  have hK := hk.trans hk'
  unfold errWeight errCurrentCap
  split_ifs with h2
  · refine (b r h i l hil U ho ha h2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 6)).trans
      (le_add_of_nonneg_left (by norm_num))) (le_add_of_nonneg_left
        (Paper.parisiCDF_nonneg r.D.profile.val r.p)) (varianceMap r.D r.p).property.1 (by positivity)
  · rw [mul_one]
    have hobs : ∀ z, |r.obs z| ≤ 1 := by
      intro z
      unfold ErrRow.obs pair Paper.spinSign
      cases z r.a <;> cases z r.b <;> norm_num
    refine (abs_scalarFactor r.Q _ _ hobs {i,l} _).trans ?_
    have hc : ({i,l} : Labels).card = 2 := by simp [hil]
    unfold cumulantBound
    rw [hc]
    norm_num
    linarith only [hK]

theorem errPayoff_of_parts (a : ErrActiveStatement) (b : ErrCoefficientStatement)
    (f : ErrPhysicalStatement) : ErrPayoffStatement := by
  intro r h i l hil U ho
  have hv : 0 ≤ r.V := twicePrefixThermal_nonneg _ _ _ _ _
  have hk : 0 ≤ errCurrentCap r.D.β := by
    unfold errCurrentCap errOddCap Thermal.scalarFieldSquareConstant
    positivity
  have hw := h.weights.nonneg U.length
  by_cases hg : r.gate i l (.fork r.p U) = 0
  · rw [ErrRow.localTest,hg,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg hk hv) hw
  have ha := a r h i l hil U ho hg
  rw [ErrRow.localTest, abs_mul, abs_mul, mul_right_comm (errCurrentCap r.D.β) r.V]
  refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_).trans
    (mul_le_mul (b r h i l hil U ho ha) (f r h i l hil U ho ha)
      (abs_nonneg _) (mul_nonneg hk hw))
  rw [← Real.norm_eq_abs]
  exact norm_clockGateProduct_le_one (hardClockGate_range r.p) _ _

theorem errGate_of_parts (lcl : ErrLocalizeStatement) (run : ErrRootRunStatement)
    (e : ErrPayoffStatement) : ErrGateStatement := by
  intro r h i l hil
  have hv : 0 ≤ r.V := twicePrefixThermal_nonneg _ _ _ _ _
  have hk : 0 ≤ errCurrentCap r.D.β := by
    unfold errCurrentCap errOddCap Thermal.scalarFieldSquareConstant
    positivity
  have hp : ErrProtected r.p r.u r.v r.P := by
    refine ⟨⟨(by intro _ _ hh; cases hh), trivial, (by intro _ _ hh; cases hh), trivial, trivial⟩,
      ⟨trivial,trivial,trivial⟩, le_rfl, ?_⟩
    simp [ErrRow.P, separatedAtFork, twig, labels, ErrRow.u, ErrRow.v, ErrRow.a, ErrRow.b]
  have hf : ∀ x ∈ r.tags i l, x ≠ r.u ∧ x ≠ r.v := by
    simp [ErrRow.tags, marks, mark, ErrRow.u, ErrRow.v]
  rw [lcl r h i l hil]
  exact run _ _ h.weights _ _ _ (r.tags i l) hf _ hp (by exact le_rfl)
    _ (mul_nonneg hk hv) _ (fun U hU hsize he => e r h i l hil U ⟨hU,hsize,he⟩)

end
end SKSharp
