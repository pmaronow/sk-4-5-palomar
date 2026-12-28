module
public import SKUpper.Route.RawOddScalarCut
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

@[expose] public section
noncomputable section
open Set QuantitativePaper
open scoped Classical

namespace SKUpper.Route

private def oddNativeCutConstant (β : ℝ) : ℝ :=
  (6 * Real.exp (β^2))^2 * (2 * β^2 + 2 * β^4)

private theorem oddNativeCutConstant_nonneg (β : ℝ) : 0 ≤ oddNativeCutConstant β := by
  unfold oddNativeCutConstant
  positivity

private theorem scalarCutCost_le {D : Trial} {β : ℝ} (hβ : D.β = β)
    (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) :
    (6 * Real.exp (scalarSpeed D))^2 * (2 * scalarSpeed D + 2 * (scalarSpeed D)^2) ≤
      oddNativeCutConstant β := by
  have hs : scalarSpeed D ≤ β^2 := by
    simpa only [hβ] using (scalarColumnSpeed_mem_Icc D hN).2
  have hn : 0 ≤ scalarSpeed D := clock.2.2.1.le
  have hsq : (scalarSpeed D)^2 ≤ β^4 := by
    have hh := (sq_le_sq₀ hn (sq_nonneg β)).2 hs
    nlinarith
  unfold oddNativeCutConstant
  apply mul_le_mul
  · exact (sq_le_sq₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by norm_num))
  · linarith
  · positivity
  · positivity

private theorem oddBlocksOnNativeFork {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) {q : Level}
    (hTop : q < 1) (C K : ℝ)
    (singletons : ∀ (H : HistoryTree 2) (X : ConnectedSummand H) (b : Fin 3),
      pairMeet X.history.original (X.pair 0 1 b) = q →
      |scalarPairMoment D X 0 1 {b}| ≤ C * (varianceMap D q : ℝ))
    (hCost : (6 * Real.exp (scalarSpeed D))^2 *
      (2 * scalarSpeed D + 2 * (scalarSpeed D)^2) ≤ K) :
    SingleForkOddBlocksOnShellV4 S q (max C K) := by
  let A := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  intro i hi u v hu hv
  dsimp only
  intro h₁ h₂ hZero
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  have cut := twiceTagged_uncharged_nativeCut A hTop i hi u v hu hv h₁ h₂ hZero
  have hMeet : pairMeet X.history.original (X.original 0,X.original 1) = q := (cut 0).1
  have hn : 0 ≤ (varianceMap D q : ℝ) := (varianceMap D q).property.1
  refine ⟨fun b => (singletons A.val.base X b (cut b).1).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  have oldDifferent : X.original 0 ≠ X.original 1 :=
    (V.keep.spin_injective.comp U.keep.spin_injective).ne (by decide)
  have hcross (b : Fin 3) : rawPairCrossesOldFork X.history.original
      (pairMeet X.history.original (X.original 0,X.original 1))
      (X.original 0) (X.original 1) (X.pair 0 1 b) := hMeet.symm ▸ (cut b).2
  have ht := scalarTriple_abs_le_of_crossedNativeCut clock mass X oldDifferent hcross
  rw [hMeet] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (hCost.trans (le_max_right _ _)) hn)

theorem singleForkRawOddBlocks_fromNativeCut : SingleForkRawOddBlocksV4Statement := by
  intro β hβ
  let sep := reservedScalarSeparatedMomentV5 Marked.normalizedRowLawsV3.1 Marked.rowSemigroupV3
  obtain ⟨C,hC,hsep⟩ := sep β hβ
  refine ⟨1,max C (oddNativeCutConstant β),le_rfl,(oddNativeCutConstant_nonneg β).trans
    (le_max_right _ _),2,?_⟩
  intro D K tag hβD hN _hfar htag hD S _j _m _hm q hq _hsupp
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  have hTop : q < 1 := by
    rcases hq with ⟨_,_,_,hTop,_⟩
    exact hTop
  apply oddBlocksOnNativeFork clock mass S hTop C (oddNativeCutConstant β) _
    (scalarCutCost_le hβD.symm hN clock)
  intro H X b hb
  have hm := hsep D hβD.symm hN clock mass 2 H X 0 1 {b} b (Finset.mem_singleton_self b)
    (fun e he hne => (hne (Finset.mem_singleton.mp he)).elim)
  rw [hb] at hm
  exact hm

end SKUpper.Route
