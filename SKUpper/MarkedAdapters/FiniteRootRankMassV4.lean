module
public import SKUpper.MarkedAdapters.FiniteClockEntryMesh
public import SKUpper.Marked.GenealogyRanks
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Marked

theorem finiteProfile_freeRootMassV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) :
    (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).real {(0 : Level)} =
      Paper.parisiCDF R.μ 0 - R.s := by
  have hset : {q : Level | (q : ℝ) ≤ 0} = {0} := by
    ext q
    exact ⟨fun h => Subtype.ext (le_antisymm h q.property.1),fun h => by
      rw [mem_singleton_iff.mp h]
      change (0:ℝ) ≤ 0
      exact le_rfl⟩
  have h := QuantitativeFollowup.parisiFreeMeasure_real_cdf R.μ R.s 0
    ⟨hr.1.1.le,hr.1.2.le⟩ hr.2.1 (left_mem_Icc.mpr zero_le_one)
  rwa [hset] at h

theorem finiteProfile_freeRankAtomSumV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) (n : ℕ) (hn : q n = 0)
    (hMass : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (F : Level → ℝ) (hF : Integrable F (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    (∫ r, F r ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      (Paper.parisiCDF R.μ 0 - R.s) * F 0 +
      ∑ j ∈ Finset.range n, (Paper.parisiCDF R.μ (q j) -
        Paper.parisiCDF R.μ (q (j+1))) * F (q j) := by
  let q' := fun k => q (k-1)
  have anti : Antitone q' := fun _ _ h => hq (Nat.sub_le_sub_right h 1)
  have hstep (j : ℕ) : j+2-1 = j+1 := by omega
  have hM (j) (hj : j < n) : (R.μ : Measure Level) (Ioo (q' (j+2)) (q' (j+1))) = 0 := by
    simpa only [q',Nat.add_sub_cancel,hstep] using hMass j hj
  have h := finiteProfile_strictFutureIntegral R hr q' anti n h0 hM F hF.integrableOn
  simp only [q',Nat.add_sub_cancel,hstep,hn] at h
  have he : ({0} : Set Level) ∪ Ioi 0 = univ := by
    ext r
    exact ⟨fun _ => mem_univ r, fun _ => (eq_or_lt_of_le r.property.1).elim
      (fun e => Or.inl (show r = 0 from Subtype.ext e.symm)) (fun e => Or.inr e)⟩
  rw [← setIntegral_univ, ← he, setIntegral_union (by simp [disjoint_singleton_left]) measurableSet_Ioi
    hF.integrableOn hF.integrableOn, integral_singleton, smul_eq_mul, finiteProfile_freeRootMassV4 R hr, h]

theorem roundedFreeQuantile_mapV4 (D : Trial) (η : SourceParameters) {fixed : Set Level} (M : RetainedMesh fixed)
    (j : ℕ) : (freeRanks D.s).map (M.round j ∘ freeQuantile D) =
      QuantitativeFollowup.parisiFreeMeasure (M.row (twoProbeRow D η) j).μ D.s := by
  have hq := QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hm : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [← Measure.map_map (M.measurable j) hm]
  change (freeRanks D.s).map (freeQuantile D) = freeMeasure D at hq
  rw [hq]
  exact (SKUpper.freeMeasure_rounded ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
    D.profile.property M j).symm

end SKUpper.Marked
