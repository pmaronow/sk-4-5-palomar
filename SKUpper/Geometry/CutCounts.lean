module
public import SKUpper.Geometry.CutInputs

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace SKUpper.Geometry

theorem bandExtraPositions_count (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hvar : Function.Injective (varianceMap D)) :
    (bandExtraPositions_finite D K i middle hvar).toFinset.card ≤ 2 := by
  let A := {q : Level | q ∈ cdfBand D i ∧ (varianceMap D q : ℝ) = K.far*bandValue D.s i}
  let B := {q : Level | bandPhysicalCut D K i middle q}
  have ha : A.Subsingleton := fun _ hq _ hr => hvar (Subtype.ext (hq.2.trans hr.2.symm))
  have hb : B.Subsingleton := fun _ hq _ hr => Subtype.ext (hq.2.1.trans hr.2.1.symm)
  let a := ha.finite.toFinset
  let b := hb.finite.toFinset
  have hEq : (bandExtraPositions_finite D K i middle hvar).toFinset = a ∪ b := by
    ext q
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, a, b]
    exact Iff.rfl
  rw [hEq]
  have h1 : a.card ≤ 1 := Finset.card_le_one_iff_subsingleton.mpr (by simpa [a] using ha)
  have h2 : b.card ≤ 1 := Finset.card_le_one_iff_subsingleton.mpr (by simpa [b] using hb)
  exact (Finset.card_union_le a b).trans (by omega)

theorem constructBandCuts_near_count (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    let S := bandCutSources D K i hf
    (constructBandCuts D K i middle hf hvar R).nearPositions.card ≤
      4 + 2*(S.baseIndices.length + S.higherIndices.length + S.heightComponents.length) := by
  let S := bandCutSources D K i hf
  have hlen : (bandNearSources D K i S).length ≤
      1 + S.baseIndices.length + S.higherIndices.length + S.heightComponents.length := by
    simp only [bandNearSources, List.length_append, List.length_map]
    split_ifs <;> simp
  have he := bandExtraPositions_count D K i middle hvar
  have hn := generatorPositions_count (bandNearSources D K i S)
  have h := Finset.card_union_le (generatorPositions (bandNearSources D K i S))
    (bandExtraPositions_finite D K i middle hvar).toFinset
  change (generatorPositions (bandNearSources D K i S) ∪
    (bandExtraPositions_finite D K i middle hvar).toFinset).card ≤
      4 + 2*(S.baseIndices.length + S.higherIndices.length + S.heightComponents.length)
  omega

theorem farIndex_log_bound (D : Trial) (K : Constants D.β) (i m : ℕ)
    (hm : m ∈ cutFarIndices D K i) :
    m ∈ Finset.Icc 1 (⌈Real.logb 2 (K.far * bandValue D.s i)⁻¹⌉₊ + 1) := by
  let a := K.far * bandValue D.s i
  have ha : 0 < a := cutoff_pos D K i
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hm
  apply Finset.mem_Icc.mpr
  change 1 ≤ m ∧ m ≤ ⌈Real.logb 2 a⁻¹⌉₊ + 1
  rcases hq with hq | hq
  · have h1 : 1 ≤ m := hq.2.1
    have hUpper : (varianceMap D q : ℝ) < ((2 : ℝ)^(m-1))⁻¹ := by
      rw [← dyadic_upper h1]
      exact hq.2.2.2.2.2.2
    have hcut : a < ((2 : ℝ)^(m-1))⁻¹ := hq.2.2.2.2.1.trans hUpper
    have hinv : (2 : ℝ)^(m-1) < a⁻¹ := by
      simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr ha) (pow_pos (by norm_num) _)).mp
        (show (a⁻¹)⁻¹ < ((2 : ℝ)^(m-1))⁻¹ by simpa using hcut)
    have hlog : ((m-1 : ℕ) : ℝ) < Real.logb 2 a⁻¹ :=
      (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr ha)).2
        (by simpa only [Real.rpow_natCast] using hinv)
    have hceil := hlog.le.trans (Nat.le_ceil (Real.logb 2 a⁻¹))
    have hm' : m-1 ≤ ⌈Real.logb 2 a⁻¹⌉₊ := by exact_mod_cast hceil
    exact ⟨h1, by omega⟩
  · have hEq : m = 1 := hq.1
    exact ⟨hEq.ge, by omega⟩

theorem cutFarIndices_log_count (D : Trial) (K : Constants D.β) (i : ℕ)
    (hf : BandSourceFinite D K i) :
    (bandCutSources D K i hf).farIndices.length ≤
      ⌈Real.logb 2 (K.far * bandValue D.s i)⁻¹⌉₊ + 1 := by
  change (hf.far.toFinset.sort (fun a b => b ≤ a)).length ≤ _
  rw [Finset.length_sort]
  have hs : hf.far.toFinset ⊆ Finset.Icc 1
      (⌈Real.logb 2 (K.far * bandValue D.s i)⁻¹⌉₊ + 1) :=
    fun m hm => farIndex_log_bound D K i m ((Set.Finite.mem_toFinset _).mp hm)
  exact (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])

end SKUpper.Geometry
