module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

private theorem prodBound (f : ℕ → ℝ) (A : Finset ℕ) (hA : A.card = 3)
    (hf0 : ∀ k, 0 ≤ f k) (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (hji : j ≠ i)
    (hmax : ∀ k ∈ A, f k ≤ f i) :
    ∏ k ∈ A, f k ≤ f i * f i * f j := by
  have hjE : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
  have hB : ∀ k ∈ (A.erase i).erase j, k ∈ A :=
    fun k hk => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hcard : ((A.erase i).erase j).card = 1 := by
    have h1 := Finset.card_erase_of_mem hjE
    have h2 := Finset.card_erase_of_mem hi
    omega
  have hPle : ∏ k ∈ (A.erase i).erase j, f k ≤ f i := by
    calc ∏ k ∈ (A.erase i).erase j, f k
        ≤ ∏ k ∈ (A.erase i).erase j, f i :=
          Finset.prod_le_prod₀ (fun k _ => hf0 k) (fun k hk => hmax k (hB k hk))
      _ = f i := by rw [Finset.prod_const, hcard, pow_one]
  rw [← Finset.mul_prod_erase A f hi, ← Finset.mul_prod_erase (A.erase i) f hjE]
  have hfi := hf0 i
  have hfj := hf0 j
  calc f i * (f j * ∏ k ∈ (A.erase i).erase j, f k)
      ≤ f i * (f j * f i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPle hfj) hfi
    _ = f i * f i * f j := by ring

public theorem CubicMixed : SKSharp.EL.CubicMixedStatement := by
  intro s v r σ hsh hlive hnot

  have hthird : ∀ z, 0 ≤ SKSharp.EL.cubeThird s z := fun z => by
    unfold SKSharp.EL.cubeThird SKUpper.momentPower
    exact MeasureTheory.integral_nonneg fun w => pow_nonneg (abs_nonneg _) _
  have hroot : ∀ z, 0 ≤ SKSharp.EL.cubeRoot s z := fun z => by
    unfold SKSharp.EL.cubeRoot
    exact Real.rpow_nonneg (hthird z) _
  have hsingle : ∀ w, 0 ≤ SKSharp.EL.cubeSingle s v w := fun w => by
    have hg : 0 ≤ SKSharp.EL.cubeGain s w :=
      add_nonneg (Paper.parisiCDF_nonneg _ _) (SKUpper.varianceMap s.D w).2.1
    unfold SKSharp.EL.cubeSingle
    split_ifs
    · exact hthird w
    · exact mul_nonneg hg (hthird w)
  have hmixed : ∀ u t, 0 ≤ SKSharp.EL.cubeMixed s u t σ := fun u t => by
    unfold SKSharp.EL.cubeMixed
    exact mul_nonneg (pow_nonneg (hroot _) _) (hroot _)

  have hsum : ∀ u ∈ SKSharp.EL.cubeSlots r.p r.list,
      ∀ t ∈ (SKSharp.EL.cubeSlots r.p r.list).erase u,
      SKSharp.EL.cubeMixed s u t σ ≤ SKSharp.EL.cubeEnvelope s v r.p r.list σ := by
    intro u hu t ht
    unfold SKSharp.EL.cubeEnvelope
    have hg : ∀ w ∈ SKSharp.EL.cubeSlots r.p r.list,
        0 ≤ SKSharp.EL.cubeSingle s v (σ w) +
          ∑ t' ∈ (SKSharp.EL.cubeSlots r.p r.list).erase w, SKSharp.EL.cubeMixed s w t' σ :=
      fun w _ => add_nonneg (hsingle _) (Finset.sum_nonneg fun t' _ => hmixed _ _)
    have h1 : SKSharp.EL.cubeMixed s u t σ ≤
        ∑ t' ∈ (SKSharp.EL.cubeSlots r.p r.list).erase u, SKSharp.EL.cubeMixed s u t' σ :=
      Finset.single_le_sum (fun t' _ => hmixed u t') ht
    have h2 : SKSharp.EL.cubeSingle s v (σ u) +
          ∑ t' ∈ (SKSharp.EL.cubeSlots r.p r.list).erase u, SKSharp.EL.cubeMixed s u t' σ ≤
        ∑ w ∈ SKSharp.EL.cubeSlots r.p r.list,
          (SKSharp.EL.cubeSingle s v (σ w) +
            ∑ t' ∈ (SKSharp.EL.cubeSlots r.p r.list).erase w, SKSharp.EL.cubeMixed s w t' σ) :=
      Finset.single_le_sum hg hu
    have h3 := hsingle (σ u)
    linarith

  have hnd : (r.tree σ).labels.Nodup := by
    rw [hsh.names]
    exact (SKSharp.Heat.MarkedNames.active r.A).nodup
  have hx : ∀ i ∈ r.A,
      (SKSharp.Heat.MarkedNames.mark i false : SKSharp.EL.CubicName) ∈ (r.tree σ).labels :=
    fun i hi => by
      rw [hsh.names]
      exact Finset.mem_val.mpr ((SKSharp.Heat.MarkedNames.active_mark r.A i false).mpr hi)
  have hy : ∀ i ∈ r.A,
      (SKSharp.Heat.MarkedNames.mark i true : SKSharp.EL.CubicName) ∈ (r.tree σ).labels :=
    fun i hi => by
      rw [hsh.names]
      exact Finset.mem_val.mpr ((SKSharp.Heat.MarkedNames.active_mark r.A i true).mpr hi)
  have hmem : ∀ i ∈ r.A,
      SKSharp.EL.cubeMeet (r.tree σ) i ∈ (r.tree σ).forkNodes :=
    fun i hi => SKSharp.Heat.CompactTree.sharedLevel_mem hnd (hx i hi) (hy i hi) (hlive i hi)
  have hslot : ∀ i ∈ r.A,
      ∃ u ∈ SKSharp.EL.cubeSlots r.p r.list, σ u = SKSharp.EL.cubeMeet (r.tree σ) i :=
    fun i hi => hsh.slots _ (hmem i hi)

  have hA : r.A.card = 3 := r.card
  have hne : r.A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image r.A
    (fun k => SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) k)) hne
  obtain ⟨j, hjA, hjne⟩ : ∃ j ∈ r.A,
      SKSharp.EL.cubeMeet (r.tree σ) j ≠ SKSharp.EL.cubeMeet (r.tree σ) i := by
    by_contra hcon
    refine hnot ⟨SKSharp.EL.cubeMeet (r.tree σ) i, fun k hk => ?_⟩
    by_contra hne
    exact hcon ⟨k, hk, hne⟩
  have hji : j ≠ i := by
    rintro rfl
    exact hjne rfl
  have hprod : ∏ k ∈ r.A, SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) k) ≤
      SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) *
        SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) *
        SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) j) :=
    prodBound (fun k => SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) k)) r.A hA
      (fun k => hroot _) i j hi hjA hji hmax

  obtain ⟨u, hu, hσu⟩ := hslot i hi
  obtain ⟨t, ht, hσt⟩ := hslot j hjA
  have hut : t ≠ u := by
    intro h
    apply hjne
    rw [← hσt, ← hσu, h]
  have hmixeq : SKSharp.EL.cubeMixed s u t σ =
      SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) *
        SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) *
        SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) j) := by
    unfold SKSharp.EL.cubeMixed
    rw [hσu, hσt]
    ring
  have hfin := hsum u hu t (Finset.mem_erase.mpr ⟨hut, ht⟩)
  rw [← hmixeq] at hprod
  exact hprod.trans hfin

end SKSharp.EarlyLong.Proofs
