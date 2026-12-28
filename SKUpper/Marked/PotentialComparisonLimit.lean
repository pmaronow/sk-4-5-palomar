module
public import SKUpper.Marked.PotentialComparisonMesh
public import SKUpper.Marked.PotentialComparisonContinuity
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology BigOperators NNReal

namespace SKUpper.Marked

open QuantitativePaper

private theorem projIcc_sub_le {l r : ℝ} (hlr : l ≤ r) :
    (projIcc 0 1 zero_le_one r : ℝ) - (projIcc 0 1 zero_le_one l : ℝ) ≤ r - l := by
  have hp : (projIcc 0 1 zero_le_one l : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ) :=
    monotone_projIcc zero_le_one hlr
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg (sub_nonneg.mpr hlr)] using
      (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 from zero_le_one)).dist_le_mul r l

private theorem rowGridLevel_antitone' (a : Level) (n : ℕ) : Antitone (rowGridLevel a n) := by
  intro j k hjk
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem rowGridLevel_zero' (a : Level) (n : ℕ) : rowGridLevel a n 0 = 1 := by
  simp [rowGridLevel]

private theorem rowGridLevel_last (a : Level) {n : ℕ} (hn : 0 < n) : rowGridLevel a n n = a := by
  unfold rowGridLevel
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_sub_cancel]
  exact projIcc_val _ a

private theorem rowGridLevel_gap_le (a : Level) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (rowGridLevel a n j : ℝ) - (rowGridLevel a n (j + 1) : ℝ) ≤ 1 / (n : ℝ) := by
  let t (k : ℕ) := 1 - (1 - (a : ℝ)) * (k : ℝ) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : t j - t (j + 1) = (1 - (a : ℝ)) / (n : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have ht : t (j + 1) ≤ t j := by
    apply sub_nonneg.mp
    rw [hd]
    exact div_nonneg (sub_nonneg.mpr a.property.2) hn'.le
  apply (projIcc_sub_le ht).trans
  rw [hd]
  exact div_le_div_of_nonneg_right (by linarith [a.property.1]) hn'.le

private theorem retainedEdgeGrid_gap_le (a b : Level) (hab : a ≤ b) {n : ℕ}
    (hn : 0 < n) (j : ℕ) :
    (retainedEdgeGrid a b n j : ℝ) - (retainedEdgeGrid a b n (j + 1) : ℝ) ≤
      1 / (n : ℝ) := by
  let p (k : ℕ) : ℝ := ((min k n : ℕ) : ℝ)
  let q (k : ℕ) : ℝ := ((min (k - n) n : ℕ) : ℝ)
  let t (k : ℕ) :=
    (b : ℝ) + (1 - (b : ℝ)) * (1 - p k / (n : ℝ)) -
      ((b : ℝ) - (a : ℝ)) * q k / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp₀ : 0 ≤ p (j + 1) - p j := by
    apply sub_nonneg.mpr
    dsimp only [p]
    exact_mod_cast (show min j n ≤ min (j + 1) n by omega)
  have hp₁ : p (j + 1) - p j ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    dsimp only [p]
    exact_mod_cast (show min (j + 1) n ≤ 1 + min j n by omega)
  have hq₀ : 0 ≤ q (j + 1) - q j := by
    apply sub_nonneg.mpr
    dsimp only [q]
    exact_mod_cast (show min (j - n) n ≤ min (j + 1 - n) n by omega)
  have hq₁ : q (j + 1) - q j ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    dsimp only [q]
    exact_mod_cast (show min (j + 1 - n) n ≤ 1 + min (j - n) n by omega)
  have hb : 0 ≤ 1 - (b : ℝ) := sub_nonneg.mpr b.property.2
  have ha : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have hd : t j - t (j + 1) =
      (1 - (b : ℝ)) * ((p (j + 1) - p j) / (n : ℝ)) +
        ((b : ℝ) - (a : ℝ)) * ((q (j + 1) - q j) / (n : ℝ)) := by
    dsimp only [t]
    ring
  have ht : t (j + 1) ≤ t j := by
    apply sub_nonneg.mp
    rw [hd]
    exact add_nonneg (mul_nonneg hb (div_nonneg hp₀ hn'.le))
      (mul_nonneg ha (div_nonneg hq₀ hn'.le))
  apply (projIcc_sub_le ht).trans
  calc
    _ = (1 - (b : ℝ)) * ((p (j + 1) - p j) / (n : ℝ)) +
        ((b : ℝ) - (a : ℝ)) * ((q (j + 1) - q j) / (n : ℝ)) := hd
    _ ≤ (1 - (b : ℝ)) * (1 / (n : ℝ)) + ((b : ℝ) - (a : ℝ)) * (1 / (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp₁ hn'.le) hb)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq₁ hn'.le) ha)
    _ = (1 - (a : ℝ)) * (1 / (n : ℝ)) := by ring
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show 1 - (a : ℝ) ≤ 1 by linarith [a.property.1])
          (div_nonneg zero_le_one hn'.le)

private theorem rowClockIncrement_le_of_gap {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (C : Fin m → ℝ≥0)
    (hC : ∀ i, LipschitzWith (C i) (R.clock i)) {a b : Level} (hab : a ≤ b)
    {δ : ℝ} (hδ : (b : ℝ) - (a : ℝ) ≤ δ) :
    rowClockIncrement R a b ≤ (∑ i, (C i : ℝ)) * δ := by
  unfold rowClockIncrement
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : R.clock i b - R.clock i a ≤ (C i : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    simpa only [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hc i hab)), abs_of_nonneg (sub_nonneg.mpr hab')] using
        (hC i).dist_le_mul b a
  exact hi.trans (mul_le_mul_of_nonneg_left hδ (C i).coe_nonneg)

theorem retainedDyadicPotentialLocalUniform : RetainedDyadicPotentialLocalUniformStatement := by
  intro m R hR g a b hab _ _ ε hε
  have hc (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  choose C hC using (fun i => (hR.2.2.2 i).2.2)
  let n (l : ℕ) := (2 : ℕ) ^ l
  let M := ∑ i, (C i : ℝ)
  let B (l : ℕ) := M * (1 / (n l : ℝ))
  let K := ‖rowGaussianEnergy m‖ ^ 2
  let q (u : Level) (l : ℕ) := rowGridLevel u (n l)
  let p (l : ℕ) := retainedEdgeGrid a b (n l)
  have hn (l : ℕ) : 0 < n l := Nat.pow_pos (by norm_num)
  have hB₀ (l : ℕ) : 0 ≤ B l := by
    apply mul_nonneg
    · exact Finset.sum_nonneg fun i _ => (C i).coe_nonneg
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hB : Tendsto B atTop (𝓝 0) := by
    have hp : Tendsto (fun l : ℕ => (2 : ℝ) ^ l) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp
    simpa only [B, n, Nat.cast_pow, Nat.cast_ofNat, mul_zero] using h.const_mul M
  have hKB : Tendsto (fun l => K * B l) atTop (𝓝 0) := by
    simpa only [mul_zero] using hB.const_mul K
  have hq (u : Level) (l : ℕ) : Antitone (q u l) := rowGridLevel_antitone' u (n l)
  have hq₀ (u : Level) (l : ℕ) : q u l 0 = 1 := rowGridLevel_zero' _ _
  have hqe (u : Level) (l : ℕ) : q u l (n l) = u := rowGridLevel_last u (hn l)
  have hqB (u : Level) (l j : ℕ) : rowClockIncrement R (q u l (j + 1)) (q u l j) ≤ B l :=
    rowClockIncrement_le_of_gap R hc C hC (hq u l (Nat.le_succ j))
      (rowGridLevel_gap_le u (hn l) j)
  have hp (l : ℕ) : Antitone (p l) := retainedEdgeGrid_antitone a b hab.le (n l)
  have hpB (l j : ℕ) : rowClockIncrement R (p l (j + 1)) (p l j) ≤ B l :=
    rowClockIncrement_le_of_gap R hc C hC (hp l (Nat.le_succ j))
      (retainedEdgeGrid_gap_le a b hab.le (hn l) j)
  have hlim (u : Level) (x : Fin m → ℝ) :
      Tendsto (fun l => markedGridPotential R g (q u l) (n l) x) atTop (𝓝 (rowPotential R g u x)) := by
    let f (l : ℕ) := markedGridPotential R g (q u l) (n l) x
    have hCauchy : CauchySeq f := by
      apply Metric.cauchySeq_iff.mpr
      intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hKB.eventually (Iio_mem_nhds (half_pos hη)))
      refine ⟨N, fun l hl k hk => ?_⟩
      have cmp := markedGridPotential_compare_abs_sub_le R hc g (q u l) (q u k) (n l) (n k)
        (hq u l) (hq u k) u (hq₀ u l) (hq₀ u k) (hqe u l) (hqe u k)
        (B l) (B k) (hB₀ l) (hB₀ k) (fun j _ => hqB u l j) (fun j _ => hqB u k j) x
      change |f l - f k| ≤ K * (B l + B k) at cmp
      rw [mul_add] at cmp
      have hl' : K * B l < η / 2 := hN l hl
      have hk' : K * B k < η / 2 := hN k hk
      rw [Real.dist_eq]
      linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hy' : Tendsto (fun l : ℕ => gridPotential R g u (2 ^ l) (2 ^ l) x) atTop (𝓝 y) := by
      simpa only [gridPotential_eq_markedGridPotential, f, q, n] using hy
    unfold rowPotential
    rw [hy'.limUnder_eq]
    exact hy
  filter_upwards [hKB.eventually (Iio_mem_nhds hε)] with l hl
  intro j _ x _
  let u := p l j
  have hright : Tendsto (fun k => K * (B l + B k)) atTop (𝓝 (K * B l)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hB).const_mul K
  have h := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hlim u x)).abs) hright
    (Eventually.of_forall fun k =>
      markedGridPotential_compare_abs_sub_le R hc g (p l) (q u k) j (n k)
        (hp l) (hq u k) u (retainedEdgeGrid_zero a b (n l)) (hq₀ u k) rfl (hqe u k)
        (B l) (B k) (hB₀ l) (hB₀ k) (fun i _ => hpB l i) (fun i _ => hqB u k i) x)
  exact h.trans (show K * B l < ε from hl).le

theorem rowPotentialJointContinuity : RowPotentialJointContinuityStatement :=
  rowPotentialJointContinuity_of_retained retainedDyadicPotentialLocalUniform

end SKUpper.Marked
