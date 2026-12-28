module
public import SX.Short.Statements.Panel

namespace SKSharp.Short.Proofs

private theorem nat_bound (x : ℕ) (hx : 1 ≤ x) : (41*x)^8 * 2^25 ≤ 2^(400*x^2) := by
  have h1 : x < 2^x := Nat.lt_two_pow_self
  have h2 : 2^(x+6) = 2^x * 64 := by rw [pow_add]; norm_num
  have h3 : 41*x < 2^(x+6) := by
    rw [h2]; nlinarith [h1, Nat.zero_le (2^x)]
  have h4 : (41*x)^8 ≤ (2^(x+6))^8 := Nat.pow_le_pow_left h3.le 8
  have h5 : (2^(x+6))^8 = 2^(8*x+48) := by
    rw [← pow_mul]; congr 1; ring
  have h4' : (41*x)^8 ≤ 2^(8*x+48) := by rw [← h5]; exact h4
  have h6 : 8*x+48+25 ≤ 400*x^2 := by nlinarith
  calc (41*x)^8 * 2^25 ≤ 2^(8*x+48) * 2^25 := Nat.mul_le_mul h4' le_rfl
    _ = 2^(8*x+48+25) := (pow_add _ _ _).symm
    _ ≤ 2^(400*x^2) := Nat.pow_le_pow_right (by norm_num) h6

private theorem freeMass_le (D : SKUpper.Trial) : SKUpper.freeMeasure D Set.univ ≤ 1 := by
  have hmap : (SKUpper.freeRanks D.s).map (SKUpper.freeQuantile D) = SKUpper.freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hm : Measurable (SKUpper.freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [← hmap, MeasureTheory.Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  unfold SKUpper.freeRanks
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_le_one.mpr (by linarith [D.floorRange.1])

private theorem freeMass_real_le (D : SKUpper.Trial) :
    (SKUpper.freeMeasure D).real Set.univ ≤ 1 := by
  rw [MeasureTheory.Measure.real_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (freeMass_le D)

private theorem freeFinite (D : SKUpper.Trial) :
    MeasureTheory.IsFiniteMeasure (SKUpper.freeMeasure D) :=
  ⟨(freeMass_le D).trans_lt ENNReal.one_lt_top⟩

private theorem base_real (h a : ℕ) (A : ℝ) (hA : A ≤ 2) (ha : a ≤ 4) :
    1 + (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) * A ≤ 41 * ((h:ℝ)+1) := by
  have hK : ((3*h+3+2*(2*a) : ℕ) : ℝ) ≤ 3*(h:ℝ) + 19 := by
    push_cast
    have : (a:ℝ) ≤ 4 := by exact_mod_cast ha
    linarith
  have h1 : (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) * A ≤ (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) * 2 :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hh : (0:ℝ) ≤ (h:ℝ) := Nat.cast_nonneg h
  linarith [h1, hK, hh]

public theorem ShortPanelCount : SKSharp.ShortPanelCountStatement := by
  refine ⟨400, ?_⟩
  intro h a c ha
  have ha' : 2 ≤ a ∧ a ≤ 4 := Finset.mem_Icc.mp ha
  have hlen : c.tags.length = 2 * a := by
    have h1 := congrArg List.length c.valid.tags_eq
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, Finset.card_range] at h1
    exact h1
  have hsize : (SKSharp.jointTree (c.v, c.p)).size = 3*h+3 := by
    simp only [SKSharp.jointTree, SKSharp.jointPast, SKSharp.Heat.Placement.comb_size,
      List.length_ofFn]
  have hexp : 2*a ≤ 8 := by omega
  have hbase : 2*(3*h+3+2*(2*a)) ≤ 41*(h+1) := by omega
  have hnat := nat_bound (h+1) (by omega)
  refine ⟨?_, ?_⟩
  · have hcount := SKSharp.Heat.Placement.route_count 0 c.tags (SKSharp.jointTree (c.v, c.p))
    rw [hsize, hlen] at hcount
    refine le_trans hcount ?_
    calc (2*(3*h+3+2*(2*a)))^(2*a) ≤ (41*(h+1))^(2*a) := Nat.pow_le_pow_left hbase _
      _ ≤ (41*(h+1))^8 := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ (41*(h+1))^8 * 2^25 := le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)
      _ ≤ 2^(400*(h+1)^2) := hnat
  · intro s n x f R hR t σ
    unfold SKSharp.ShortPanel.coeff
    have hs : 0 < x.D.s ∧ x.D.s ≤ 1/2 := Set.mem_Ioc.mp x.D.floorRange
    have hfin := freeFinite x.D
    have hw := SKSharp.Heat.CompactWeights.ofFree_bounded x.D.s (SKUpper.freeMeasure x.D)
    have hA : ‖x.D.s‖ + (SKUpper.freeMeasure x.D).real Set.univ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos hs.1]
      linarith [hs.2, freeMass_real_le x.D]
    have hA0 : 0 ≤ ‖x.D.s‖ + (SKUpper.freeMeasure x.D).real Set.univ :=
      add_nonneg (norm_nonneg _) MeasureTheory.measureReal_nonneg
    have hm := SKSharp.Heat.Placement.route_coeff_bound hw hR (c.clock t σ)
    rw [hsize, hlen] at hm
    have hb := base_real h a _ hA ha'.2
    have hbnn : 0 ≤ 1 + (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) *
        (‖x.D.s‖ + (SKUpper.freeMeasure x.D).real Set.univ) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) hA0)
    have hone : (1:ℝ) ≤ 41 * ((h:ℝ)+1) := by
      have : (0:ℝ) ≤ (h:ℝ) := Nat.cast_nonneg h
      linarith
    have hmR : ‖R.multiplier (SKSharp.Heat.CompactWeights.ofFree x.D.s (SKUpper.freeMeasure x.D))
        (c.clock t σ)‖ ≤ (41*((h:ℝ)+1))^8 :=
      hm.trans ((pow_le_pow_left₀ hbnn hb _).trans (pow_le_pow_right₀ hone hexp))
    have hF : |R.factor (SKSharp.Heat.CompactWeights.ofFree x.D.s (SKUpper.freeMeasure x.D))
        (c.clock t σ)| ≤ (41*((h:ℝ)+1))^8 := by
      rw [SKSharp.Heat.Placement.Route.factor_eq]
      split_ifs with hal
      · rw [← Real.norm_eq_abs]; exact hmR
      · rw [abs_zero]; exact pow_nonneg (le_trans zero_le_one hone) 8
    have hS : |SKSharp.Heat.Sites.scalarFactor f.Q x.D.profile.val
        (SKSharp.Heat.Sites.pair (none,false) (none,true)) (Finset.range a) (c.tree R t σ)|
        ≤ (2:ℝ)^25 := by
      refine (SKSharp.Heat.Sites.abs_scalarFactor f.Q x.D.profile.val
        (SKSharp.Heat.Sites.pair (none,false) (none,true))
        (fun z => (SKSharp.Heat.Sites.pair_abs _ _ z).le) (Finset.range a) (c.tree R t σ)).trans ?_
      unfold SKSharp.Heat.Sites.cumulantBound
      rw [Finset.card_range]
      exact pow_le_pow_right₀ (by norm_num) ((Nat.pow_le_pow_left (show a + 1 ≤ 5 by omega) 2).trans (by norm_num))
    have hF' := mul_le_mul hF hS (abs_nonneg _) (pow_nonneg (le_trans zero_le_one hone) 8)
    have hRr : (41*((h:ℝ)+1))^8 * (2:ℝ)^25 ≤ (2:ℝ)^(400*(h+1)^2) := by
      exact_mod_cast hnat
    rw [abs_mul]
    exact hF'.trans hRr

end SKSharp.Short.Proofs
