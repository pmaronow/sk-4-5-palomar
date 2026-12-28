module
public import SX.Short.Statements.GrowthBlocks
public import UShortProductMoments

namespace SKSharp.Short.Proofs

open MeasureTheory
open SKUpper QuantitativePaper

private theorem momentBound_of_finite {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P] (F : Ω → ℝ)
    (p : ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∫ ω, |F ω| ^ p ∂P ≤ B ^ p) :
    SKSharp.MomentBound P p F B := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun ω => |F ω|).bddAbove
  refine ⟨memLp_top_of_bound (measurable_of_countable F).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => ?_), hB, h⟩
  have h1 : |F ω| ≤ C := hC (Set.mem_range_self ω)
  simpa [Real.norm_eq_abs] using h1

private theorem prod_moment_omega {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type}
    (s : Finset ι) (X : ι → Ω → ℝ) (k e : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (he : k * s.card ≤ e) (hX : ∀ i ∈ s, ∫ ω, |X i ω| ^ e ∂P ≤ U ^ e) :
    ∫ ω, |∏ i ∈ s, X i ω| ^ k ∂P ≤ U ^ (k * s.card) := by
  have hM : ∀ i ∈ s, SKSharp.MomentBound P (k * s.card) (X i) U := fun i hi =>
    (momentBound_of_finite P (X i) e U hU (hX i hi)).lower he
  exact SKSharp.UpperFlank.product_moment_bound P k hM

private theorem jointExpect_prod_bound {j : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (x : SKSharp.JointTimes j) {ι : Type} (s : Finset ι) (g : ι → SKSharp.JointTest j D.N)
    (k e : ℕ) (U : ℝ) (hU : 0 ≤ U) (he : k * s.card ≤ e)
    (hX : ∀ i ∈ s, SKSharp.jointExpect D ht (SKSharp.jointTree x) (fun t => |g i t| ^ e)
      ≤ U ^ e) :
    SKSharp.jointExpect D ht (SKSharp.jointTree x) (fun t => |∏ i ∈ s, g i t| ^ k)
      ≤ U ^ (k * s.card) := by
  let t := (SKSharp.Heat.CompactShape.shapeOf (SKSharp.jointTree x)).1
  let _ := SKSharp.Heat.CompactShape.outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure (SKSharp.Heat.CompactShape.spinLaw
      (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s t
      (SKSharp.Heat.CompactShape.shapeOf (SKSharp.jointTree x)).2) :=
    SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _
  unfold SKSharp.jointExpect SKSharp.Heat.CompactTree.namedEval at *
  refine prod_moment_omega (SKSharp.Heat.CompactShape.spinLaw
      (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s t
      (SKSharp.Heat.CompactShape.shapeOf (SKSharp.jointTree x)).2) s _ k e U hU he ?_
  intro i hi
  exact hX i hi

private theorem abs_jointExpect_le {j : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (x : SKSharp.JointTimes j) (g : SKSharp.JointTest j D.N) :
    |SKSharp.jointExpect D ht (SKSharp.jointTree x) g|
      ≤ SKSharp.jointExpect D ht (SKSharp.jointTree x) (fun t => |g t| ^ 1) := by
  unfold SKSharp.jointExpect SKSharp.Heat.CompactTree.namedEval
  simp only [pow_one]
  exact abs_integral_le_integral_abs

private theorem card_range_eq {h : ℕ} (i l : ℕ) (hl : l ≤ h) :
    (Finset.univ.filter fun j : Fin h => i ≤ j.val ∧ j.val < l).card = l - i := by
  rw [← Nat.card_Ico i l]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ico]
    exact hj
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    refine ⟨⟨b, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hb

private theorem num_nonneg' {p : SKSharp.GrowthSetup} (u : ℕ) :
    0 ≤ SKSharp.GrowthInput.num (p := p) u := by
  unfold SKSharp.GrowthInput.num
  have hc := SKSharp.UpperFlank.momentConstant_pos p.top p.C
  have h7 : (0:ℝ) ≤ (u:ℝ) ^ 7 := by positivity
  have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc.le) h7
  linarith

private theorem num_mono' {p : SKSharp.GrowthSetup} {a b : ℕ} (h : a ≤ b) :
    SKSharp.GrowthInput.num (p := p) a ≤ SKSharp.GrowthInput.num (p := p) b := by
  unfold SKSharp.GrowthInput.num
  have hc := SKSharp.UpperFlank.momentConstant_pos p.top p.C
  have h7 : (a:ℝ) ^ 7 ≤ (b:ℝ) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 7
  have h2 : (0:ℝ) ≤ 2 * SKSharp.UpperFlank.momentConstant p.top p.C :=
    mul_nonneg (by norm_num) hc.le
  have := mul_le_mul_of_nonneg_left h7 h2
  linarith

public theorem GrowthProducts : SKSharp.GrowthProductsStatement := by
  intro p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N => ?_
  intro R hF
  obtain ⟨hBase, hSlot⟩ := hF
  obtain ⟨-, hOrdMoments⟩ := hBase
  have hOrd := hOrdMoments.1
  dsimp only [SKSharp.growthOrders] at hOrd
  have hOrd7 := hOrd.2.2.2.2.2.2
  intro w
  filter_upwards [hSlot w] with z hz
  intro i l hil hlh
  dsimp only
  have hh : w.h = R.m + w.seed := rfl
  have hseed : w.seed ≤ 2 := by
    rcases w.kind with h2 | ⟨h2, -⟩ <;> omega
  have hordR : 2 * (R.m + 2) ≤ R.order := Nat.mul_le_mul_right _ (by omega)
  have hm4 : 2 * (2 * (l - i)) ≤ 20 * R.order + 2 * R.tailOrder + 16384 := by omega
  have hcard : (w.range i l).card = l - i := card_range_eq (h := w.h) i l hlh
  have hX : ∀ m ∈ w.range i l, SKSharp.jointExpect R.D w.ht.1 (SKSharp.jointTree (w.times z))
      (fun t => |w.oldSlot z m t| ^ (2 * (l - i)))
      ≤ (SKSharp.GrowthInput.num (p := p) w.degree) ^ (2 * (l - i)) := by
    intro m hm
    have hpos : 0 < l - i := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨m, hm⟩
    have ha := (hz m (2 * (l - i)) (by omega)
      (le_trans (Nat.cast_le.mpr hm4) hOrd7)).1
    have hdegLe : 2 * (l - i) ≤ w.degree := by
      show 2 * (l - i) ≤ 2 * (w.h + 1)
      omega
    refine le_trans ha ?_
    exact pow_le_pow_left₀ (num_nonneg' _) (num_mono' hdegLe) _
  set U := SKSharp.GrowthInput.num (p := p) w.degree with hUdef
  have hU : 0 ≤ U := num_nonneg' _
  have hC1 := jointExpect_prod_bound R.D w.ht.1 (w.times z) (w.range i l)
    (fun m => w.oldSlot z m) 1 (2 * (l - i)) U hU (by rw [hcard]; omega) hX
  rw [hcard, one_mul] at hC1
  refine ⟨le_trans (abs_jointExpect_le R.D w.ht.1 (w.times z) _) hC1, ?_⟩
  have hC2 := jointExpect_prod_bound R.D w.ht.1 (w.times z) (w.range i l)
    (fun m => w.oldSlot z m) 2 (2 * (l - i)) U hU (le_of_eq (by rw [hcard])) hX
  rw [hcard] at hC2
  calc w.ev z (fun t => (∏ j ∈ w.range i l, w.oldSlot z j t) ^ 2)
      = w.ev z (fun t => |∏ j ∈ w.range i l, w.oldSlot z j t| ^ 2) := by
        simp only [sq_abs]
    _ ≤ U ^ (2 * (l - i)) := hC2
    _ = (U ^ (l - i)) ^ 2 := by rw [← pow_mul, mul_comm]

end SKSharp.Short.Proofs
