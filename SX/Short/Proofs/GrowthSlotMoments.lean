module
public import SX.Short.Statements.GrowthBlocks

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

private theorem clip_abs_aux {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |SKUpper.clip H x| ≤ H := by
  rw [SKUpper.clip, abs_le]
  exact ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hH).trans hH) (min_le_left _ _)⟩

private theorem clipMean_abs_aux (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    |clipMeanAt D H q| ≤ H :=
  SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le D (f := pairClipAt D H q) H
    (fun z => pairClipAt_abs_le D hH q z)

private theorem clippedSlot_abs_aux (D : Trial) {H : ℝ} (hH : 0 < H) (q : Level) (u : ℝ) :
    |(SKUpper.clip H u - clipMeanAt D H q) / H| ≤ 2 := by
  rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
  have h1 := clip_abs_aux hH.le u
  have h2 := clipMean_abs_aux D hH.le q
  have h3 := abs_sub (SKUpper.clip H u) (clipMeanAt D H q)
  linarith

private theorem slot_clip_aux (D : Trial) {H W : ℝ} (hH : 0 < H) (q : Level) (u : ℝ) :
    |SKSharp.shortGrowthSlot D H W true q u| ≤ 2 := by
  unfold SKSharp.shortGrowthSlot
  exact clippedSlot_abs_aux D hH q u

private theorem abs_integral_aux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hμ : IsProbabilityMeasure μ) (f : Ω → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have := hμ
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

private theorem abs_ev_aux {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (g : (JointName w.h → Configuration R.D.N) → ℝ) (C : ℝ)
    (hg : ∀ t, |g t| ≤ C) : |w.ev z g| ≤ C := by
  unfold GrowthInput.ev GrowthInput.law jointExpect CompactTree.namedEval
  exact abs_integral_aux _ (CompactShape.spinLaw_probability _ _ _ _ _) _ C (fun σ => hg _)

private theorem num_facts_aux (p : GrowthSetup) (a : ℕ) :
    0 ≤ UpperFlank.momentConstant p.top p.C * (a:ℝ)^7 ∧
      UpperFlank.momentConstant p.top p.C * (a:ℝ)^7 ≤ GrowthInput.num (p := p) a ∧
      2 ≤ GrowthInput.num (p := p) a := by
  have hK := UpperFlank.momentConstant_pos p.top p.C
  have ha : (0:ℝ) ≤ (a:ℝ)^7 := by positivity
  have h0 : 0 ≤ UpperFlank.momentConstant p.top p.C * (a:ℝ)^7 := mul_nonneg hK.le ha
  unfold GrowthInput.num
  refine ⟨h0, ?_, ?_⟩ <;> linarith

public theorem GrowthSlotMoments : SKSharp.GrowthSlotMomentsStatement := by
  unfold SKSharp.GrowthSlotMomentsStatement SKSharp.GrowthNext
  intro p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N => ?_
  intro R hR
  obtain ⟨hbase, hmarg⟩ := hR
  obtain ⟨⟨hsc, -⟩, -, hmom⟩ := hbase
  obtain ⟨-, -, -, -, -, -, -, -, -, hH, -⟩ := hsc
  unfold SKSharp.growthMarginals at hmarg
  unfold SKSharp.growthMoments at hmom
  unfold SKSharp.growthSlotMoments
  intro w
  rw [ae_all_iff]
  intro i
  filter_upwards [w.domain, hmom (w.u i) (w.active i)] with z hz hzm
  intro a ha hN
  obtain ⟨h0, hle, h2⟩ := num_facts_aux p a
  by_cases hfl : w.flag i = true
  ·
    have hO : ∀ t, |w.oldSlot z i t| ≤ 2 := by
      intro t
      simp only [GrowthInput.oldSlot, GrowthInput.slot, hfl]
      exact slot_clip_aux R.D hH _ _
    have hP : ∀ t, |w.newSlot z i t| ≤ 2 := by
      intro t
      simp only [GrowthInput.newSlot, GrowthInput.slot, hfl]
      exact slot_clip_aux R.D hH _ _
    refine ⟨?_, ?_⟩
    · have h1 := abs_ev_aux w z (fun t => |w.oldSlot z i t| ^ a) (2 ^ a) (fun t => by
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hO t) a)
      exact (le_abs_self _).trans (h1.trans (pow_le_pow_left₀ (by norm_num) h2 a))
    · have h1 := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le R.D
        (f := fun t => |w.newSlot z i t| ^ a) (2 ^ a) (fun t => by
          rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hP t) a)
      exact (le_abs_self _).trans (h1.trans (pow_le_pow_left₀ (by norm_num) h2 a))
  ·
    have hF : w.flag i = false := by simpa using hfl
    have hO' : ∀ t, w.oldSlot z i t = w.charge z i t / R.W := fun t => by
      simp [GrowthInput.oldSlot, GrowthInput.slot, SKSharp.shortGrowthSlot, hF]
    have hEV : w.ev z (fun t => |w.oldSlot z i t| ^ a)
        = w.ev z (fun t => |w.charge z i t / R.W| ^ a) := by
      simp only [hO']
    have hcomp := hzm a ha hN
    refine ⟨?_, ?_⟩
    · exact le_trans (le_of_eq (hEV.trans (hmarg w z hz i a)))
        (le_trans hcomp.1 (pow_le_pow_left₀ h0 hle a))
    · refine le_trans (le_of_eq ?_) (le_trans hcomp.2 (pow_le_pow_left₀ h0 hle a))
      congr 1
      funext t
      simp [GrowthInput.newSlot, GrowthInput.slot, SKSharp.shortGrowthSlot, hF]

end SKSharp.Short.Proofs
