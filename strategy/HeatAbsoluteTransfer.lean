module
public import HeatYoungExpansion

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in

theorem normalizedW_abs (hn : 0<n) (hα : P.alpha≠0)
    (F : (O → Configuration n) → ℝ)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w|≤1)
    {base B : P.MarkTree O} (hBase : valid P.rootIndex ∅ base) (hLive : Live P.rootIndex base)
    {A : Labels} (hReach : Reach P.rootIndex (tags marks A) base B)
    (b : Bool) (U : Labels) {ζ : ℝ} (hζ : ζ∈I) {q : ℕ}
    (hq : leaves P.rootIndex B ≤ q) :
    let Z := P.normalizer (O := O) 1
    |Z⁻¹ * P.W F L b A U B ζ| ≤
      partitionLoss P.scalarRate q * P.normalizedPower (fun w => |F w|) A (fun _ => 1) B := by
  let Z := P.normalizer (O := O) 1
  let H w := |F w|
  let G := P.powerTest H A (fun _ => 1) B
  have hG : ∀ a, 0≤G a := P.powerTest_nonneg H (fun _ => abs_nonneg _) A _ B
  have hTest : ∀ a, |P.markedJointTest F L b A U B a| ≤ G a := by
    intro a
    let z := oldReadOn (active A) a
    let γ := fun i => P.restPair B i (fun x => restConfiguration (readAssignment a x))
    let e := lastPart L b U (fun x => readAssignment a x (Fin.last n))
    change |(F z*(∏ i ∈ A, γ i))*e| ≤ G a
    rw [abs_mul,abs_mul]
    have he : |e|≤1 := abs_lastPart L b U _ le_rfl hL
    refine (mul_le_of_le_one_right (by positivity) he).trans_eq ?_
    unfold G powerTest H z γ
    simp only [pow_one,Finset.abs_prod]
  have h₀ := P.one_jointValue_abs_le hTest ζ B
  have h₁ := P.jointValue_transfer_valid hn hα (reach_valid hBase hReach) (hReach.live hLive) G hG hζ
  have hLoss : partitionLoss P.scalarRate (leaves P.rootIndex B) ≤ partitionLoss P.scalarRate q := by
    unfold partitionLoss
    apply Real.exp_le_exp.mpr
    gcongr
    exact P.scalarRate_nonneg
  have h₂ := mul_le_mul_of_nonneg_right hLoss (P.one_jointValue_nonneg hG 1 B)
  have hZ : 0<Z := Cascade.rootNormalizer_pos _ _
  have hh := mul_le_mul_of_nonneg_left (h₀.trans (h₁.trans h₂)) (inv_nonneg.mpr hZ.le)
  change |Z⁻¹ * _| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hZ.le)]
  exact hh.trans_eq (mul_left_comm _ _ _)

end SKRow.Schedule
end
end SKSharp.Heat
