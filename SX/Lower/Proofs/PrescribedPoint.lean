module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

private lemma price_mul_eq (d a b : ℕ) :
    SKSharp.Sides.price d a * SKSharp.Sides.price d b = SKSharp.Sides.price d (a + b) := by
  unfold SKSharp.Sides.price
  rw [← pow_add]
  congr 1
  ring

private lemma price_three (d a b c : ℕ) :
    SKSharp.Sides.price d (a + b + c) =
      SKSharp.Sides.price d a * SKSharp.Sides.price d b * SKSharp.Sides.price d c := by
  rw [price_mul_eq, price_mul_eq]

private lemma price_nonneg' (d C : ℕ) : 0 ≤ SKSharp.Sides.price d C :=
  (SKSharp.Sides.price_pos d C).le

private lemma one_le_price (d C : ℕ) : 1 ≤ SKSharp.Sides.price d C := by
  unfold SKSharp.Sides.price
  exact one_le_pow₀ (by norm_num)

private lemma final_small {p1 p2 p3 r S b X : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hp3 : 0 ≤ p3) (hr : 0 ≤ r) (hS : 0 ≤ S) (hX : X ≤ p3 * (p1 * r * b))
    (hb : b ≤ p2 * r ^ 2) : X ≤ p1 * p2 * p3 * r * (r ^ 2 + S) := by
  have h1 : p1 * r * b ≤ p1 * r * (p2 * r ^ 2) :=
    mul_le_mul_of_nonneg_left hb (mul_nonneg hp1 hr)
  have h2 : p3 * (p1 * r * b) ≤ p3 * (p1 * r * (p2 * r ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 hp3
  have h3 : p3 * (p1 * r * (p2 * r ^ 2)) = p1 * p2 * p3 * r * r ^ 2 := by ring
  have h4 : p1 * p2 * p3 * r * r ^ 2 ≤ p1 * p2 * p3 * r * (r ^ 2 + S) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS)
      (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hp3) hr)
  linarith

private lemma final_cover {p1 p2 p3 r S c b X : ℝ} (hp1 : 0 ≤ p1) (hp2 : 1 ≤ p2)
    (hp3 : 0 ≤ p3) (hr : 0 ≤ r) (hS : 0 ≤ S) (hX : X ≤ p3 * (p1 * r * b))
    (hb : b ≤ c) (hc : c ≤ S) : X ≤ p1 * p2 * p3 * r * (r ^ 2 + S) := by
  have hpr : 0 ≤ p1 * r := mul_nonneg hp1 hr
  have hbS : p1 * r * b ≤ p1 * r * S := mul_le_mul_of_nonneg_left (hb.trans hc) hpr
  have hA : p3 * (p1 * r * b) ≤ p3 * (p1 * r * S) := mul_le_mul_of_nonneg_left hbS hp3
  have hB : p1 * r * S ≤ p1 * r * (r ^ 2 + S) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg r)) hpr
  have hC : p3 * (p1 * r * S) ≤ p3 * (p1 * r * (r ^ 2 + S)) :=
    mul_le_mul_of_nonneg_left hB hp3
  have hq : 0 ≤ p3 * (p1 * r * (r ^ 2 + S)) :=
    mul_nonneg hp3 (mul_nonneg hpr (add_nonneg (sq_nonneg r) hS))
  have hD : p3 * (p1 * r * (r ^ 2 + S)) ≤ p2 * (p3 * (p1 * r * (r ^ 2 + S))) :=
    le_mul_of_one_le_left hq hp2
  have hE : p2 * (p3 * (p1 * r * (r ^ 2 + S))) = p1 * p2 * p3 * r * (r ^ 2 + S) := by ring
  linarith

public theorem PrescribedPoint : SKSharp.Low.PrescribedPointStatement := by
  intro hI hPow hLoc hFrame hCov
  unfold SKSharp.Low.PrescribedPanelStatement SKSharp.Low.Uniform
  intro P
  obtain ⟨C₁, h₁⟩ := hPow hI P
  obtain ⟨C₂, h₂⟩ := hLoc hI P
  obtain ⟨C₃, h₃⟩ := hFrame hI P
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  unfold SKSharp.Low.Along at h₁ h₂ h₃ ⊢
  filter_upwards [h₁, h₂, h₃] with b hb₁ hb₂ hb₃
  filter_upwards [hb₁, hb₂, hb₃] with n hn₁ hn₂ hn₃
  intro X hXb hXn
  have k₁ := hn₁ X hXb hXn
  have k₂ := hn₂ X hXb hXn
  have k₃ := hn₃ X hXb hXn
  have hr : 0 ≤ X.r := by
    unfold SKSharp.Low.Sample.r SKSharp.radius
    positivity
  intro s hs e x hx A hA l hl R hR σ
  obtain ⟨B, hB⟩ := (hCov P X s e).2
  have hnn : ∀ y q z, 0 ≤ X.cover s e y q z := fun y q z => (hB y q z).1
  have hslots : 0 ≤ SKSharp.Low.slots (X.cover s e x) R.freeSlots σ := by
    unfold SKSharp.Low.slots
    exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun z _ => hnn x _ _
  rw [price_three]
  have hRHS := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (price_nonneg' (SKSharp.Low.depth s) C₁)
      (price_nonneg' (SKSharp.Low.depth s) C₂)) (price_nonneg' (SKSharp.Low.depth s) C₃)) hr)
    (add_nonneg (sq_nonneg X.r) hslots)
  have hF := k₃ s hs e x hx A hA l hl R hR σ
  rcases hF with h0 | ⟨hPF, hbd⟩
  · rw [h0, abs_zero]
    exact hRHS
  · rcases k₁ s hs e x hx A hA _ _ hPF with h1 | ⟨b, hb, hpb⟩
    · rw [h1, abs_zero, mul_zero] at hbd
      exact hbd.trans hRHS
    · have hp1 := price_nonneg' (SKSharp.Low.depth s) C₁
      have hp2 := price_nonneg' (SKSharp.Low.depth s) C₂
      have hp2' := one_le_price (SKSharp.Low.depth s) C₂
      have hp3 := price_nonneg' (SKSharp.Low.depth s) C₃
      have hX := hbd.trans (mul_le_mul_of_nonneg_left hpb hp3)
      rcases k₂ s hs e x hx A hA _ _ hPF b hb with hL | ⟨q, hq, z, hz, hqz⟩
      · exact final_small hp1 hp2 hp3 hr hslots hX hL
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
        have hcov_le : X.cover s e x (σ a) (σ c)
            ≤ SKSharp.Low.slots (X.cover s e x) R.freeSlots σ := by
          unfold SKSharp.Low.slots
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun q' => ∑ z' ∈ R.freeSlots.toFinset, X.cover s e x (σ q') (σ z'))
            (fun q' _ => Finset.sum_nonneg fun z' _ => hnn x _ _) ha)
          exact Finset.single_le_sum (f := fun z' => X.cover s e x (σ a) (σ z'))
            (fun z' _ => hnn x _ _) hc
        exact final_cover hp1 hp2' hp3 hr hslots hX hqz hcov_le

end SKSharp.Lower.Proofs
