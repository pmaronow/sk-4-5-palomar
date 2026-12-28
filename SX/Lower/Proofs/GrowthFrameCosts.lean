module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set

private theorem cost_alg {F n k U m0 B R Cp W : ℝ} (hF : 0 ≤ F) (hn : 0 ≤ n)
    (hnk : n = k + 1) (hm0 : 0 ≤ m0) (hm1 : m0 ≤ 1) (hB : 0 ≤ B) (hR : 0 ≤ R) (hCp : 0 ≤ Cp)
    (hU : U ≤ B * R) (hW : W = F * (n * (B * R))) :
    Cp * (F * (n * U) * m0 + k * W) ≤ Cp * ((n * (n * F)) * B) * R := by
  have hFn : 0 ≤ F * n := mul_nonneg hF hn
  have hBR : 0 ≤ B * R := mul_nonneg hB hR
  have h1 : F * (n * U) * m0 ≤ F * (n * (B * R)) := by
    calc F * (n * U) * m0 = (F * n * m0) * U := by ring
      _ ≤ (F * n * m0) * (B * R) := mul_le_mul_of_nonneg_left hU (mul_nonneg hFn hm0)
      _ ≤ (F * n) * (B * R) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hFn hm1) hBR
      _ = F * (n * (B * R)) := by ring
  have h2 : F * (n * U) * m0 + k * W ≤ n * (F * (n * (B * R))) := by
    rw [hW]
    have h3 : n * (F * (n * (B * R))) = F * (n * (B * R)) + k * (F * (n * (B * R))) := by
      rw [hnk]; ring
    rw [h3]
    exact add_le_add h1 le_rfl
  calc Cp * (F * (n * U) * m0 + k * W) ≤ Cp * (n * (F * (n * (B * R)))) :=
        mul_le_mul_of_nonneg_left h2 hCp
    _ = Cp * ((n * (n * F)) * B) * R := by ring

private theorem small_frame (d L : ℕ) (hL : L ≤ d + 1) :
    SKSharp.Sides.Small d 36 (SKSharp.Heat.Sites.frameFactor (3*L+3)) := by
  have hl8 : SKSharp.Sides.Small d 8 ((3*L+3 : ℕ) : ℝ) :=
    SKSharp.Sides.Small.of_nat (by omega)
  have hl2 : SKSharp.Sides.Small d 8 (((3*L+3 : ℕ) : ℝ) + 2) := by
    have h := SKSharp.Sides.Small.of_nat (d := d) (A := 8) (n := 3*L+5) (by omega)
    have e : ((3*L+5 : ℕ) : ℝ) = ((3*L+3 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [← e]; exact h
  have h4 : SKSharp.Sides.Small d 4 (4:ℝ) := by
    have h := SKSharp.Sides.Small.of_nat (d := d) (A := 4) (n := 4) (by omega)
    simpa only [Nat.cast_ofNat] using h
  have hsq1 : SKSharp.Sides.Small d 16 (((3*L+3 : ℕ) : ℝ) ^ 2) := by
    rw [pow_two]; exact hl8.mul hl8
  have hsq2 : SKSharp.Sides.Small d 16 ((((3*L+3 : ℕ) : ℝ) + 2) ^ 2) := by
    rw [pow_two]; exact hl2.mul hl2
  unfold SKSharp.Heat.Sites.frameFactor
  exact (h4.mul hsq1).mul hsq2

public theorem GrowthFrameCosts : SKSharp.Low.GrowthFrameCostsStatement := by
  intro g A p b
  refine ⟨p + (2 + (2 + 36) + b), ?_⟩
  intro P X geo bills s hs B hB
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  have hr3 : 0 ≤ X.r ^ 3 := pow_nonneg hr.le 3
  have hm0 : 0 ≤ X.χ.real univ := measureReal_nonneg
  have hm1 : X.χ.real univ ≤ 1 := geo.mass_le
  have hsl : s.length ≤ SKSharp.Low.depth s + 1 := by
    unfold SKSharp.Low.depth; omega
  obtain ⟨hU, hBill⟩ := bills s hs
  have hF := small_frame (SKSharp.Low.depth s) s.length hsl
  have hcard1 : Fintype.card (Option (Fin s.length)) = s.length + 1 := by simp
  have hcard2 : Fintype.card (Fin s.length) = s.length := by simp
  have hn1 : SKSharp.Sides.Small (SKSharp.Low.depth s) 2 ((s.length + 1 : ℕ) : ℝ) :=
    SKSharp.Sides.Small.of_nat (by omega)
  have hT := SKSharp.Sides.Small.mul hn1 (SKSharp.Sides.Small.mul hn1 hF)
  have hS := SKSharp.Sides.Small.mul (SKSharp.Sides.Small.paid (SKSharp.Low.depth s) p)
    (SKSharp.Sides.Small.mul hT (SKSharp.Sides.Small.paid (SKSharp.Low.depth s) b))
  dsimp only
  rw [hcard1, hcard2]
  refine ⟨SKSharp.Heat.Sites.frameFactor (SKSharp.Low.growthSize s) *
      (((s.length + 1 : ℕ) : ℝ) * (SKSharp.Sides.price (SKSharp.Low.depth s) b * X.r ^ 3)), ?_, ?_⟩
  · intro i
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hBill B hB i) (Nat.cast_nonneg _)) hF.1
  · unfold SKSharp.Heat.Sites.oldTestCharge
    have hn0 : (0:ℝ) ≤ ((s.length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have key := cost_alg hF.1 hn0 (Nat.cast_succ s.length) hm0 hm1
      (SKSharp.Sides.price_pos (SKSharp.Low.depth s) b).le hr3
      (SKSharp.Sides.price_pos (SKSharp.Low.depth s) p).le hU rfl
    exact key.trans (mul_le_mul_of_nonneg_right hS.2 hr3)

end SKSharp.Lower.Proofs
