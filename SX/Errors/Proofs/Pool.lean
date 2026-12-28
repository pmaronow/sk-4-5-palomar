module
public import SX.Errors.Statements.Readout

namespace SKSharp.Errors.Proofs

private theorem pool_affine_identity (pool : Finset ℕ) (hpool : 2 ≤ pool.card)
    (G : Finset ℕ → ℝ) (b t : ℝ) :
    SKSharp.Cavity.poolAverage pool 2 (fun A => b * G A - t) =
      b * SKSharp.Cavity.poolAverage pool 2 G - t := by
  have hpos : ((pool.card.choose 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hpool).ne'
  have hc : ((pool.card.choose 2 : ℕ) : ℝ)⁻¹ * ((pool.card.choose 2 : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ hpos
  unfold SKSharp.Cavity.poolAverage
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_powersetCard, nsmul_eq_mul]
  linear_combination (-t) * hc

public theorem Pool : SKSharp.ErrPoolStatement := by
  unfold SKSharp.ErrPoolStatement
  intro pool hpool f b t z hf
  have hbound : ∀ S ∈ pool.powersetCard 2,
      |b * f (SKSharp.Heat.Sites.combMark S)
          (SKSharp.Heat.Sites.combMark (S.erase (SKSharp.Heat.Sites.combMark S))) - t| ≤ z := by
    intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hne : SKSharp.Heat.Sites.combMark S ≠
        SKSharp.Heat.Sites.combMark (S.erase (SKSharp.Heat.Sites.combMark S)) :=
      (SKSharp.Heat.Sites.combMark_pair hcard).1
    exact hf _ _ hne
  rw [← pool_affine_identity pool hpool
    (fun A => f (SKSharp.Heat.Sites.combMark A)
      (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))) b t]
  exact SKSharp.Cavity.abs_poolAverage_le pool hpool
    (f := fun A => b * f (SKSharp.Heat.Sites.combMark A)
      (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A))) - t) hbound

end SKSharp.Errors.Proofs
