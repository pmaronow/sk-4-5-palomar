module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open SKSharp SKSharp.Mean

private theorem icc_two_four_sum (g : ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 2 4, g a = g 2 + g 3 + g 4 := by
  have hset : Finset.Icc (2:ℕ) 4 = {2, 3, 4} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

public theorem MeanIdentity : SKSharp.Mean.IdentityStatement := by
  unfold SKSharp.Mean.IdentityStatement
  intro hnorm s n x f P hP p hp hS h3
  have hN := hnorm x.D f.m f.hm f.size f.ht f.hc x.geometry.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hfree⟩ := hN
  have hsd := (hfree p hp.2).2.2.2
  have hPp := hP p hp
  simp only [icc_two_four_sum] at hPp
  obtain ⟨-, -, -, -, h0, h1, h2, -⟩ := hS
  unfold SKSharp.UpperFlank.earlyCorrectedMean
  simp only [SKSharp.ShortFrame.meanL, SKSharp.ShortFrame.meanU, SKSharp.ShortFrame.meanC,
    SKSharp.ShortFrame.meanHigh, SKSharp.ShortFrame.meanRest, Fin.sum_univ_eight]
  norm_num
  linarith [hsd, hPp, h0, h1, h2, h3]

end SKSharp.Short.Proofs
