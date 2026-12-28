module
public import SX.Short.Statements.MeanRest
public import HeatUnweightedBirth
public import KPlacementRectangleWeight

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper

private lemma dirac_le {f : Unit → ℝ} {C : ℝ}
    (h : SKSharp.Moving.Majorant (Measure.dirac ()) f C) : f () ≤ C := by
  obtain ⟨g, -, hgC, hg⟩ := h
  have h1 : ∀ᵐ z ∂(Measure.dirac ()), f z ≤ g z := hg.mono fun z hz => hz.2
  have h2 : f () ≤ g () := by simpa using h1
  rw [integral_dirac] at hgC
  linarith

public theorem MeanFifth : SKSharp.Mean.FifthStatement := by
  unfold SKSharp.Mean.FifthStatement
  intro s n x f htr p hF i
  unfold SKSharp.Mean.fifthCap
  unfold SKSharp.Mean.trunc at htr
  obtain ⟨δ, hδ, hTail, hmt, hpt, hpaid⟩ := htr
  have h2N : 2 ≤ x.D.N := by
    have := f.hm
    rw [f.size]
    omega
  have hr0 : 0 < x.r := SKSharp.radius_pos (by omega)
  have hM0 : 0 ≤ x.M := by
    show 0 ≤ (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ)
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) f.ht.1.le)
  have hν : ∀ z, SKUpper.freeMeasure x.D {z} = 0 := fun z =>
    SKSharp.Heat.Placement.trialFree_atomless x.D f.hc.2.2.2.2.1 x.geometry.2.2.1 z
  have hW0 : 0 ≤ x.r ^ (-(1 / 400 : ℝ)) / x.M :=
    div_nonneg (Real.rpow_nonneg hr0.le _) hM0
  have hT : x.r ^ (3 / 100 : ℝ) * (x.r ^ (-(1 / 400 : ℝ)) / x.M) = x.r ^ (11 / 400 : ℝ) / x.M := by
    rw [← mul_div_assoc, ← Real.rpow_add hr0]
    norm_num
  have hKm : ∀ᵐ _z ∂(Measure.dirac ()), SKSharp.Path.replicaMoment x.D p 1 (2 * 0) ≤ 1 := by
    refine ae_of_all _ fun _ => ?_
    have : IsProbabilityMeasure (SKUpper.replicaLaw x.D p) :=
      vectorConditionalReplicaLaw_probability ..
    simp [SKSharp.Path.replicaMoment]
  have hh : ∀ j : Unit, SKSharp.Moving.Majorant (Measure.dirac ())
      (fun _ => SKSharp.Heat.Spine.singletonPaid x.D f.ht.1 p p 1 0 1 (SKSharp.Mean.eighth x))
      (x.r ^ (-(1 / 400 : ℝ)) / x.M) := by
    intro j
    refine ⟨fun _ => x.r ^ (-(1 / 400 : ℝ)) / x.M, integrable_const _, ?_,
      ae_of_all _ fun _ => ⟨?_, ?_⟩⟩
    · simp
    · exact hW0
    · dsimp only
      rw [SKSharp.Heat.Spine.singletonPaid_zero x.D h2N f.ht.1]
      exact hpaid
  have hMaj := SKSharp.Heat.Sites.frame_fifth x.D f.hm f.size f.ht f.hc hν hF i () one_pos 0
    zero_le_one hδ (pow_nonneg hr0.le 20) hTail hKm hh
  have hcard : ((Fintype.card Unit : ℕ) : ℝ) = 1 := by simp
  have hreal : (Measure.dirac ()).real univ = 1 := by simp
  have hFF : 0 ≤ SKSharp.Heat.Sites.frameFactor 3 := by
    unfold SKSharp.Heat.Sites.frameFactor
    positivity
  refine le_trans (le_of_eq ?_) (le_trans (dirac_le hMaj) ?_)
  · unfold SKSharp.Heat.Sites.singlePrice
    congr 1
    funext v
    simp [SKSharp.Heat.Spine.localOldRestPower]
  · rw [hcard, hreal]
    have e1 : SKSharp.Heat.Sites.markThreshold x.D δ * (1 * (x.r ^ (-(1 / 400 : ℝ)) / x.M))
        ≤ x.r ^ (3 / 100 : ℝ) * (1 * (x.r ^ (-(1 / 400 : ℝ)) / x.M)) :=
      mul_le_mul_of_nonneg_right hmt (by rw [one_mul]; exact hW0)
    have e3 : x.r ^ (3 / 100 : ℝ) * (1 * (x.r ^ (-(1 / 400 : ℝ)) / x.M))
        = x.r ^ (11 / 400 : ℝ) / x.M := by
      rw [one_mul, hT]
    have e2 : SKSharp.Heat.Sites.priceTail x.D 1 0 (x.r ^ 20) * 1 ≤ x.r ^ 19 := by
      rw [mul_one]
      exact hpt
    have hsum := add_le_add (e1.trans (le_of_eq e3)) e2
    exact mul_le_mul_of_nonneg_left hsum hFF

end SKSharp.Short.Proofs
