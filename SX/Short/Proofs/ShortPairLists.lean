module
public import SX.Short.Statements.Readout

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open SKSharp.UpperFlank

private theorem radius_nonneg_p (N : ℕ) : 0 ≤ SKSharp.radius N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

private theorem shift_nonneg_p {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (d : ℕ) : 0 ≤ 2 * upperRankShift x.r x.A d := by
  have hA : 0 ≤ x.A := le_trans zero_le_one x.one
  have hr : 0 ≤ x.r := radius_nonneg_p x.D.N
  have hp : 0 ≤ x.A ^ upperShiftExponent := pow_nonneg hA _
  have hs : 0 ≤ upperShift x.r x.A d := by
    unfold upperShift
    exact mul_nonneg (mul_nonneg hr hp) (by positivity)
  have hR : 0 ≤ upperRankShift x.r x.A d := mul_nonneg hA hs
  linarith

private theorem good_p {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    {ζ : Measure Level} [IsFiniteMeasure ζ] {π χ : Measure (Level × Level)}
    (g : SelectedHistoryGeometry ζ π χ x.r x.A x.W x.d 0) :
    ∀ᵐ z ∂χ, pairRank ζ z ∈ Ioo 0 (ζ.real univ) := by
  have hL := shift_nonneg_p x x.d
  filter_upwards [g.goodRanks] with z hz
  have hz' : pairRank ζ z ∈ goodRanks ζ (x.d+1) (fun i => 2*upperRankShift x.r x.A i)
      (upperGrowth x.A 0) (2*upperRankShift x.r x.A x.d) := hz
  have h := (goodRanks_shift hz').1 0 ⟨le_rfl, hL⟩
  simpa using h

private theorem pair_valid_p {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (hcap : x.Caps x.η 0 (2*x.b₀)) {π : Measure (Level × Level)} (hpair : x.Pair π)
    (a b : Bool) (hab : b → a) : (x.pairRun π a b).Valid := by
  obtain ⟨_, hact, hhist⟩ := hpair
  have hdom : x.χ π ≤ π := hhist.dominated
  have hπfin : IsFiniteMeasure π := hact.finite
  have hχfin : IsFiniteMeasure (x.χ π) := isFiniteMeasure_of_le π hdom
  have hspan : ∀ᵐ z ∂(x.χ π), z.2 < z.1 ∧ (z.1:ℝ) - (z.2:ℝ) ≤ x.H ∧
      (varianceMap x.D z.1 : ℝ) - (varianceMap x.D z.2 : ℝ) ≤ x.H ∧
      (freeMeasure x.D).real (Icc z.2 z.1) ≤ x.H :=
    ((hact.pair).filter_mono (ae_mono hdom)).mono fun z hz =>
      ⟨hz.1, hz.2.2.2.1, hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.1⟩
  have hlatest : ∀ᵐ z ∂(x.χ π), rankMark x.η 0 (pairRank x.η z) = z.1 := hhist.latest
  have hgrowth : ShortGrowthList x.η (x.χ π) (pairRank x.η) Prod.snd x.W :=
    { rankMeas := hhist.rankMeas
      markMeas := measurable_snd
      rankDom := hhist.rankMarginal.trans Measure.restrict_le_self
      markDom := hhist.earlierMarginal
      good := good_p (ζ := x.η) x hhist
      linked := hhist.sameBin }
  have hsched : (x.χ π).map (pairRank x.η) ≤ scheduledRankLaw x.η x.r x.A x.d 0 :=
    hhist.rankMarginal
  have hspans : ∀ᵐ z ∂(x.χ π), z.2 ≤ rankMark x.η 0 (pairRank x.η z) ∧
      ((rankMark x.η 0 (pairRank x.η z) : Level) : ℝ) - (z.2 : ℝ) ≤ x.H ∧
      (varianceMap x.D (rankMark x.η 0 (pairRank x.η z)) : ℝ) - (varianceMap x.D z.2 : ℝ) ≤ x.H ∧
      (freeMeasure x.D).real (Icc z.2 (rankMark x.η 0 (pairRank x.η z))) ≤ x.H := by
    filter_upwards [hlatest, hspan] with z hl hz
    obtain ⟨h1, h4, h7, h9⟩ := hz
    rw [hl]
    exact ⟨h1.le, h4, h7, h9⟩
  exact ⟨x.finiteBand, hχfin, ⟨2*x.b₀, hcap⟩, hgrowth, hsched, ⟨fun _ => rfl, hab⟩, hspans⟩

public theorem ShortPairLists : SKSharp.ShortPairListsStatement := by
  unfold SKSharp.ShortPairListsStatement
  intro s n x hcap π hpair a b hab
  exact pair_valid_p x hcap hpair a b hab

end SKSharp.Short.Proofs
