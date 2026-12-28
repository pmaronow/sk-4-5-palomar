module
public import SX.Short.Statements.Readout

namespace SKSharp.Short.Proofs

public theorem ShortPrimitiveUse : SKSharp.ShortPrimitiveUseStatement := by
  intro hP s
  obtain ⟨L, G, _, _, hfam⟩ :=
    hP s.beta s.K s.B s.top s.C s.Cw s.Q s.Cv s.interior s.c s.cw s.q s.cv
  unfold SKSharp.ShortBandFamily at hfam
  refine Filter.eventually_atTop.2 ⟨⌈L⌉₊ + ⌈G⌉₊, fun k hk => ?_⟩
  have hkL : L ≤ (k:ℝ) :=
    le_trans (Nat.le_ceil L) (by exact_mod_cast (show ⌈L⌉₊ ≤ k by omega))
  have hkG : G ≤ (k:ℝ) :=
    le_trans (Nat.le_ceil G) (by exact_mod_cast (show ⌈G⌉₊ ≤ k by omega))
  have hX : (0:ℝ) ≤ SKSharp.shortSeedConstant (4*(k:ℝ)) k := by
    unfold SKSharp.shortSeedConstant
    positivity
  have hC : G ≤ SKSharp.shortMeanC k := by
    unfold SKSharp.shortMeanC
    have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith
  filter_upwards [hfam] with n hn
  intro x hkA f
  have hM : 0 ≤ x.M := by
    unfold ShortCase.M SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) f.ht.1.le)
  have hout := hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty x.controls x.delta
    (hkL.trans hkA)
    (by
      have hN : x.O.N = n := x.time.1
      have h := x.cap
      rw [hN] at h
      have hN' : (SKUpper.atProfile x.O x.μ).N = n := x.time.1
      rw [hN']
      exact h)
    (by
      have hN : x.O.N = n := x.time.1
      have h := x.poly
      rw [hN] at h
      have hN' : (SKUpper.atProfile x.O x.μ).N = n := x.time.1
      rw [hN']
      exact h)
    x.i x.high x.band x.near x.U x.coarse x.geometry
  obtain ⟨P, meas, bdd, bv, price, read⟩ := hout f.m f.hm f.size f.ht f.hc
  have hpow : 0 ≤ x.M ^ (-(2/3:ℝ)) := Real.rpow_nonneg hM _
  exact ⟨P, ⟨meas, bdd, bv, price.trans (mul_le_mul_of_nonneg_right hC hpow)⟩,
    fun p hp => read p hp⟩

end SKSharp.Short.Proofs
