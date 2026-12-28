module
public import SKPortable.Scales

@[expose] public section

noncomputable section

namespace SKPortable.W.K_S_ScaleIdentities_mass_ff2d578eb7ca

theorem main : SKPortable.ScaleMassIdentitiesStatement := by
  dsimp [SKPortable.ScaleMassIdentitiesStatement]
  intro N β t hN hβ ht
  let T := SKPortable.endpointWidth N
  let u := SKPortable.bandScale N t
  let M := SKPortable.clockMass N β t
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT : 0 < T := by
    dsimp [T, SKPortable.endpointWidth]
    positivity
  have hu : 0 < u := by
    dsimp [u, SKPortable.bandScale, SKPortable.hardStart]
    positivity
  have hM : 0 < M := by
    dsimp [M, SKPortable.clockMass]
    positivity
  have hT5 : T ^ 5 = (N : ℝ)⁻¹ := by
    dsimp [T, SKPortable.endpointWidth]
    calc
      ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 5 =
          (N : ℝ) ^ ((-(1 / 5 : ℝ)) * 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
            norm_num
      _ = (N : ℝ) ^ (-1 : ℝ) := by
        rw [show (-(1 / 5 : ℝ)) * 5 = (-1 : ℝ) by norm_num]
      _ = (N : ℝ)⁻¹ := by simp [Real.rpow_neg hn.le]
  have hfirst : M⁻¹ = 4 * (β⁻¹) ^ 2 * T ^ 3 * u := by
    change ((N : ℝ) * (β ^ 2 * t))⁻¹ =
      4 * (β⁻¹) ^ 2 * T ^ 3 * (T ^ 2 / (4 * t))
    field_simp [ne_of_gt hn, ne_of_gt hβ, ne_of_gt ht]
    rw [hT5]
    simp [hn.ne']
  have hcoeff : 4 * (β⁻¹) ^ 2 = 4 / β ^ 2 := by
    field_simp [ne_of_gt hβ]
  have hcube : (T ^ 3) ^ (2 / 3 : ℝ) = T ^ 2 := by
    calc
      (T ^ 3) ^ (2 / 3 : ℝ) = T ^ ((3 : ℝ) * (2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast T 3, ← Real.rpow_mul hT.le]
        congr 1
      _ = T ^ (2 : ℝ) := by
        rw [show (3 : ℝ) * (2 / 3 : ℝ) = (2 : ℝ) by norm_num]
      _ = T ^ 2 := Real.rpow_natCast T 2
  have hbase : SKPortable.baseDefect N β t =
      (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u ^ (2 / 3 : ℝ) := by
    change M ^ (-(2 / 3 : ℝ)) = _
    have hpow := congrArg (fun x : ℝ => x ^ (2 / 3 : ℝ)) hfirst
    rw [hcoeff] at hpow
    have hfac : ((4 / β ^ 2) * T ^ 3 * u) ^ (2 / 3 : ℝ) =
        (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), hcube]
    calc
      M ^ (-(2 / 3 : ℝ)) = (M⁻¹) ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_neg hM.le, Real.inv_rpow hM.le]
      _ = ((4 / β ^ 2) * T ^ 3 * u) ^ (2 / 3 : ℝ) := hpow
      _ = _ := hfac
  have hu13 : u ^ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ) = u := by
    rw [← Real.rpow_add hu (2 / 3 : ℝ) (1 / 3 : ℝ)]
    norm_num [Real.rpow_one]
  have hver : SKPortable.varianceBudget N β t =
      (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u := by
    change SKPortable.baseDefect N β t * u ^ (1 / 3 : ℝ) = _
    rw [hbase]
    calc
      (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u ^ (2 / 3 : ℝ) *
          u ^ (1 / 3 : ℝ) = (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u := by
            rw [mul_assoc, hu13]
      _ = _ := rfl
  exact ⟨hfirst, hbase, hver⟩

end SKPortable.W.K_S_ScaleIdentities_mass_ff2d578eb7ca
