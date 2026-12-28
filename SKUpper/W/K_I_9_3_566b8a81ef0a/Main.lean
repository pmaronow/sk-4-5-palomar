module
public import SKUpper.Statements.I.TwoSecantBudget
public import SKUpper.Statements.I.OrdinaryShell
public import QuantitativePaper.VectorMeasureMinimizer
public import QuantitativePaper.VectorInterpolationDefect

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace SKUpper

private theorem defect_nonneg' (D : Trial) : 0 ≤ defect D := by
  unfold defect
  exact QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)

private theorem defect_le_four' (D : Trial) : defect D ≤ 4 := by
  letI : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hbound (q : Level) := QuantitativePaper.vectorConditionalReplicaDefect_bounds
    D.positiveSize D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hi := integral_mono_of_nonneg (μ := freeMeasure D)
    (Eventually.of_forall fun q => (hbound q).1) (integrable_const (4 : ℝ))
    (Eventually.of_forall fun q => (hbound q).2)
  change defect D ≤ _ at hi
  rw [integral_const, Measure.real, freeMeasure,
    QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2]), smul_eq_mul] at hi
  linarith [D.floorRange.1]

private theorem ordinary_atProfile_exists' (D : Trial) :
    ∃ μ : Profile D.s, Ordinary (atProfile D μ) := by
  have hs : D.s ≤ 1 := by linarith [D.floorRange.2]
  obtain ⟨ν, hν, hmin⟩ := QuantitativePaper.exists_vectorMeasure_minimizer
    D.N D.positiveSize D.β (oldTime D) D.s (oldTimeBound D) hs
  let μ : Profile D.s := ⟨ν, hν⟩
  refine ⟨μ, ?_⟩
  intro η
  change fieldFunctional D.N D.β D.ρ D.s μ.val ≤
    fieldFunctional D.N D.β D.ρ D.s η.val
  exact hmin η.val η.property

private theorem baseDefect_half' (N : ℕ) (β ρ : ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hρ : 0 < ρ) :
    baseDefect N β (ρ / 2) = (2 : ℝ) ^ (2 / 3 : ℝ) * baseDefect N β ρ := by
  have hM : 0 < clockMass N β ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr hN) (mul_pos (sq_pos_of_pos hβ) hρ)
  have hhalf : clockMass N β (ρ / 2) = clockMass N β ρ / 2 := by
    unfold clockMass fieldSpeed
    ring
  unfold baseDefect
  rw [hhalf, Real.div_rpow (le_of_lt hM) (by norm_num) (-(2 / 3 : ℝ)),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (2 / 3 : ℝ)]
  rw [div_eq_mul_inv, inv_inv]
  ring

private theorem scheduled_scale_bounds' (N N₀ : ℕ) (β ρ s : ℝ)
    (hN : 2 ≤ N) (hβ : 1 < β) (hρ : 0 < ρ) (hρupper : ρ ≤ stableStart N)
    (hs : s = scheduledFloor N β) :
    s ^ 5 ≤ baseDefect N β ρ ∧
      (N : ℝ)⁻¹ ^ 2 ≤ β ^ (4 / 3 : ℝ) * baseDefect N β ρ := by
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNr
  have hNnonneg : 0 ≤ (N : ℝ) := le_trans (by norm_num) hNr
  have hβp : 0 < β := lt_trans zero_lt_one hβ
  have hβn : 0 ≤ β := hβp.le
  have hMpos : 0 < clockMass N β ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (sq_pos_of_pos hβp) hρ)
  have hMupper : clockMass N β ρ ≤ β ^ 2 * (N : ℝ) ^ (5 / 6 : ℝ) := by
    have hρ' : ρ ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := hρupper
    have hq : (N : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) = (N : ℝ) ^ (5 / 6 : ℝ) := by
      rw [show (5 / 6 : ℝ) = 1 + -(1 / 6 : ℝ) by norm_num, Real.rpow_add hNp,
        Real.rpow_one]
    unfold clockMass fieldSpeed
    calc
      (N : ℝ) * (β ^ 2 * ρ) ≤ (N : ℝ) * (β ^ 2 * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ' (sq_nonneg β)) hNnonneg
      _ = β ^ 2 * (N : ℝ) ^ (5 / 6 : ℝ) := by
        rw [← hq]
        ring
  have hβpow : (β ^ 2) ^ (-(2 / 3 : ℝ)) = β ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_two β, ← Real.rpow_mul hβn]
    norm_num
  have hNpow : ((N : ℝ) ^ (5 / 6 : ℝ)) ^ (-(2 / 3 : ℝ)) =
      (N : ℝ) ^ (-(5 / 9 : ℝ)) := by
    rw [← Real.rpow_mul (x := (N : ℝ)) hNnonneg (5 / 6 : ℝ) (-(2 / 3 : ℝ))]
    norm_num
  have hBpow : (β ^ 2 * (N : ℝ) ^ (5 / 6 : ℝ)) ^ (-(2 / 3 : ℝ)) =
      β ^ (-(4 / 3 : ℝ)) * (N : ℝ) ^ (-(5 / 9 : ℝ)) := by
    rw [Real.mul_rpow (sq_nonneg β) (Real.rpow_nonneg hNnonneg _), hβpow, hNpow]
  have hbase : (β ^ 2 * (N : ℝ) ^ (5 / 6 : ℝ)) ^ (-(2 / 3 : ℝ)) ≤
      baseDefect N β ρ := by
    unfold baseDefect
    exact Real.rpow_le_rpow_of_nonpos hMpos hMupper (by norm_num)
  have hs5 : s ^ 5 = (N : ℝ) ^ (-(4 / 5 : ℝ)) * β ^ (-(5 : ℝ)) := by
    rw [hs]
    unfold scheduledFloor scheduledTilt
    rw [div_pow]
    have hp : ((N : ℝ) ^ (-(4 / 25 : ℝ))) ^ 5 =
        (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hNnonneg (-(4 / 25 : ℝ)) 5]
      norm_num
    have hβinv : (β ^ 5)⁻¹ = β ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_natCast β 5]
      exact (Real.rpow_neg hβn (5 : ℝ)).symm
    rw [hp, div_eq_mul_inv, hβinv]
  have hβexp : β ^ (-(5 : ℝ)) ≤ β ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hβ) (by norm_num)
  have hNexp : (N : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (N : ℝ) ^ (-(5 / 9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hsbound : s ^ 5 ≤ baseDefect N β ρ := by
    calc
      s ^ 5 = (N : ℝ) ^ (-(4 / 5 : ℝ)) * β ^ (-(5 : ℝ)) := hs5
      _ ≤ (N : ℝ) ^ (-(5 / 9 : ℝ)) * β ^ (-(4 / 3 : ℝ)) :=
        mul_le_mul hNexp hβexp (Real.rpow_nonneg hβn _) (Real.rpow_nonneg hNnonneg _)
      _ = β ^ (-(4 / 3 : ℝ)) * (N : ℝ) ^ (-(5 / 9 : ℝ)) := by ring
      _ = (β ^ 2 * (N : ℝ) ^ (5 / 6 : ℝ)) ^ (-(2 / 3 : ℝ)) := hBpow.symm
      _ ≤ baseDefect N β ρ := hbase
  have hNexp' : (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(5 / 9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hcancel : β ^ (4 / 3 : ℝ) * β ^ (-(4 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hβp (4 / 3 : ℝ) (-(4 / 3 : ℝ))]
    norm_num
  have hNbound : (N : ℝ)⁻¹ ^ 2 ≤ β ^ (4 / 3 : ℝ) * baseDefect N β ρ := by
    have hpow : (N : ℝ)⁻¹ ^ 2 = (N : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hNnonneg, Real.rpow_two, inv_pow]
    rw [hpow]
    calc
      (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(5 / 9 : ℝ)) := hNexp'
      _ = (β ^ (4 / 3 : ℝ) * β ^ (-(4 / 3 : ℝ))) * (N : ℝ) ^ (-(5 / 9 : ℝ)) := by
        rw [hcancel]
        ring
      _ = β ^ (4 / 3 : ℝ) *
          (β ^ (-(4 / 3 : ℝ)) * (N : ℝ) ^ (-(5 / 9 : ℝ))) := by ring
      _ = β ^ (4 / 3 : ℝ) *
          (β ^ 2 * (N : ℝ) ^ (5 / 6 : ℝ)) ^ (-(2 / 3 : ℝ)) := by rw [hBpow]
      _ ≤ β ^ (4 / 3 : ℝ) * baseDefect N β ρ :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hβn _)
  exact ⟨hsbound, hNbound⟩

private theorem small_size_base_factor' (N N₀ : ℕ) (β ρ : ℝ)
    (hN : 2 ≤ N) (hN₀ : 2 ≤ N₀) (hNsmall : N < N₀)
    (hβ : 0 < β) (hρ : 0 < ρ) (hρupper : ρ ≤ 1) :
    4 ≤ 4 * (β ^ 2 * (N₀ : ℝ)) ^ (2 / 3 : ℝ) * baseDefect N β ρ := by
  have hNr : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hNsmall.le
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN0pos : 0 < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hBpos : 0 < β ^ 2 * (N₀ : ℝ) := mul_pos (sq_pos_of_pos hβ) hN0pos
  have hMpos : 0 < clockMass N β ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos hNpos (mul_pos (sq_pos_of_pos hβ) hρ)
  have hMupper : clockMass N β ρ ≤ β ^ 2 * (N₀ : ℝ) := by
    unfold clockMass fieldSpeed
    calc
      (N : ℝ) * (β ^ 2 * ρ) ≤ (N : ℝ) * β ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hNpos)
        calc
          β ^ 2 * ρ ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left hρupper (sq_nonneg β)
          _ = β ^ 2 := by ring
      _ ≤ (N₀ : ℝ) * β ^ 2 := mul_le_mul_of_nonneg_right hNr (sq_nonneg β)
      _ = β ^ 2 * (N₀ : ℝ) := by ring
  have hbase : (β ^ 2 * (N₀ : ℝ)) ^ (-(2 / 3 : ℝ)) ≤ baseDefect N β ρ := by
    unfold baseDefect
    exact Real.rpow_le_rpow_of_nonpos hMpos hMupper (by norm_num)
  have hcancel : (β ^ 2 * (N₀ : ℝ)) ^ (2 / 3 : ℝ) *
      (β ^ 2 * (N₀ : ℝ)) ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hBpos (2 / 3 : ℝ) (-(2 / 3 : ℝ))]
    norm_num
  calc
    4 = 4 * ((β ^ 2 * (N₀ : ℝ)) ^ (2 / 3 : ℝ) *
        (β ^ 2 * (N₀ : ℝ)) ^ (-(2 / 3 : ℝ)) : ℝ) := by rw [hcancel]; ring
    _ ≤ 4 * (β ^ 2 * (N₀ : ℝ)) ^ (2 / 3 : ℝ) * baseDefect N β ρ := by
      have hp : 0 ≤ (β ^ 2 * (N₀ : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hBpos.le _
      nlinarith [mul_le_mul_of_nonneg_left hbase hp]

end SKUpper

open SKUpper

set_option maxHeartbeats 500000

public theorem SKUpper.W.K_I_9_3_566b8a81ef0a.main :
    SKUpper.HalfTimeSecantStatement → SKUpper.RightScalarSecantStatement →
      SKUpper.OrdinaryShellStatement → SKUpper.TwoSecantUniformBudgetStatement := by
  intro halfSecant scalarSecant ordinaryShell β K₀ hβ hK₀
  obtain ⟨Cs, hCs, N₀, hN₀, hShell⟩ := ordinaryShell β hβ
  obtain ⟨Cr, hCr, hScalar⟩ := scalarSecant β hβ
  let A : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  let H : ℝ := Cs * A
  let T : ℝ := (β ^ 2 * (N₀ : ℝ)) ^ (2 / 3 : ℝ)
  let Q₀ : ℝ := H + 4 * T
  let Q : ℝ := Q₀ + 2 * K₀
  let S : ℝ := Cr + β ^ 2 / 4 * (K₀ + Q) + Q + β ^ (4 / 3 : ℝ)
  let C : ℝ := Q₀ + S + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hT : 0 < T := by
    dsimp [T]
    positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hQ₀C : Q₀ ≤ C := by dsimp [C]; linarith [hS]
  have hSC : S ≤ C := by dsimp [C]; linarith [hQ₀]
  refine ⟨C, hC, ?_⟩
  intro D K b hDb hStanding hSize hWindow hAllowance
  rcases hStanding with ⟨hN, hFirstPos, hFirstHard, hHardMid, hMidStable, hStableHalf,
    hTilt, hFloorPos, hFloorHalf, hMass, hInvFloor⟩
  have hρpos : 0 < D.ρ := lt_of_lt_of_le (lt_trans hFirstPos hFirstHard) hWindow.1
  have hρleStable : D.ρ ≤ stableStart D.N := hWindow.2
  have hρleHalf : D.ρ ≤ 1 / 2 := hρleStable.trans hStableHalf
  have htime : D.ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρpos, lt_of_le_of_lt hρleHalf (by norm_num)⟩
  have ht : D.ρ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith [hρleHalf]⟩
  let Htrial := atFieldTime D (D.ρ / 2) ht
  have hSizeβ : D.s = scheduledFloor D.N β := by simpa [hDb] using hSize
  have hBaseBounds := scheduled_scale_bounds' D.N N₀ β D.ρ D.s hN hβ hρpos hρleStable hSizeβ
  have hbaseNonneg : 0 ≤ baseDefect D.N β D.ρ := by
    unfold baseDefect clockMass fieldSpeed
    exact Real.rpow_nonneg (by positivity) _
  have hhalf_bound : ∀ μ : Profile D.s, Ordinary (atProfile Htrial μ) →
      defect (atProfile Htrial μ) ≤ Q₀ * baseDefect D.N β D.ρ := by
    intro μ hOrd
    by_cases hNlarge : N₀ ≤ D.N
    · let X := atProfile Htrial μ
      have hXβ : X.β = β := by simp [X, Htrial, atProfile, atFieldTime, hDb]
      have hXN : N₀ ≤ X.N := by simpa [X, Htrial, atProfile, atFieldTime] using hNlarge
      have hXs : X.s = scheduledFloor X.N β := by
        simpa [X, Htrial, atProfile, atFieldTime] using hSizeβ
      have hXhalf : hardStart X.N / 2 ≤ X.ρ := by
        dsimp [X, Htrial, atProfile, atFieldTime]
        nlinarith [hWindow.1]
      have hwindow := hShell X hXβ hXN hXs
      have hbound := (hwindow.2.2 hXhalf hOrd).2
      have hpad : defect X ≤ paddedDefect X := by
        unfold paddedDefect
        have hp : 0 ≤ (X.N : ℝ)⁻¹ ^ 2 := sq_nonneg _
        linarith
      have hbaseHalf : baseDefect X.N β X.ρ = A * baseDefect D.N β D.ρ := by
        change baseDefect D.N β (D.ρ / 2) = A * baseDefect D.N β D.ρ
        exact baseDefect_half' D.N β D.ρ (by omega) (lt_trans zero_lt_one hβ) hρpos
      have hbound' : defect X ≤ H * baseDefect D.N β D.ρ := by
        calc
          defect X ≤ paddedDefect X := hpad
          _ ≤ Cs * baseDefect X.N β X.ρ := hbound
          _ = H * baseDefect D.N β D.ρ := by rw [hbaseHalf]; dsimp [H]; ring
      have hHbase : 0 ≤ H * baseDefect D.N β D.ρ := mul_nonneg (le_of_lt hH) hbaseNonneg
      exact hbound'.trans (by unfold Q₀; nlinarith)
    · have hNsmall : D.N < N₀ := by omega
      have hfour := defect_le_four' (atProfile Htrial μ)
      have hsmall := small_size_base_factor' D.N N₀ β D.ρ hN hN₀ hNsmall
        (lt_trans zero_lt_one hβ) hρpos (le_trans hρleHalf (by norm_num))
      have hHbase : 0 ≤ H * baseDefect D.N β D.ρ := by
        apply mul_nonneg (le_of_lt hH)
        unfold baseDefect
        exact Real.rpow_nonneg (by
          unfold clockMass fieldSpeed
          positivity) _
      unfold Q₀
      nlinarith
  have hbranch1 : ∀ (ht' : D.ρ / 2 ∈ Icc (0 : ℝ) 1) (μ : Profile D.s),
      Ordinary (atProfile (atFieldTime D (D.ρ / 2) ht') μ) →
        defect (atProfile (atFieldTime D (D.ρ / 2) ht') μ) ≤ C * baseDefect D.N β D.ρ := by
    intro ht' μ hOrd
    have hOrd' : Ordinary (atProfile Htrial μ) := by
      simpa [Htrial, atFieldTime] using hOrd
    have h := hhalf_bound μ hOrd'
    have hb : 0 ≤ baseDefect D.N β D.ρ := by
      unfold baseDefect clockMass fieldSpeed
      exact Real.rpow_nonneg (by positivity) _
    exact h.trans (mul_le_mul_of_nonneg_right hQ₀C hb)
  have hOrdExists := ordinary_atProfile_exists' Htrial
  obtain ⟨μ, hOrd⟩ := hOrdExists
  have hhalfBound := hhalf_bound μ hOrd
  have hsec := halfSecant D b ht μ htime hAllowance hOrd
  have hdefnonneg := defect_nonneg' D
  have hStandingOrig : Standing K D.N := by
    exact ⟨hN, hFirstPos, hFirstHard, hHardMid, hMidStable, hStableHalf, hTilt,
      hFloorPos, hFloorHalf, hMass, hInvFloor⟩
  refine ⟨hbranch1, ?_⟩
  intro hbsmall
  have hdefD : defect D ≤ Q * baseDefect D.N β D.ρ := by
    have h2b : 2 * b ^ 2 ≤ 2 * (K₀ * baseDefect D.N β D.ρ) :=
      mul_le_mul_of_nonneg_left hbsmall (by norm_num)
    calc
      defect D ≤ defect (atProfile Htrial μ) + 2 * b ^ 2 := hsec
      _ ≤ Q₀ * baseDefect D.N β D.ρ + 2 * b ^ 2 :=
        add_le_add hhalfBound le_rfl
      _ ≤ Q₀ * baseDefect D.N β D.ρ + 2 * (K₀ * baseDefect D.N β D.ρ) :=
        add_le_add le_rfl h2b
      _ = Q * baseDefect D.N β D.ρ := by dsimp [Q]; ring
  have hrhoNonneg : 0 ≤ D.ρ := hρpos.le
  have hrhoLeOne : D.ρ ≤ 1 := D.timeRange.2
  have honeMinus : 0 ≤ 1 - D.ρ := by linarith [D.timeRange.2]
  have hKbase : 0 ≤ K₀ * baseDefect D.N β D.ρ := mul_nonneg hK₀ hbaseNonneg
  have hQbase : 0 ≤ Q * baseDefect D.N β D.ρ := mul_nonneg (le_of_lt hQ) hbaseNonneg
  have hterms : D.ρ * b ^ 2 + (1 - D.ρ) * defect D ≤
      (K₀ + Q) * baseDefect D.N β D.ρ := by
    have hfirst : D.ρ * b ^ 2 ≤ K₀ * baseDefect D.N β D.ρ := by
      calc
        D.ρ * b ^ 2 ≤ D.ρ * (K₀ * baseDefect D.N β D.ρ) :=
          mul_le_mul_of_nonneg_left hbsmall hrhoNonneg
        _ ≤ K₀ * baseDefect D.N β D.ρ := by
          calc
            D.ρ * (K₀ * baseDefect D.N β D.ρ) ≤ 1 * (K₀ * baseDefect D.N β D.ρ) :=
              mul_le_mul_of_nonneg_right hrhoLeOne hKbase
            _ = K₀ * baseDefect D.N β D.ρ := by ring
    have hsecond : (1 - D.ρ) * defect D ≤ Q * baseDefect D.N β D.ρ := by
      calc
        (1 - D.ρ) * defect D ≤ (1 - D.ρ) * (Q * baseDefect D.N β D.ρ) := by
          exact mul_le_mul_of_nonneg_left hdefD honeMinus
        _ ≤ Q * baseDefect D.N β D.ρ := by
          calc
            (1 - D.ρ) * (Q * baseDefect D.N β D.ρ) ≤
                1 * (Q * baseDefect D.N β D.ρ) :=
              mul_le_mul_of_nonneg_right (by linarith [hrhoNonneg]) hQbase
            _ = Q * baseDefect D.N β D.ρ := by ring
    nlinarith
  have hscalarD : scalarExcess β D.profile.val ≤
      (Cr + β ^ 2 / 4 * (K₀ + Q)) * baseDefect D.N β D.ρ := by
    have hRight := hScalar D K b hDb hStandingOrig hSize hρpos hAllowance
    have hRight' : scalarExcess β D.profile.val ≤
        Cr * D.s ^ 5 + β ^ 2 / 4 * (D.ρ * b ^ 2 + (1 - D.ρ) * defect D) := by
      rw [hDb] at hRight
      exact hRight
    calc
      scalarExcess β D.profile.val ≤ Cr * D.s ^ 5 +
          β ^ 2 / 4 * (D.ρ * b ^ 2 + (1 - D.ρ) * defect D) := hRight'
      _ ≤ Cr * baseDefect D.N β D.ρ +
          β ^ 2 / 4 * ((K₀ + Q) * baseDefect D.N β D.ρ) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hBaseBounds.1 (le_of_lt hCr)
        · exact mul_le_mul_of_nonneg_left hterms (by positivity)
      _ = (Cr + β ^ 2 / 4 * (K₀ + Q)) * baseDefect D.N β D.ρ := by ring
  have hpadD : paddedDefect D ≤ (Q + β ^ (4 / 3 : ℝ)) * baseDefect D.N β D.ρ := by
    unfold paddedDefect
    have hNterm := hBaseBounds.2
    calc
      defect D + (D.N : ℝ)⁻¹ ^ 2 ≤ Q * baseDefect D.N β D.ρ +
          β ^ (4 / 3 : ℝ) * baseDefect D.N β D.ρ := add_le_add hdefD hNterm
      _ = (Q + β ^ (4 / 3 : ℝ)) * baseDefect D.N β D.ρ := by ring
  have hsum : scalarExcess β D.profile.val + paddedDefect D ≤
      S * baseDefect D.N β D.ρ := by
    calc
      scalarExcess β D.profile.val + paddedDefect D ≤
          (Cr + β ^ 2 / 4 * (K₀ + Q)) * baseDefect D.N β D.ρ +
            (Q + β ^ (4 / 3 : ℝ)) * baseDefect D.N β D.ρ := add_le_add hscalarD hpadD
      _ = S * baseDefect D.N β D.ρ := by dsimp [S]; ring
  exact hsum.trans (mul_le_mul_of_nonneg_right hSC hbaseNonneg)
