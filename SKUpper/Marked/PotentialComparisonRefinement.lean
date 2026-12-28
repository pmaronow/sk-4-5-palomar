module
public import SKUpper.Marked.PotentialComparisonBlock

@[expose] public section
noncomputable section

open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

private theorem finiteStatePotential_refinement_abs_sub_le {m : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) (V : Configuration m → ℝ)
    (q Q : ℕ → Level) (hq : Antitone q) (hQ : Antitone Q)
    (j : ℕ) (e : ℕ → ℕ) (he₀ : e 0 = 0)
    (he : ∀ k < j, e k ≤ e (k + 1)) (heq : ∀ k ≤ j, Q (e k) = q k)
    (B : ℝ) (hB : ∀ k < j, rowClockIncrement R (q (k + 1)) (q k) ≤ B)
    (x : FiniteStateField (Configuration m)) :
    let c := fun a : Level => Paper.parisiCDF R.μ a
    |finiteStateGaussianTerminalCascade V (fun i => c (q (i + 1)))
        (fun i => rowGaussianInput R (q (i + 1)) (q i)) j x -
      finiteStateGaussianTerminalCascade V (fun i => c (Q (i + 1)))
        (fun i => rowGaussianInput R (Q (i + 1)) (Q i)) (e j) x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * B * (c (q 0) - c (q j)) := by
  let c := fun a : Level => Paper.parisiCDF R.μ a
  let w := fun i => c (q (i + 1))
  let W := fun i => c (Q (i + 1))
  let L := fun i => rowGaussianInput R (q (i + 1)) (q i)
  let A := fun i => rowGaussianInput R (Q (i + 1)) (Q i)
  let U := finiteStateGaussianTerminalCascade V w L
  let F := finiteStateGaussianTerminalCascade V W A
  let K := ‖rowGaussianEnergy m‖ ^ 2
  have hm : Monotone c := fun _ _ hab => Paper.parisiCDF_monotone _ hab
  have hw (i : ℕ) : 0 ≤ w i := Paper.parisiCDF_nonneg _ _
  have hW (i : ℕ) : 0 ≤ W i := Paper.parisiCDF_nonneg _ _
  have hUL (k : ℕ) : LipschitzWith 1 (U k) :=
    finiteStateGaussianTerminalCascade_lipschitz V w hw L k
  have hFL (k : ℕ) : LipschitzWith 1 (F k) :=
    finiteStateGaussianTerminalCascade_lipschitz V W hW A k
  change |U j x - F (e j) x| ≤ K * B * (c (q 0) - c (q j))
  induction j generalizing x with
  | zero =>
    simp [he₀, U, F, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]
  | succ j ih =>
    let a := q (j + 1)
    let b := q j
    let d := e (j + 1) - e j
    let mass := c a
    let δ := c b - c a
    have hd : e j + d = e (j + 1) := by
      have hh := he j (Nat.lt_succ_self j)
      dsimp [d]
      omega
    have ha : Q (e (j + 1)) = a := heq (j + 1) le_rfl
    have hb : Q (e j) = b := heq j (Nat.le_succ j)
    have hδ (k : ℕ) (hk : k < d) : |W (e j + k) - mass| ≤ δ := by
      have hlo : a ≤ Q (e j + k + 1) := by
        rw [← ha]
        apply hQ
        omega
      have hhi : Q (e j + k + 1) ≤ b := by
        rw [← hb]
        exact hQ (by omega)
      change |c (Q (e j + k + 1)) - c a| ≤ c b - c a
      rw [abs_of_nonneg (sub_nonneg.mpr (hm hlo))]
      exact sub_le_sub_right (hm hhi) _
    let G := finiteStateGaussianStep mass (rowGaussianInput R a b) (F (e j))
    have hblock : |F (e (j + 1)) x - G x| ≤ K * rowClockIncrement R a b * δ := by
      have hh := rowGaussianBlock_mass_abs_sub_le R hc V Q hQ W hW (e j) d mass δ (hw j) hδ x
      change |F (e j + d) x -
        finiteStateGaussianStep mass (rowGaussianInput R (Q (e j + d)) (Q (e j))) (F (e j)) x| ≤
        K * rowClockIncrement R (Q (e j + d)) (Q (e j)) * δ at hh
      rw [hd, ha, hb] at hh
      exact hh
    have hd₀ : 0 ≤ δ := sub_nonneg.mpr (hm (hq (Nat.le_succ j)))
    have hlast : |G x - F (e (j + 1)) x| ≤ K * B * δ := by
      rw [abs_sub_comm]
      exact hblock.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB j (Nat.lt_succ_self j)) (sq_nonneg _)) hd₀)
    have hprev (y : FiniteStateField (Configuration m)) :
        |U j y - F (e j) y| ≤ K * B * (c (q 0) - c b) :=
      ih (fun k hk => he k (hk.trans (Nat.lt_succ_self j)))
        (fun k hk => heq k (hk.trans (Nat.le_succ j)))
        (fun k hk => hB k (hk.trans (Nat.lt_succ_self j))) y
    have hstep := rowGaussianStep_input_abs_sub_le R a b (U j) (F (e j)) (hUL j) (hFL _)
      x mass (hw j) _ hprev
    change |finiteStateGaussianStep mass (rowGaussianInput R a b) (U j) x - F (e (j + 1)) x| ≤
      K * B * (c (q 0) - c a)
    calc
      _ ≤ |finiteStateGaussianStep mass (rowGaussianInput R a b) (U j) x - G x| +
        |G x - F (e (j + 1)) x| := abs_sub_le _ _ _
      _ ≤ K * B * (c (q 0) - c b) + K * B * δ := add_le_add hstep hlast
      _ = _ := by dsimp only [δ]; ring

theorem markedGridPotential_refinement_abs_sub_le {m : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m)
    (q Q : ℕ → Level) (hq : Antitone q) (hQ : Antitone Q)
    (j : ℕ) (e : ℕ → ℕ) (he₀ : e 0 = 0)
    (he : ∀ k < j, e k ≤ e (k + 1)) (heq : ∀ k ≤ j, Q (e k) = q k)
    (B : ℝ) (hB : ∀ k < j, rowClockIncrement R (q (k + 1)) (q k) ≤ B)
    (x : Fin m → ℝ) :
    |markedGridPotential R g q j x - markedGridPotential R g Q (e j) x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * B * (Paper.parisiCDF R.μ (q 0) - Paper.parisiCDF R.μ (q j)) := by
  rw [markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  exact finiteStatePotential_refinement_abs_sub_le R hc (rowEnergy R g 0)
    q Q hq hQ j e he₀ he heq B hB (rowGaussianEnergy m (WithLp.toLp 2 x))

end SKUpper.Marked
