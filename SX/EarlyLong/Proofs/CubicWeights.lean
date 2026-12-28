module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open QuantitativePaper

private theorem cubeW_prod_le {α : Type} (f : α → ℝ) (K : ℝ) (hK : 0 ≤ K) (ds : List α)
    (h : ∀ d ∈ ds, |f d| ≤ K) : |(ds.map f).prod| ≤ K ^ ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have hpow : K ^ (ds.length + 1) = K * K ^ ds.length := by ring
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, hpow]
    exact mul_le_mul (h d (List.mem_cons_self ..)) ih' (abs_nonneg _) hK

private theorem cubeW_prod_le_witness {α : Type} (f : α → ℝ) (K c : ℝ) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (ds : List α) (h : ∀ d ∈ ds, |f d| ≤ K) (w : ∃ d ∈ ds, |f d| ≤ K * c) :
    |(ds.map f).prod| ≤ K ^ ds.length * c := by
  induction ds with
  | nil =>
    obtain ⟨d, hd, -⟩ := w
    simp at hd
  | cons d ds ih =>
    obtain ⟨e, he, hfe⟩ := w
    have hpow : K ^ (ds.length + 1) * c = K * (K ^ ds.length * c) := by ring
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, hpow]
    rcases List.mem_cons.mp he with he1 | he1
    · rw [he1] at hfe
      have hrest := cubeW_prod_le f K hK ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
      calc |f d| * |(ds.map f).prod| ≤ (K * c) * K ^ ds.length :=
            mul_le_mul hfe hrest (abs_nonneg _) (mul_nonneg hK hc)
        _ = K * (K ^ ds.length * c) := by ring
    · have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨e, he1, hfe⟩
      exact mul_le_mul (h d (List.mem_cons_self ..)) ih' (abs_nonneg _) hK

private theorem cubeW_arith_joined (m t c V X : ℝ) (hX : 0 ≤ X) (hc : 0 ≤ c) (hV : 0 ≤ V)
    (hm : |m| ≤ 19 ^ 6 * c) (ht : |t| ≤ 2 ^ 16) :
    |m| * |t| ≤ 19 ^ 6 * (2 ^ 16 + X) * (c + V) := by
  have h1 : (2:ℝ) ^ 16 * c ≤ (2 ^ 16 + X) * (c + V) := by
    nlinarith [mul_nonneg hX hc, mul_nonneg hX hV, mul_nonneg (show (0:ℝ) ≤ 2 ^ 16 by norm_num) hV]
  have h2 : |m| * |t| ≤ (19 ^ 6 * c) * 2 ^ 16 :=
    mul_le_mul hm ht (abs_nonneg _) (mul_nonneg (by norm_num) hc)
  have h3 : (19:ℝ) ^ 6 * (2 ^ 16 * c) ≤ 19 ^ 6 * ((2 ^ 16 + X) * (c + V)) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  nlinarith [h2, h3]

private theorem cubeW_arith_plain (m t c V X : ℝ) (hX : 0 ≤ X) (hc : 0 ≤ c) (hV : 0 ≤ V)
    (hm : |m| ≤ 19 ^ 6) (ht : |t| ≤ X * V) :
    |m| * |t| ≤ 19 ^ 6 * (2 ^ 16 + X) * (c + V) := by
  have h1 : X * V ≤ (2 ^ 16 + X) * (c + V) := by
    nlinarith [mul_nonneg hX hc, mul_nonneg (show (0:ℝ) ≤ 2 ^ 16 by norm_num) hV]
  have h2 : |m| * |t| ≤ 19 ^ 6 * (X * V) :=
    mul_le_mul hm ht (abs_nonneg _) (by norm_num)
  have h3 : (19:ℝ) ^ 6 * (X * V) ≤ 19 ^ 6 * ((2 ^ 16 + X) * (c + V)) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  nlinarith [h2, h3]

private theorem cubeW_arith_first (m t X : ℝ) (hX : 0 ≤ X) (hm : |m| ≤ 19 ^ 6)
    (ht : |t| ≤ 2 ^ 16) : |m| * |t| ≤ 19 ^ 6 * (2 ^ 16 + X) := by
  have h2 : |m| * |t| ≤ 19 ^ 6 * 2 ^ 16 := mul_le_mul hm ht (abs_nonneg _) (by norm_num)
  have h3 : (19:ℝ) ^ 6 * 2 ^ 16 ≤ 19 ^ 6 * (2 ^ 16 + X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  linarith

public theorem CubicWeights : SKSharp.EL.CubicWeightsStatement := by
  unfold SKSharp.EL.CubicWeightsStatement
  intro β hβ s r σ
  unfold SKSharp.EL.CubicRoute.factor

  have hL : ∀ w, |SKSharp.EL.cubeObserved w| ≤ 1 :=
    fun w => le_of_eq (SKSharp.Heat.Sites.pair_abs _ _ w)
  have hOc : 0 ≤ SKSharp.EL.cubeOddCap β := by
    unfold SKSharp.EL.cubeOddCap
    exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hXnn : 0 ≤ SKSharp.Cavity.cumulantMoveCap 3 * SKSharp.EL.cubeOddCap β :=
    mul_nonneg (SKSharp.Cavity.cumulantMoveCap_nonneg 3) hOc
  have hPdef : SKSharp.EL.cubePanelCap β =
      19 ^ 6 * (2 ^ 16 + SKSharp.Cavity.cumulantMoveCap 3 * SKSharp.EL.cubeOddCap β) := rfl
  have hGdef : ∀ z, SKSharp.EL.cubeGain s z =
      SKUpper.cdf s.D z + (SKUpper.varianceMap s.D z : ℝ) := fun z => rfl
  have hcdf0 : ∀ q, (0:ℝ) ≤ SKUpper.cdf s.D q := fun q => Paper.parisiCDF_nonneg _ _
  have hcdf1 : ∀ q, SKUpper.cdf s.D q ≤ 1 := fun q => Paper.parisiCDF_le_one _ _
  have hV0 : ∀ z, (0:ℝ) ≤ (SKUpper.varianceMap s.D z : ℝ) :=
    fun z => (SKUpper.varianceMap s.D z).property.1

  have hlt : r.tape.length = 6 := by
    have h := congrArg List.length r.names
    rw [List.length_map] at h
    rw [h, SKSharp.Cavity.tags_len, r.card]
    intro i
    rfl
  have hT : (SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).size = 3 := by
    simp [SKSharp.jointTree, SKSharp.EL.emptyTimes, SKSharp.jointPast,
      SKSharp.Heat.Placement.comb_size]
  obtain ⟨-, hlen', hdeg'⟩ := SKSharp.Heat.Placement.route_size r.placed
  simp only [hT, hlt] at hdeg'
  have hdeg : ∀ d ∈ r.R.draws, d.degree ≤ 15 := fun d hd => by
    have := hdeg' d hd
    omega
  have hlen : r.R.draws.length = 6 := hlen'.trans hlt

  have hjb : ∀ u k, k ≤ 15 →
      |SKSharp.Heat.Placement.Draw.coeff (SKSharp.EL.cubeWeights s) σ
        (SKSharp.Heat.Placement.Draw.join u k)| ≤ 19 * SKUpper.cdf s.D (σ u) := by
    intro u k hk
    have h := SKSharp.UpperFlank.prescribed_join_coeff s.D
      (fun q => SKSharp.actualFree_atomless s.clock s.transport q) σ u k
    have hk' : (k:ℝ) ≤ 15 := by exact_mod_cast hk
    have hc := hcdf0 (σ u)
    calc _ ≤ ((k:ℝ) + 1) * SKUpper.cdf s.D (σ u) := h
      _ ≤ 19 * SKUpper.cdf s.D (σ u) := mul_le_mul_of_nonneg_right (by linarith) hc
  have hcoef : ∀ d ∈ r.R.draws,
      |SKSharp.Heat.Placement.Draw.coeff (SKSharp.EL.cubeWeights s) σ d| ≤ 19 := by
    intro d hd
    have hdg := hdeg d hd
    cases d with
    | stay => norm_num [SKSharp.Heat.Placement.Draw.coeff]
    | birth u a b => norm_num [SKSharp.Heat.Placement.Draw.coeff]
    | join u k =>
      have hk : k ≤ 15 := hdg
      have h1 := hjb u k hk
      have h2 := hcdf1 (σ u)
      nlinarith [h1, h2]

  have hMu : |r.R.multiplier (SKSharp.EL.cubeWeights s) σ| ≤ 19 ^ 6 := by
    have h := cubeW_prod_le (SKSharp.Heat.Placement.Draw.coeff (SKSharp.EL.cubeWeights s) σ)
      19 (by norm_num) r.R.draws hcoef
    rw [hlen] at h
    exact h
  have hMj : ∀ z, r.joined σ z →
      |r.R.multiplier (SKSharp.EL.cubeWeights s) σ| ≤ 19 ^ 6 * SKUpper.cdf s.D z := by
    rintro z ⟨u, k, hmem, hσu⟩
    have hk : k ≤ 15 := hdeg _ hmem
    have hw : ∃ d ∈ r.R.draws,
        |SKSharp.Heat.Placement.Draw.coeff (SKSharp.EL.cubeWeights s) σ d|
          ≤ 19 * SKUpper.cdf s.D z :=
      ⟨SKSharp.Heat.Placement.Draw.join u k, hmem, by
        have h := hjb u k hk
        rw [hσu] at h
        exact h⟩
    have h := cubeW_prod_le_witness
      (SKSharp.Heat.Placement.Draw.coeff (SKSharp.EL.cubeWeights s) σ) 19
      (SKUpper.cdf s.D z) (by norm_num) (hcdf0 z) r.R.draws hcoef hw
    rw [hlen] at h
    exact h

  have hS : |SKSharp.Heat.Sites.scalarFactor s.Q s.D.profile.val SKSharp.EL.cubeObserved
      r.A (r.tree σ)| ≤ 2 ^ 16 := by
    refine (SKSharp.Heat.Sites.abs_scalarFactor s.Q s.D.profile.val SKSharp.EL.cubeObserved
      hL r.A (r.tree σ)).trans ?_
    norm_num [SKSharp.Heat.Sites.cumulantBound, r.card]
  rw [hPdef]
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    exact cubeW_arith_first _ _ _ hXnn hMu hS
  · intro z hH
    rw [abs_mul, hGdef z]
    by_cases hj : r.joined σ z
    · exact cubeW_arith_joined _ _ _ _ _ hXnn (hcdf0 z) (hV0 z) (hMj z hj) hS
    · have hH' := hH hj
      rw [← mul_assoc] at hH'
      exact cubeW_arith_plain _ _ _ _ _ hXnn (hcdf0 z) (hV0 z) hMu hH'

end SKSharp.EarlyLong.Proofs
