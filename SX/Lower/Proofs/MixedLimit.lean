module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open Filter Topology MeasureTheory Set SKSharp.Low

variable {P : SKSharp.Low.Parameters}

private lemma mixVariance_nonneg (X : SKSharp.Low.Sample P) (s : SKSharp.History.Word)
    (e : Bool) (x : ℝ) : 0 ≤ X.mixVariance s e x := by
  unfold SKSharp.Low.Sample.mixVariance
  refine integral_nonneg fun ω => mul_nonneg ?_ ?_
  · dsimp only [SKSharp.Low.Sample.sidePower, SKSharp.jointSideAverage]
    exact integral_nonneg fun y => pow_two_nonneg _
  · unfold SKSharp.Energy.drawThermal
    exact integral_nonneg fun z => sq_nonneg _

private lemma physThermal_nonneg (X : SKSharp.Low.Sample P) (q : SKUpper.Level) :
    0 ≤ SKUpper.physicalThermalSquare X.D q := by
  unfold SKUpper.physicalThermalSquare
  exact integral_nonneg fun z => sq_nonneg _

private lemma mixAllowance_nonneg (X : SKSharp.Low.Sample P) (g : ℕ)
    (s : SKSharp.History.Word) (e : Bool) (x : ℝ) : 0 ≤ X.mixAllowance g s e x := by
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hres : 0 ≤ X.mixReserve g := by
    unfold SKSharp.Low.Sample.mixReserve
    exact mul_nonneg (by positivity) (pow_nonneg hr.le 3)
  have hloc : 0 ≤ X.mixLocal s e x := by
    unfold SKSharp.Low.Sample.mixLocal
    exact add_nonneg (add_nonneg (mixVariance_nonneg X s e x) (physThermal_nonneg X _))
      (Finset.sum_nonneg fun i _ => physThermal_nonneg X _)
  unfold SKSharp.Low.Sample.mixAllowance
  exact add_nonneg hloc hres

private lemma alpha_bounds (D : SKUpper.Trial) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N)
    (hold : SKUpper.oldTime D = 1 - D.ρ) :
    0 ≤ SKUpper.incidentVariance D ∧ SKUpper.incidentVariance D ≤ D.β ^ 2 := by
  have hN' : (2:ℝ) ≤ D.N := by exact_mod_cast hN
  have hT0 : 0 ≤ 1 - D.ρ := by linarith [hρ.2]
  have hT1 : 1 - D.ρ ≤ 1 := by linarith [hρ.1]
  have hq0 : 0 ≤ ((D.N:ℝ) - 1) / D.N := div_nonneg (by linarith) (by linarith)
  have hq1 : ((D.N:ℝ) - 1) / D.N ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have key : SKUpper.incidentVariance D = D.β ^ 2 * (1 - D.ρ) * (((D.N:ℝ) - 1) / D.N) := by
    unfold SKUpper.incidentVariance
    rw [hold]
    ring
  rw [key]
  refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hT0) hq0, ?_⟩
  calc D.β ^ 2 * (1 - D.ρ) * (((D.N:ℝ) - 1) / D.N)
      ≤ D.β ^ 2 * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT1 (sq_nonneg _)) hq1 hq0 (by positivity)
    _ = D.β ^ 2 := by ring

private lemma run_off {a g d : ℕ} (X : SKSharp.Low.Sample P) (hC : X.MixCount a)
    (hP : X.MixPanels g d) (s : SKSharp.History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) (i j : ℕ) (hne : i ≠ j) :
    |X.mixRun s e x i j false (X.mark s e x)| ≤
      Sides.price (SKSharp.Low.depth s) a *
        (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x) := by
  unfold SKSharp.Low.Sample.MixCount at hC
  unfold SKSharp.Low.Sample.MixPanels at hP
  have hK : 0 ≤ Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x :=
    mul_nonneg (Sides.price_pos _ _).le (mixAllowance_nonneg X g s e x)
  exact hC s ⟨hs, e, x, hx, i, j, hne, false, X.mark s e x, by simp⟩ _ hK
    (fun C => hP s _ C)

private lemma run_on {a g d : ℕ} (X : SKSharp.Low.Sample P) (hC : X.MixCount a)
    (hP : X.MixPanels g d) (s : SKSharp.History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) (i j : ℕ) (hne : i ≠ j) (q : SKUpper.Level)
    (hq : q ∈ Ioo (X.mark s e x) 1) :
    |X.mixRun s e x i j true q| ≤
      Sides.price (SKSharp.Low.depth s) a *
        (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x) := by
  unfold SKSharp.Low.Sample.MixCount at hC
  unfold SKSharp.Low.Sample.MixPanels at hP
  have hK : 0 ≤ Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x :=
    mul_nonneg (Sides.price_pos _ _).le (mixAllowance_nonneg X g s e x)
  exact hC s ⟨hs, e, x, hx, i, j, hne, true, q, by simpa using hq⟩ _ hK
    (fun C => hP s _ C)

private lemma order_bound {a g d : ℕ} (X : SKSharp.Low.Sample P) (hR : X.MixRight)
    (hC : X.MixCount a) (hP : X.MixPanels g d) (s : SKSharp.History.Word)
    (hs : s.length ≤ X.d) (e : Bool) (x : ℝ) (hx : x ∈ X.region) (i j : ℕ) (hne : i ≠ j) :
    |X.mixOrder s e x i j| ≤
      2 * (Sides.price (SKSharp.Low.depth s) a *
        (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x)) := by
  unfold SKSharp.Low.Sample.MixRight at hR
  obtain ⟨hp1, hT, -⟩ := hR s hs e x hx i j hne
  have h0 := run_off X hC hP s hs e x hx i j hne
  have hNB : (𝓝[>] (X.mark s e x)).NeBot := nhdsWithin_Ioi_neBot' ⟨1, hp1⟩ le_rfl
  have hev : ∀ᶠ q in 𝓝[>] (X.mark s e x), ‖X.mixRun s e x i j true q‖ ≤
      Sides.price (SKSharp.Low.depth s) a *
        (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x) := by
    filter_upwards [Ioo_mem_nhdsGT hp1] with q hq
    rw [Real.norm_eq_abs]
    exact run_on X hC hP s hs e x hx i j hne q hq
  have hL := le_of_tendsto hT.norm hev
  rw [Real.norm_eq_abs] at hL
  show |X.mixRun s e x i j false (X.mark s e x) -
      limUnder (𝓝[>] (X.mark s e x)) (X.mixRun s e x i j true)| ≤ _
  calc _ ≤ |X.mixRun s e x i j false (X.mark s e x)|
        + |limUnder (𝓝[>] (X.mark s e x)) (X.mixRun s e x i j true)| := abs_sub _ _
    _ ≤ _ := by linarith

private lemma pool_bound (X : SKSharp.Low.Sample P) (s : SKSharp.History.Word) (e : Bool)
    (x : ℝ) (B : ℝ) (h : ∀ i j : ℕ, i ≠ j → |X.mixOrder s e x i j| ≤ B) :
    |SKSharp.Cavity.poolAverage (Finset.range 4) 2 (fun A =>
      let i := SKSharp.Heat.Sites.combMark A
      let j := SKSharp.Heat.Sites.combMark (A.erase i)
      X.mixOrder s e x i j + X.mixOrder s e x j i)| ≤ 2 * B := by
  refine SKSharp.Cavity.abs_poolAverage_le _ (by simp) fun A hA => ?_
  have hc : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
  have hne : SKSharp.Heat.Sites.combMark A ≠
      SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)) :=
    (SKSharp.Heat.Sites.combMark_pair hc).1
  have h1 := h _ _ hne
  have h2 := h _ _ hne.symm
  dsimp only
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

public theorem MixedLimit : SKSharp.Low.MixedLimitStatement := by
  unfold SKSharp.Low.MixedLimitStatement
  intro norm P a d
  refine ⟨⌈P.β ^ 4 / 2⌉₊ + (a + d), ?_⟩
  intro g X hI hR hC hP
  unfold SKSharp.Low.Sample.MixIdentity at hI
  unfold SKSharp.Low.Sample.MixLimit
  intro s hs e x hx
  have hm : 0 < X.n - 1 := by have := X.hn; omega
  have hN1 : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega
  obtain ⟨-, -, -, hold, -, -, hα, -⟩ := norm X.D (X.n - 1) hm hN1 X.ht X.hc X.mass
  have hα' : X.Q.alpha = SKUpper.incidentVariance X.D := hα
  have hA := alpha_bounds X.D X.ht (by rw [X.hN]; exact X.hn) hold
  have hA0 : 0 ≤ X.Q.alpha := by rw [hα']; exact hA.1
  have hAle : X.Q.alpha ≤ P.β ^ 2 := by
    rw [hα', ← X.hβ]
    exact hA.2
  have hα2 : X.Q.alpha ^ 2 ≤ P.β ^ 4 := by
    calc X.Q.alpha ^ 2 ≤ (P.β ^ 2) ^ 2 := pow_le_pow_left₀ hA0 hAle 2
      _ = P.β ^ 4 := by ring
  have hcost := mixAllowance_nonneg X g s e x
  have hM0 : 0 ≤ Sides.price (SKSharp.Low.depth s) a *
      (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x) :=
    mul_nonneg (Sides.price_pos _ _).le (mul_nonneg (Sides.price_pos _ _).le hcost)
  have hpc : P.β ^ 4 / 2 * (Sides.price (SKSharp.Low.depth s) a *
      Sides.price (SKSharp.Low.depth s) d) ≤
      Sides.price (SKSharp.Low.depth s) (⌈P.β ^ 4 / 2⌉₊ + (a + d)) :=
    ((Sides.Small.fixed (SKSharp.Low.depth s) (by positivity : (0:ℝ) ≤ P.β ^ 4 / 2)).mul
      ((Sides.Small.paid (SKSharp.Low.depth s) a).mul
        (Sides.Small.paid (SKSharp.Low.depth s) d))).2
  have hpool := pool_bound X s e x
    (2 * (Sides.price (SKSharp.Low.depth s) a *
      (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x)))
    (fun i j hne => order_bound X hR hC hP s hs e x hx i j hne)
  have key : X.Q.alpha ^ 2 / 8 * (2 * (2 *
      (Sides.price (SKSharp.Low.depth s) a *
        (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x)))) ≤
      Sides.price (SKSharp.Low.depth s) (⌈P.β ^ 4 / 2⌉₊ + (a + d)) *
        X.mixAllowance g s e x := by
    calc X.Q.alpha ^ 2 / 8 * (2 * (2 *
          (Sides.price (SKSharp.Low.depth s) a *
            (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x))))
        = (X.Q.alpha ^ 2 / 2) *
          (Sides.price (SKSharp.Low.depth s) a *
            (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x)) := by ring
      _ ≤ (P.β ^ 4 / 2) *
          (Sides.price (SKSharp.Low.depth s) a *
            (Sides.price (SKSharp.Low.depth s) d * X.mixAllowance g s e x)) :=
          mul_le_mul_of_nonneg_right (by linarith) hM0
      _ = (P.β ^ 4 / 2 * (Sides.price (SKSharp.Low.depth s) a *
            Sides.price (SKSharp.Low.depth s) d)) * X.mixAllowance g s e x := by ring
      _ ≤ Sides.price (SKSharp.Low.depth s) (⌈P.β ^ 4 / 2⌉₊ + (a + d)) *
            X.mixAllowance g s e x :=
          mul_le_mul_of_nonneg_right hpc hcost
  rw [hI s hs e x hx, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ X.Q.alpha ^ 2 / 8)]
  exact le_trans (mul_le_mul_of_nonneg_left hpool (by positivity)) key

end SKSharp.Lower.Proofs
