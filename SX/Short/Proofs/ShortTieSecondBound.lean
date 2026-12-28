module
public import SX.Short.Statements.TiesLaw

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

private theorem stsb_integral_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    (hP : IsProbabilityMeasure μ) (g : α → ℝ) (C : ℝ) (hg : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have := hP
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg x)
  rw [Real.norm_eq_abs] at h
  simpa using h

private theorem stsb_expected_le (D : Trial) (q : Level) :
    |expectedSelfOverlap D q| ≤ 1 := by
  obtain ⟨hl, hu⟩ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  exact (abs_of_nonneg hl).trans_le hu

private theorem stsb_response_le (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (G : (SKSharp.JointName j → Configuration D.N) → ℝ) (K : ℝ)
    (hG : ∀ w, |G w| ≤ K) (i : ℕ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :
    |SKSharp.Heat.Sites.response D ht G i T| ≤ 2 * K := by
  have key : ∀ (z : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j) → Configuration D.N)
      (q : Level), |SKSharp.Heat.Sites.atPair i z - expectedSelfOverlap D q| ≤ 2 := by
    intro z q
    have h1 : |SKSharp.Heat.Sites.atPair i z| ≤ 1 :=
      SpinGlass.Targets.abs_overlap_le_one D.positiveSize _ _
    have h2 := stsb_expected_le D q
    exact (abs_sub _ _).trans (by linarith)
  unfold SKSharp.Heat.Sites.response
  simp only [SKSharp.Heat.CompactTree.namedEval]
  refine stsb_integral_le _ (SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _) _ (2 * K)
    (fun σ => ?_)
  rw [abs_mul]
  exact mul_le_mul (key _ _) (hG _) (abs_nonneg _) (by norm_num)

private theorem stsb_observed_le (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (G : (SKSharp.JointName j → Configuration D.N) → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ w, |G w| ≤ K) (i : ℕ)
    (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :
    |SKSharp.Heat.Sites.observedCharge D ht G i U| ≤ 2 * K := by
  unfold SKSharp.Heat.Sites.observedCharge
  split_ifs
  · rw [abs_zero]; linarith
  · exact stsb_response_le D ht G K hG i U

private theorem stsb_clock_factor_unit (p : SKSharp.Heat.ClockLevel) {X : Type}
    (T : SKSharp.Heat.CompactTree X) (g : SKSharp.Heat.ClockGate X) :
    0 ≤ SKSharp.Heat.clockGateFactor (SKSharp.Heat.hardClockGate p) g T ∧
      SKSharp.Heat.clockGateFactor (SKSharp.Heat.hardClockGate p) g T ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := SKSharp.Heat.hardClockGate_range p (T.sharedLevel g.1 g.2.1)
  unfold SKSharp.Heat.clockGateFactor
  dsimp only
  split_ifs <;> constructor <;> linarith

private theorem stsb_prod_unit : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) →
    0 ≤ l.prod ∧ l.prod ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    obtain ⟨hx0, hx1⟩ := h x (by simp)
    obtain ⟨h0, h1⟩ := stsb_prod_unit l (fun y hy => h y (by simp [hy]))
    rw [List.prod_cons]
    exact ⟨mul_nonneg hx0 h0, by nlinarith⟩

private theorem stsb_gate_abs_le (p : SKSharp.Heat.ClockLevel) {X : Type}
    (T : SKSharp.Heat.CompactTree X) (gs : List (SKSharp.Heat.ClockGate X)) :
    |SKSharp.Heat.clockGateProduct (SKSharp.Heat.hardClockGate p) gs T| ≤ 1 := by
  unfold SKSharp.Heat.clockGateProduct
  have h := stsb_prod_unit (gs.map fun g => SKSharp.Heat.clockGateFactor
      (SKSharp.Heat.hardClockGate p) g T) (by
    intro x hx
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact stsb_clock_factor_unit p T g)
  rw [abs_of_nonneg h.1]
  exact h.2

private theorem stsb_integrand_le (D : Trial) (ht : 0 < D.ρ) {m j : ℕ}
    (Q : SKSharp.Heat.CompactRow m) (G : (SKSharp.JointName j → Configuration D.N) → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hG : ∀ w, |G w| ≤ K) (i l : ℕ) (a b : SKSharp.JointName j)
    (p : SKSharp.Heat.ClockLevel)
    (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :
    |SKSharp.Heat.clockGateProduct (SKSharp.Heat.hardClockGate p)
        [(SKSharp.Heat.MarkedNames.mark i false, SKSharp.Heat.MarkedNames.mark i true, false),
          (SKSharp.Heat.MarkedNames.mark l false, SKSharp.Heat.MarkedNames.mark l true, true)] U *
      (SKSharp.Heat.Sites.observedCharge D ht G i U *
        SKSharp.Heat.Sites.scalarFactor Q D.profile.val (SKSharp.Heat.Sites.pair a b) {i, l} U)| ≤
      2 * K * SKSharp.Heat.Sites.cumulantBound {i, l} := by
  rw [abs_mul, abs_mul]
  have h1 := stsb_gate_abs_le p U
    [(SKSharp.Heat.MarkedNames.mark i false, SKSharp.Heat.MarkedNames.mark i true, false),
      (SKSharp.Heat.MarkedNames.mark l false, SKSharp.Heat.MarkedNames.mark l true, true)]
  have h2 := stsb_observed_le D ht G K hK hG i U
  have h3 := SKSharp.Heat.Sites.abs_scalarFactor Q D.profile.val
    (SKSharp.Heat.Sites.pair a b) (fun w => (SKSharp.Heat.Sites.pair_abs a b w).le) {i, l} U
  have hK2 : 0 ≤ 2 * K := by linarith
  refine (mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) hK2)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans (le_of_eq (by ring))

private noncomputable def stsbEnv (D : SKUpper.Trial) (K : ℝ) (i l k : ℕ) : ℝ :=
  SKSharp.Heat.compactRunEnvelope
    (1 + (‖D.s‖ + (SKUpper.freeMeasure D).real Set.univ) + (SKUpper.freeMeasure D).real Set.univ)
    (2 * K * SKSharp.Heat.Sites.cumulantBound {i, l}) 4 k

private theorem stsb_env_nonneg (D : SKUpper.Trial) {K : ℝ} (hK : 0 ≤ K) (i l k : ℕ) :
    0 ≤ stsbEnv D K i l k := by
  unfold stsbEnv
  refine SKSharp.Heat.compactRunEnvelope_nonneg ?_ ?_ 4 k
  · exact add_nonneg (add_nonneg zero_le_one (add_nonneg (norm_nonneg _) measureReal_nonneg))
      measureReal_nonneg
  · exact mul_nonneg (mul_nonneg (by norm_num) hK)
      (by unfold SKSharp.Heat.Sites.cumulantBound; positivity)

private theorem stsb_linear_le (D : SKUpper.Trial) (ht : 0 < D.ρ) {m j : ℕ}
    (Q : SKSharp.Heat.CompactRow m) (G : (SKSharp.JointName j → Configuration D.N) → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hG : ∀ w, |G w| ≤ K) (i l : ℕ) (a b : SKSharp.JointName j)
    (p : SKSharp.Heat.ClockLevel) (k : ℕ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)))
    (hT : T.size ≤ k) :
    |SKSharp.Heat.Sites.linearResponseSecond D ht Q G a b T i l p| ≤
      |Q.scalarRate / 2| * stsbEnv D K i l k := by
  have : IsFiniteMeasure (SKUpper.freeMeasure D) := by
    unfold SKUpper.freeMeasure; infer_instance
  have : IsFiniteMeasure (SKSharp.Heat.CompactWeights.ofFree D.s (SKUpper.freeMeasure D)).free :=
    inferInstanceAs (IsFiniteMeasure (SKUpper.freeMeasure D))
  have hC : 0 ≤ 2 * K * SKSharp.Heat.Sites.cumulantBound {i, l} :=
    mul_nonneg (mul_nonneg (by norm_num) hK)
      (by unfold SKSharp.Heat.Sites.cumulantBound; positivity)
  have hrun := SKSharp.Heat.CompactTree.run_bound
    (SKSharp.Heat.CompactWeights.ofFree D.s (SKUpper.freeMeasure D))
    (SKSharp.Heat.CompactWeights.ofFree_bounded D.s (SKUpper.freeMeasure D)) hC 0
    (SKSharp.Heat.MarkedNames.marks i ++ SKSharp.Heat.MarkedNames.marks l) T
    (fun U => SKSharp.Heat.clockGateProduct (SKSharp.Heat.hardClockGate p)
        [(SKSharp.Heat.MarkedNames.mark i false, SKSharp.Heat.MarkedNames.mark i true, false),
          (SKSharp.Heat.MarkedNames.mark l false, SKSharp.Heat.MarkedNames.mark l true, true)] U *
      (SKSharp.Heat.Sites.observedCharge D ht G i U *
        SKSharp.Heat.Sites.scalarFactor Q D.profile.val (SKSharp.Heat.Sites.pair a b) {i, l} U))
    (fun U => by
      rw [Real.norm_eq_abs]
      exact stsb_integrand_le D ht Q G K hK hG i l a b p U) k hT
  have hlen : (SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName j) i ++
      SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName j) l).length = 4 := by
    simp [SKSharp.Heat.MarkedNames.marks]
  rw [hlen, Real.norm_eq_abs] at hrun
  unfold SKSharp.Heat.Sites.linearResponseSecond
  unfold stsbEnv
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hrun (abs_nonneg _)

private theorem stsb_second_bound (D : Trial) (ht : 0 < D.ρ) {m j : ℕ}
    (Q : SKSharp.Heat.CompactRow m) (G : (SKSharp.JointName j → Configuration D.N) → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hG : ∀ w, |G w| ≤ K) (u : Fin j → Level) (v : Level) :
    |SKSharp.jointSecond D ht Q G (none, false) (none, true) (SKSharp.jointPast u) 0 1 v| ≤
      |Q.alpha / 2| * (|Q.scalarRate / 2| * stsbEnv D K 0 1 (3 * j + 3)) := by
  unfold SKSharp.jointSecond
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine stsb_linear_le D ht Q G K hK hG 0 1 _ _ v (3 * j + 3) _ ?_
  rw [SKSharp.Heat.Placement.comb_size]
  simp [SKSharp.jointPast]

public theorem ShortTieSecondBound : SKSharp.ShortTieSecondBoundStatement := by
  unfold SKSharp.ShortTieSecondBoundStatement
  intro d j K hK
  refine ⟨|d.row.alpha / 2| * (|d.row.scalarRate / 2| * stsbEnv d.D K 0 1 (3 * j + 3)),
    ?_, ?_⟩
  · exact mul_nonneg (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (stsb_env_nonneg d.D hK _ _ _))
  · intro x _ G hG
    exact stsb_second_bound d.D d.ht.1 d.row G K hK hG x.1 x.2

end SKSharp.Short.Proofs
