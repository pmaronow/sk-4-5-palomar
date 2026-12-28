module
public import SX.Short.Statements.GrowthTransfer

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter
open SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open scoped Classical ENNReal Topology

section Helpers

variable {X : Type}

private theorem clockGateFactor_mem (p : ClockLevel) (g : ClockGate X) (T : CompactTree X) :
    0 ≤ clockGateFactor (hardClockGate p) g T ∧ clockGateFactor (hardClockGate p) g T ≤ 1 := by
  have h1 := hardClockGate_range p (T.sharedLevel g.1 g.2.1)
  unfold clockGateFactor
  dsimp only
  split_ifs <;> constructor <;> linarith [h1.1, h1.2]

private theorem clockGateProduct_mem (p : ClockLevel) (gs : List (ClockGate X))
    (T : CompactTree X) :
    0 ≤ clockGateProduct (hardClockGate p) gs T ∧ clockGateProduct (hardClockGate p) gs T ≤ 1 := by
  induction gs with
  | nil => simp [clockGateProduct]
  | cons g gs ih =>
    have hg := clockGateFactor_mem p g T
    have hprod : clockGateProduct (hardClockGate p) (g :: gs) T =
        clockGateFactor (hardClockGate p) g T * clockGateProduct (hardClockGate p) gs T := by
      simp [clockGateProduct]
    rw [hprod]
    constructor
    · exact mul_nonneg hg.1 ih.1
    · nlinarith [hg.1, hg.2, ih.1, ih.2]

private theorem abs_pair_le {O : Type} [Fintype O] (a b : O) (σ : O → Bool) :
    |pair a b σ| ≤ 1 := by
  unfold pair
  have h : ∀ s : Bool, |Paper.spinSign s| = 1 := fun s => by
    cases s <;> norm_num [Paper.spinSign]
  rw [abs_mul, h, h, one_mul]

private theorem abs_scalar_le {O : Type} [Fintype O] {n : ℕ} (Q : CompactRow n)
    (μ : Paper.ParisiMeasure) (a b : O) (U : CompactTree (Name O)) :
    |scalarFactor Q μ (pair a b) {0, 1} U| ≤ 512 := by
  have h := abs_scalarFactor Q μ (pair a b) (abs_pair_le a b) ({0, 1} : Finset ℕ) U
  have hc : ({0, 1} : Finset ℕ).card = 2 := by decide
  unfold cumulantBound at h
  rw [hc] at h
  norm_num at h
  exact h

private theorem integral_abs_le_one_add_sq {α : Type} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (F : α → ℝ) :
    ∫ x, |F x| ∂μ ≤ 1 + ∫ x, F x ^ 2 ∂μ := by
  have h1 : Integrable (fun x => |F x|) μ := Integrable.of_finite
  have h2 : Integrable (fun x => F x ^ 2) μ := Integrable.of_finite
  have key : ∀ x, |F x| ≤ 1 + F x ^ 2 := fun x => by
    nlinarith [sq_abs (F x), abs_nonneg (F x), sq_nonneg (|F x| - 1 / 2)]
  calc ∫ x, |F x| ∂μ ≤ ∫ x, (1 + F x ^ 2) ∂μ :=
        integral_mono h1 ((integrable_const 1).add h2) key
    _ = 1 + ∫ x, F x ^ 2 ∂μ := by
        rw [integral_add (integrable_const 1) h2, integral_const]
        simp

private theorem jointExpect_abs_le (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) (G : (O → Configuration D.N) → ℝ) :
    jointExpect D ht T (fun w => |G w|) ≤ 1 + jointExpect D ht T (fun w => G w ^ 2) := by
  unfold jointExpect CompactTree.namedEval
  dsimp only
  have hpr := CompactShape.spinLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s
    (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
  have hms := CompactShape.outcomeSingleton (S := Configuration D.N) (CompactShape.shapeOf T).1
  exact integral_abs_le_one_add_sq _ _

private theorem jointExpect_nonneg (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) (G : (O → Configuration D.N) → ℝ) (hG : ∀ w, 0 ≤ G w) :
    0 ≤ jointExpect D ht T G := by
  unfold jointExpect CompactTree.namedEval
  dsimp only
  exact integral_nonneg fun σ => hG _

private theorem alpha_le_sq {n : ℕ} (Q : CompactRow n) : Q.alpha ≤ Q.beta ^ 2 := by
  have ht0 := Q.time_range.1
  have ht1 := Q.time_range.2
  have hb : 0 ≤ Q.beta ^ 2 := sq_nonneg _
  have hu1 : (n:ℝ) / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hu0 : (0:ℝ) ≤ (n:ℝ) / ((n:ℝ) + 1) := by positivity
  have htu : Q.time * ((n:ℝ) / ((n:ℝ) + 1)) ≤ 1 := by nlinarith
  have heq : Q.alpha = Q.beta ^ 2 * (Q.time * ((n:ℝ) / ((n:ℝ) + 1))) := by
    show (n:ℝ) * (Q.time * (Q.beta ^ 2 / ((n:ℝ) + 1))) = _
    ring
  rw [heq]
  nlinarith [mul_nonneg hb (sub_nonneg.2 htu)]

private theorem scalarRate_le_sq {n : ℕ} (Q : CompactRow n) :
    Q.scalarRate ≤ 2 * Q.beta ^ 2 := by
  have ht0 := Q.time_range.1
  have hb : 0 ≤ Q.beta ^ 2 := sq_nonneg _
  have hf : Q.fieldRate ≤ Q.beta ^ 2 := by
    show (1 - Q.time) * Q.beta ^ 2 ≤ Q.beta ^ 2
    nlinarith [mul_nonneg ht0.le hb]
  have ha := alpha_le_sq Q
  show Q.fieldRate + Q.alpha ≤ 2 * Q.beta ^ 2
  linarith

private theorem env4_le (K C : ℝ) (hK0 : 0 ≤ K) (hK3 : K ≤ 3) (hC : 0 ≤ C) (S : ℕ) :
    compactRunEnvelope K C 4 S ≤ 81 * ((S:ℝ) + 6) ^ 8 * C := by
  have e : compactRunEnvelope K C 4 S =
      K ^ 4 * ((S:ℝ) ^ 2 * ((S:ℝ) + 2) ^ 2 * ((S:ℝ) + 4) ^ 2 * ((S:ℝ) + 6) ^ 2) * C := by
    simp only [compactRunEnvelope]
    push_cast
    ring
  have hK4 : K ^ 4 ≤ 81 := by
    have h := pow_le_pow_left₀ hK0 hK3 4
    norm_num at h
    linarith
  have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hP : (S:ℝ) ^ 2 * ((S:ℝ) + 2) ^ 2 * ((S:ℝ) + 4) ^ 2 * ((S:ℝ) + 6) ^ 2 ≤
      ((S:ℝ) + 6) ^ 8 := by
    have h8 : ((S:ℝ) + 6) ^ 8 = ((S:ℝ) + 6) ^ 2 * ((S:ℝ) + 6) ^ 2 * ((S:ℝ) + 6) ^ 2 *
        ((S:ℝ) + 6) ^ 2 := by ring
    rw [h8]
    gcongr <;> linarith
  have hPnn : 0 ≤ (S:ℝ) ^ 2 * ((S:ℝ) + 2) ^ 2 * ((S:ℝ) + 4) ^ 2 * ((S:ℝ) + 6) ^ 2 := by
    positivity
  have h1 : K ^ 4 * ((S:ℝ) ^ 2 * ((S:ℝ) + 2) ^ 2 * ((S:ℝ) + 4) ^ 2 * ((S:ℝ) + 6) ^ 2) ≤
      81 * ((S:ℝ) + 6) ^ 8 :=
    mul_le_mul hK4 hP hPnn (by norm_num)
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 hC

private theorem price_dominates (c : ℝ) (k0 : ℕ) (hc : c < (2:ℝ) ^ k0) (k : ℕ)
    (hk : k0 + 4 ≤ k) (x : ℕ) (hx : 1 ≤ x) :
    c * (x:ℝ) ^ 8 ≤ (2:ℝ) ^ (k * x ^ 2) := by
  have h1 : x ^ 2 ≤ 2 ^ (x ^ 2) := (Nat.lt_two_pow_self (n := x ^ 2)).le
  have hnat : x ^ 8 ≤ 2 ^ (4 * x ^ 2) := by
    calc x ^ 8 = (x ^ 2) ^ 4 := by ring
      _ ≤ (2 ^ (x ^ 2)) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (4 * x ^ 2) := by
          rw [← pow_mul]
          congr 1
          ring
  have hreal : (x:ℝ) ^ 8 ≤ (2:ℝ) ^ (4 * x ^ 2) := by exact_mod_cast hnat
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hexp : k0 + 4 * x ^ 2 ≤ k * x ^ 2 := by
    calc k0 + 4 * x ^ 2 ≤ (k0 + 4) * x ^ 2 := by nlinarith
      _ ≤ k * x ^ 2 := Nat.mul_le_mul_right _ hk
  calc c * (x:ℝ) ^ 8 ≤ (2:ℝ) ^ k0 * (x:ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right hc.le (by positivity)
    _ ≤ (2:ℝ) ^ k0 * (2:ℝ) ^ (4 * x ^ 2) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (2:ℝ) ^ (k0 + 4 * x ^ 2) := by rw [pow_add]
    _ ≤ (2:ℝ) ^ (k * x ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

private theorem mass_real (D : Trial) : (freeMeasure D).real univ = 1 - D.s := by
  have h1 : 0 ≤ 1 - D.s := by
    have := D.floorRange.2
    linarith
  unfold freeMeasure
  rw [measureReal_def, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal h1]

private theorem K_bounds (D : Trial) :
    0 ≤ 1 + (‖D.s‖ + (freeMeasure D).real univ) + (freeMeasure D).real univ ∧
      1 + (‖D.s‖ + (freeMeasure D).real univ) + (freeMeasure D).real univ ≤ 3 := by
  have hs0 : 0 < D.s := D.floorRange.1
  have hs1 : D.s ≤ 1 / 2 := D.floorRange.2
  rw [mass_real, Real.norm_of_nonneg hs0.le]
  constructor <;> linarith

private theorem linear_second_le (D : Trial) (ht : 0 < D.ρ) {O : Type} [Fintype O] {n : ℕ}
    (Q : CompactRow n) (G : (O → Configuration D.N) → ℝ) (a b : O)
    (T : CompactTree (Name O)) (p : ClockLevel) (keep : Name O → Prop)
    (hord : T.orderedForks)
    (hkeep : ∀ x ∈ (marks 0 ++ marks 1 : List (Name O)), ¬ keep x)
    (L : ℝ) (hL : 0 ≤ L)
    (hobs : ∀ U : CompactTree (Name O), U.orderedForks → U.trimKeep keep = T.trimKeep keep →
      U.labels = (↑(marks 0 ++ marks 1 : List (Name O)) : Multiset (Name O)) + T.labels →
      |observedCharge D ht G 0 U| ≤ 2 * L) :
    |linearResponseSecond D ht Q G a b T 0 1 p| ≤
      Q.scalarRate / 2 * compactRunEnvelope
        (1 + (‖D.s‖ + (freeMeasure D).real univ) + (freeMeasure D).real univ)
        (1024 * L) 4 T.size := by
  have hF : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    infer_instance
  have hFw : IsFiniteMeasure (CompactWeights.ofFree D.s (freeMeasure D)).free := hF
  have hlen : (marks 0 ++ marks 1 : List (Name O)).length = 4 := by
    simp [marks]
  have hC : (0:ℝ) ≤ 1024 * L := by linarith
  have hsr : 0 ≤ Q.scalarRate / 2 := div_nonneg Q.scalarRate_pos.le (by norm_num)
  unfold linearResponseSecond
  rw [← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hsr]
  refine mul_le_mul_of_nonneg_left ?_ hsr
  refine le_trans (SKSharp.Heat.Sites.run_price (CompactWeights.ofFree D.s (freeMeasure D))
    (CompactWeights.ofFree_bounded D.s (freeMeasure D)) hC hkeep 0 T hord _ ?_) ?_
  · intro U hU hTr hLab
    simp only [Real.norm_eq_abs, abs_mul]
    have hg := clockGateProduct_mem p [(mark (O := O) 0 false, mark (O := O) 0 true, false),
      (mark (O := O) 1 false, mark (O := O) 1 true, true)] U
    have hg1 : |clockGateProduct (hardClockGate p)
        [(mark (O := O) 0 false, mark (O := O) 0 true, false),
          (mark (O := O) 1 false, mark (O := O) 1 true, true)] U| ≤ 1 := by
      rw [abs_of_nonneg hg.1]
      exact hg.2
    have hob := hobs U hU hTr hLab
    have hs := abs_scalar_le Q D.profile.val a b U
    calc |clockGateProduct (hardClockGate p)
            [(mark (O := O) 0 false, mark (O := O) 0 true, false),
              (mark (O := O) 1 false, mark (O := O) 1 true, true)] U| *
          (|observedCharge D ht G 0 U| * |scalarFactor Q D.profile.val (pair a b) {0, 1} U|)
        ≤ 1 * (2 * L * 512) :=
          mul_le_mul hg1 (mul_le_mul hob hs (abs_nonneg _) (by linarith))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 1024 * L := by ring
  · rw [hlen]

end Helpers

public theorem GrowthStrictSlope : SKSharp.GrowthStrictSlopeStatement := by
  intro hS hJ p j
  obtain ⟨Cj, hCj⟩ := hJ p.β p.hβ 3 le_rfl
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = p.β ^ 4 / 2 * (81 * 15 ^ 8 * 1024) := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt c1 (by norm_num : (1:ℝ) < 2)
  refine Filter.eventually_atTop.2 ⟨k0 + 4, fun k hk => ?_⟩
  refine Filter.Eventually.of_forall fun N R hR => ?_
  obtain ⟨hB, hP⟩ := hR
  obtain ⟨⟨hsc, -⟩, -⟩ := hB
  obtain ⟨-, -, hβR, -, -, -, -, -, -, -, -, -, -, -, hWC, hvcm, -, -, -⟩ := hsc
  unfold growthStrictSlope
  intro w y hy G
  have hkeep : ∀ x ∈ (marks 0 ++ marks 1 : List (Name (JointName w.h))),
      ¬ (x ∈ emptyNames (JointName w.h)) := by
    intro x hx
    have hx' : x = mark (O := JointName w.h) 0 false ∨ x = mark (O := JointName w.h) 0 true ∨
        x = mark (O := JointName w.h) 1 false ∨ x = mark (O := JointName w.h) 1 true := by
      simpa [marks, or_assoc] using hx
    rcases hx' with h | h | h | h <;> subst h <;> simp [emptyNames, active_mark]
  have hord : (jointTree y).orderedForks :=
    (hS R.D w.n w.hn w.hN w.ht w.hc hvcm w.h 3 (Finset.range 4) le_rfl (by simp) y hy
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl)).1
  have hsize : (jointTree y).size = 3 * w.h + 3 :=
    (hCj R.D w.n w.hn w.hN hβR w.ht w.hc w.h y).2.1
  have hQb : w.Q.beta = p.β := hβR
  have hL0 : 0 ≤ w.law y (fun t => |G t|) :=
    jointExpect_nonneg R.D w.ht.1 (jointTree y) (fun t => |G t|) (fun t => abs_nonneg _)
  have hLle : w.law y (fun t => |G t|) ≤ 1 + w.law y (fun t => G t ^ 2) :=
    jointExpect_abs_le R.D w.ht.1 (jointTree y) G
  have hlin := linear_second_le R.D w.ht.1 w.Q G (none, false) (none, true) (jointTree y)
    y.2 (fun t => t ∈ emptyNames (JointName w.h)) hord hkeep (w.law y (fun t => |G t|)) hL0
    (fun U hU hTr hLab => hP w y hy G U hU hTr hLab)
  have hK := K_bounds R.D
  have hS6 : ((jointTree y).size : ℝ) + 6 ≤ 15 * ((R.m : ℝ) + 1) := by
    have hh : (jointTree y).size + 6 ≤ 15 * (R.m + 1) := by
      have hwh : w.h = R.m + w.seed := rfl
      have hkind := w.kind
      rw [hsize]
      omega
    exact_mod_cast hh
  have hexp := env4_le _ (1024 * w.law y (fun t => |G t|)) hK.1 hK.2 (by linarith)
    (jointTree y).size
  have hpow : c1 * ((R.m : ℝ) + 1) ^ 8 ≤ (2:ℝ) ^ (k * (R.m + 1) ^ 2) := by
    have := price_dominates c1 k0 hk0 k hk (R.m + 1) (by omega)
    exact_mod_cast this
  have hprice : R.price k = (2:ℝ) ^ (k * (R.m + 1) ^ 2) := rfl
  have hnn : 0 ≤ w.Q.alpha / 2 := div_nonneg w.Q.alpha_pos.le (by norm_num)
  have hsr : 0 ≤ w.Q.scalarRate / 2 := div_nonneg w.Q.scalarRate_pos.le (by norm_num)
  have hα : w.Q.alpha ≤ p.β ^ 2 := by
    have h := alpha_le_sq w.Q
    rw [hQb] at h
    exact h
  have hsr' : w.Q.scalarRate ≤ 2 * p.β ^ 2 := by
    have h := scalarRate_le_sq w.Q
    rw [hQb] at h
    exact h
  have hslope : w.slope y G = w.Q.alpha / 2 *
      linearResponseSecond R.D w.ht.1 w.Q G (none, false) (none, true) (jointTree y) 0 1 y.2 :=
    rfl
  have h8 : ((jointTree y).size + 6 : ℝ) ^ 8 ≤ (15 * ((R.m : ℝ) + 1)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hS6 8
  have hSnn : (0:ℝ) ≤ ((jointTree y).size : ℝ) + 6 := by positivity
  have hinner : 81 * (((jointTree y).size : ℝ) + 6) ^ 8 * (1024 * w.law y (fun t => |G t|)) ≤
      81 * (15 * ((R.m : ℝ) + 1)) ^ 8 * (1024 * w.law y (fun t => |G t|)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (by norm_num)) (by linarith)
  have hmid : w.Q.scalarRate / 2 * (81 * (((jointTree y).size : ℝ) + 6) ^ 8 *
      (1024 * w.law y (fun t => |G t|))) ≤
      p.β ^ 2 * (81 * (15 * ((R.m : ℝ) + 1)) ^ 8 * (1024 * w.law y (fun t => |G t|))) :=
    mul_le_mul (by linarith) hinner
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hSnn 8)) (mul_nonneg (by norm_num) hL0))
      (sq_nonneg _)
  calc |w.slope y G|
      = w.Q.alpha / 2 * |linearResponseSecond R.D w.ht.1 w.Q G (none, false) (none, true)
          (jointTree y) 0 1 y.2| := by
        rw [hslope, abs_mul, abs_of_nonneg hnn]
    _ ≤ w.Q.alpha / 2 * (w.Q.scalarRate / 2 * (81 * (((jointTree y).size : ℝ) + 6) ^ 8 *
          (1024 * w.law y (fun t => |G t|)))) :=
        mul_le_mul_of_nonneg_left (hlin.trans (mul_le_mul_of_nonneg_left hexp hsr)) hnn
    _ ≤ p.β ^ 2 / 2 * (p.β ^ 2 * (81 * (15 * ((R.m : ℝ) + 1)) ^ 8 *
          (1024 * w.law y (fun t => |G t|)))) :=
        mul_le_mul (by linarith) hmid (mul_nonneg hsr (mul_nonneg (by positivity)
          (mul_nonneg (by norm_num) hL0))) (by positivity)
    _ = c1 * ((R.m : ℝ) + 1) ^ 8 * w.law y (fun t => |G t|) := by
        rw [hc1]
        ring
    _ ≤ R.price k * w.law y (fun t => |G t|) := by
        rw [hprice]
        exact mul_le_mul_of_nonneg_right hpow hL0
    _ ≤ R.price k * (1 + w.law y (fun t => G t ^ 2)) :=
        mul_le_mul_of_nonneg_left hLle (Sides.price_pos R.m k).le

end SKSharp.Short.Proofs
