module
public import SKUpper.Route.Marked.ThirdNativeQuadraticLastOverlay
public import SKUpper.Route.Marked.ThirdNativeTerminalEnvelopeIntegral
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private cube_nonneg cube_continuous from SKUpper.Route.Marked.ThirdNativeRankPrice

set_option backward.isDefEq.respectTransparency false

theorem cube_uniform_bound (D : Trial) (hρ : 0 < D.ρ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z, cube D z ≤ M := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (show (Set.univ : Set Level).Nonempty from
    ⟨0,Set.mem_univ _⟩) (cube_continuous D hρ).continuousOn
  exact ⟨max 1 (cube D z),le_max_left _ _,fun y =>
    (hz (show y ∈ (Set.univ : Set Level) from Set.mem_univ _)).trans (le_max_right _ _)⟩

theorem cubeRoot_le_of_bound {D : Trial} {M : ℝ} (hM : 1 ≤ M) {z : Level}
    (hz : cube D z ≤ M) : cube D z ^ (1/3:ℝ) ≤ M := by
  exact (Real.rpow_le_rpow (cube_nonneg D z) hz (by norm_num)).trans
    ((Real.rpow_le_rpow_of_exponent_le hM (show (1/3:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))

theorem restoredCubeRoots_le_of_bound {D : Trial} {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ z, cube D z ≤ M) (a b c : Level) :
    restoredCubeRoots D a b c ≤ M^3 := by
  unfold restoredCubeRoots
  calc
    _ ≤ M * (M * M) := by
      apply mul_le_mul (cubeRoot_le_of_bound hM (h a))
        (mul_le_mul (cubeRoot_le_of_bound hM (h b)) (cubeRoot_le_of_bound hM (h c))
          (Real.rpow_nonneg (cube_nonneg D c) _) (zero_le_one.trans hM))
        (mul_nonneg (Real.rpow_nonneg (cube_nonneg D b) _) (Real.rpow_nonneg (cube_nonneg D c) _))
        (zero_le_one.trans hM)
    _ = _ := by ring

private theorem indicator_le_of_bound {X : Type*} (s : Set X) {g : X → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, g x ≤ M) (x : X) : s.indicator g x ≤ M := by
  classical
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]; exact h x
  · rw [Set.indicator_of_notMem hx]; exact hM

theorem terminalEnvelope_bounded (D : Trial) (v : ℝ) (p q : Level) (n : ℕ) (hρ : 0 < D.ρ) :
    ∃ B : ℝ, ∀ r : Fin n → ℝ, terminalEnvelope D v p q r ≤ B := by
  classical
  obtain ⟨M,hM,h⟩ := cube_uniform_bound D hρ
  let P := cutCost D 8
  let C := M + P*M + M + (n:ℝ)*M
  have M0 : 0 ≤ M := zero_le_one.trans hM
  have P0 : 0 ≤ P := cutCost_nonneg D
  have hMF (r : Fin n → ℝ) (a : Fin 2 ⊕ Fin n) : envelopeRoot D p q r a ≤ M := by
    cases a with
    | inl i => fin_cases i <;> exact cubeRoot_le_of_bound hM (h _)
    | inr i => exact indicator_le_of_bound _ M0 (fun w => cubeRoot_le_of_bound hM (h _)) _
  have reg (r : Fin n → ℝ) (o : Fin 3 → Fin 2 ⊕ Fin n) :
      terminalRegularTerm D p q r o ≤ M^3 := by
    unfold terminalRegularTerm
    split_ifs
    · positivity
    · exact (Finset.prod_le_prod₀ (fun a _ => envelopeRoot_nonneg D p q r _)
        (fun a _ => hMF r (o a))).trans_eq (by simp)
  have upper (w : ℝ) : terminalUpperTerm D v w ≤ M :=
    indicator_le_of_bound _ M0 (fun x => indicator_le_of_bound _ M0 h _) _
  have cut (w : ℝ) : terminalCutTerm D v w ≤ P*M := by
    apply indicator_le_of_bound _ (mul_nonneg P0 M0) (fun x => ?_) w
    apply indicator_le_of_bound _ (mul_nonneg P0 M0) (fun z => ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (varianceMap D z).property.2 (h z)
      (cube_nonneg D z) zero_le_one).trans_eq (one_mul M)) P0
  have cdfB (w : ℝ) : terminalCDFTerm D v w ≤ M := by
    apply indicator_le_of_bound _ M0 (fun x => ?_) w
    apply indicator_le_of_bound _ M0 (fun z => ?_)
    exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one D.profile.val z) (cube_nonneg D z)).trans
      ((one_mul _).le.trans (h z))
  have eqB (w u : ℝ) : terminalEqualTerm D v w u ≤ M := by
    have hx : activeRead D ({z : Level | cdf D z < v}.indicator (cube D)) w ≤ M :=
      indicator_le_of_bound _ M0 (fun x => indicator_le_of_bound _ M0 h _) _
    unfold terminalEqualTerm activeEqualRank
    split_ifs
    · simpa only [mul_one] using hx
    · simpa only [mul_zero] using M0
  refine ⟨(∑ _o : Fin 3 → Fin 2 ⊕ Fin n, M^3) + ∑ _i : Fin n, C,fun r => ?_⟩
  unfold terminalEnvelope
  apply add_le_add (Finset.sum_le_sum (fun o _ => reg r o))
  apply Finset.sum_le_sum
  intro i _
  unfold terminalRankTerm
  have hs : (∑ j : Fin n, if i = j then 0 else terminalEqualTerm D v (r i) (r j)) ≤ (n:ℝ)*M := by
    calc
      _ ≤ ∑ _j : Fin n, M := Finset.sum_le_sum (fun j _ => by
        split_ifs
        · exact M0
        · exact eqB _ _)
      _ = _ := by simp
  exact add_le_add (add_le_add (add_le_add (upper _) (cut _)) (cdfB _)) hs

theorem quadratic_terminalEnvelope {D : Trial} (p q : Level) (v : ℝ) {n : ℕ} (r : Fin n → ℝ)
    (z : Fin 3 → Level) (o : Fin 3 → Fin 2 ⊕ Fin n)
    (loc : ∀ i, z i = Sum.elim (![p,q] : Fin 2 → Level) (fun j => freeQuantile D (r j)) (o i))
    (legal : ∀ i j, o i = Sum.inr j → r j ∈ activeRanks D) :
    restoredScalarCost D (z 2) * restoredCubeRoots D (z 0) (z 1) (z 2) ≤ terminalEnvelope D v p q r := by
  classical
  by_cases same : SingleFreshRoster o
  · obtain ⟨j,hj⟩ := same
    have he (i : Fin 3) : z i = freeQuantile D (r j) := by rw [loc i,hj i]; rfl
    simp only [he]
    let y := freeQuantile D (r j)
    have cubePower : restoredCubeRoots D y y y = cube D y := by
      rw [restoredCubeRoots,← pow_three,← Real.rpow_natCast,← Real.rpow_mul (cube_nonneg D y)]
      norm_num
    change restoredScalarCost D y * restoredCubeRoots D y y y ≤ _
    rw [cubePower]
    by_cases high : v ≤ cdf D y
    · exact (mul_le_of_le_one_left (cube_nonneg D y) (min_le_left _ _)).trans
        (terminalEnvelope_ge_upper D v p q r j (legal 2 j (hj 2)) high)
    · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (cube_nonneg D y)).trans
      exact terminalEnvelope_ge_cut D v p q r j (legal 2 j (hj 2)) (lt_of_not_ge high)
  · apply (mul_le_of_le_one_left (restoredCubeRoots_nonneg D _ _ _) (min_le_left _ _)).trans
    convert terminalEnvelope_ge_regular D v p q r o same legal using 1
    rw [Fin.prod_univ_three]
    have e (i : Fin 3) : cubicOccurrenceRoot D p q r (o i) = cube D (z i) ^ (1/3:ℝ) := by
      rw [loc i]
      cases h : o i with
      | inl a => fin_cases a <;> rfl
      | inr j => rfl
    simp only [e,restoredCubeRoots,mul_assoc]

end SKUpper.Route.MarkedHeat.ThirdNative
