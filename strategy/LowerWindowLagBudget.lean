module
public import LowerWindowDecompose
public import LowerWindowDirectional
public import LowerLagMoments
public import LowerLongLag

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

def directionalBudget (D : Trial) (d h κ C A R : ℝ) (m k : ℕ) : ℝ :=
  let Λ := 432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2)
  let U := max (C*16*((k:ℝ)+2)) (8/h)
  2^(k+2)*((R*Λ*U)^(k+2)*A + 16^(k+2)*(10*m.factorial/R^m))

theorem clockMass_pos (D : Trial) (hρ : 0 < D.ρ) : 0 < clockMass D.N D.β D.ρ := by
  unfold clockMass fieldSpeed
  have hb := D.positiveBeta
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  positivity

theorem lag_budget_arithmetic (D : Trial) (hρ : 0 < D.ρ)
    {d h κ C A R u U₀ B : ℝ}
    (hd : 0 < d) (_hh : 0 < h) (hκ : 0 < κ) (hu : 0 < u) (_hC : 0 ≤ C)
    (hR : 0 < R) (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀) (hB : B ∈ Icc 0 2) (m k : ℕ)
    (hU : U₀ ≤ max (C*16*((k:ℝ)+2)) (8/h)) :
    2^(k+2)*((R*(432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2*u)))^(k+2)*
        ((u*U₀)^(k+2)*A) + (B^2*4)^(k+2)*(10*m.factorial/R^m)) ≤
      directionalBudget D d h κ C A R m k := by
  have hM := clockMass_pos D hρ
  let Λ := 432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2)
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  have he : (R*(432/(clockMass D.N D.β D.ρ*(κ*(d/2))^2*u)))^(k+2)*
        ((u*U₀)^(k+2)*A) = (R*Λ*U₀)^(k+2)*A := by
    rw [← mul_assoc,← mul_pow]
    congr 2
    dsimp [Λ]
    field_simp
  rw [he]
  change _ ≤ 2^(k+2)*((R*Λ*max (C*16*((k:ℝ)+2)) (8/h))^(k+2)*A +
      16^(k+2)*(10*m.factorial/R^m))
  gcongr
  nlinarith only [pow_le_pow_left₀ hB.1 hB.2 2]

theorem average_firstDirection (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h κ C A R : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ d) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hR : 0 < R)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1, κ*t ≤ cdf D t) (m k : ℕ) (hm : 0 < m)
    (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^(k+2) ∂law D) ≤ A) :
    let V := firstDirection D d
    let Q : Measure Level := π
    (∫ ω, (∫ q, directionalSquare D q (V q ω) ω ∂Q)^(k+2) ∂law D) ≤
      directionalBudget D d h κ C A R m k ∧
    (∫ ω, (∫ q, conditionalDirectionalSquare D q (V q ω) ω ∂Q)^(k+2) ∂law D) ≤
      directionalBudget D d h κ C A R m k := by
  let u := d/2
  let V := firstDirection D d
  have hu : 0 < u := half_pos hd
  have hA₀ : 0 ≤ A :=
    (integral_nonneg fun ω => pow_nonneg (sq_nonneg (‖realPath D (0:ℝ) ω‖)) _).trans
      (hA 0 ⟨le_rfl,by linarith⟩)
  have hV (q : Level) : Measurable[past D (projIcc 0 1 zero_le_one ((q:ℝ)-u))] (V q) :=
    x_past D hN hρ (le_rfl : projIcc 0 1 zero_le_one ((q:ℝ)-u) ≤ _)
  have hW : (∫ ω, (∫ q, ‖V q ω‖^2 ∂(π : Measure Level))^(k+2) ∂law D) ≤
      (u*(1/u))^(k+2)*A := by
    rw [mul_div_cancel₀ (1:ℝ) hu.ne',one_pow,one_mul]
    exact average_earlierMeanSquare D π (u:=u) ⟨hu.le,by dsimp [u]; linarith⟩ hπ (k+2) hA
  have hb := average_directionalSquare_clock D hN hρ π hd hu (le_rfl : u ≤ d/2)
    hκ hR hπ hCDF V (firstDirection_joint D d) hV
    (fun q ω => realPath_norm D ((q:ℝ)-u) ω) m (k+1) hm hW
  have he : 1/u ≤ max (C*16*((k:ℝ)+2)) (8/h) := by
    refine (le_max_right _ _).trans' ?_
    apply (div_le_div_iff₀ hu hh).mpr
    dsimp [u]
    linarith
  have hbase := lag_budget_arithmetic D hρ hd hh hκ hu hC hR hA₀
    (one_div_nonneg.mpr hu.le) (show (1:ℝ) ∈ Icc 0 2 by norm_num) m k he
  exact ⟨hb.1.trans hbase,hb.2.trans hbase⟩

theorem average_lagDirection (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {d h κ C A R u : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hκ : 0 < κ) (hu : 0 < u) (hud : u ≤ d/2)
    (hC : 0 ≤ C) (hR : 0 < R)
    (hπ : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h))
    (hπm : ((π : Measure Level).map (Subtype.val : Level → ℝ)) ≤
      ENNReal.ofReal C • volume.restrict (Ioc d (d+h)))
    (hCDF : ∀ t ∈ Icc (0:ℝ) 1, κ*t ≤ cdf D t) (m k : ℕ) (hm : 0 < m)
    (hA : ∀ t ∈ Icc (0:ℝ) (d+h),
      (∫ ω, (‖realPath D t ω‖^2)^(k+2) ∂law D) ≤ A) :
    let V := fun (q : Level) => lagStep D u (q:ℝ)
    let Q : Measure Level := π
    (∫ ω, (∫ q, directionalSquare D q (V q ω) ω ∂Q)^(k+2) ∂law D) ≤
      directionalBudget D d h κ C A R m k ∧
    (∫ ω, (∫ q, conditionalDirectionalSquare D q (V q ω) ω ∂Q)^(k+2) ∂law D) ≤
      directionalBudget D d h κ C A R m k := by
  let U := max (C*16*((k:ℝ)+2)) (8/h)
  let V := fun (q : Level) => lagStep D u (q:ℝ)
  have hU : 0 ≤ U := (div_nonneg (by norm_num) hh.le).trans (le_max_right _ _)
  have hA₀ : 0 ≤ A :=
    (integral_nonneg fun ω => pow_nonneg (sq_nonneg (‖realPath D (0:ℝ) ω‖)) _).trans
      (hA 0 ⟨le_rfl,by linarith⟩)
  have hV (q : Level) : Measurable[past D (projIcc 0 1 zero_le_one ((q:ℝ)-u))] (V q) :=
    (x_past D hN hρ (le_rfl : projIcc 0 1 zero_le_one ((q:ℝ)-u) ≤ _)).sub
      (x_past D hN hρ (monotone_projIcc zero_le_one (by linarith only [hu] :
        (q:ℝ)-2*u ≤ (q:ℝ)-u)))
  have hW : (∫ ω, (∫ q, ‖V q ω‖^2 ∂(π : Measure Level))^(k+2) ∂law D) ≤
      (u*U)^(k+2)*A := by
    change (∫ ω, (∫ q : Level, lagSquare D u q ω ∂(π : Measure Level))^(k+2) ∂law D) ≤ _
    by_cases hlu : u ≤ h
    · refine (average_lagSquare_small D hN hρ π hd hh hu hud hC hπm k hA).trans ?_
      have he : C*u*16*((k:ℝ)+2) = u*(C*16*((k:ℝ)+2)) := by ring
      rw [he]
      have hcu : 0 ≤ C*16*((k:ℝ)+2) := by positivity
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hu.le hcu)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le) _) hA₀
    · have hh' : h ≤ u := (lt_of_not_ge hlu).le
      refine (average_lagSquare_large D π hu.le (by linarith) hπ (k+2) hA).trans ?_
      have h8 : 8 ≤ u*U := by
        calc
          8 = h*(8/h) := by field_simp
          _ ≤ u*U := mul_le_mul hh' (le_max_right _ _) (by positivity) hu.le
      have hl : (4:ℝ)^(k+2)*2 ≤ 8^(k+2) := by
        rw [show (8:ℝ) = 4*2 by norm_num,mul_pow]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
            (show 1 ≤ k+2 by omega))) (by positivity)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl.trans
        (pow_le_pow_left₀ (by norm_num) h8 _)) hA₀
  have hb := average_directionalSquare_clock D hN hρ π hd hu hud hκ hR hπ hCDF
    V (lagStep_joint D u) hV (fun q => lagStep_norm D u q) m (k+1) hm hW
  have hbase := lag_budget_arithmetic D hρ hd hh hκ hu hC hR hA₀ hU
    (show (2:ℝ) ∈ Icc 0 2 by norm_num) m k (le_rfl : U ≤ _)
  exact ⟨hb.1.trans hbase,hb.2.trans hbase⟩

end
end SKSharp.Path
