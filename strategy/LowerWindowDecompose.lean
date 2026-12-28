module
public import LowerDyadicConditional
public import LowerWindowMomentSum

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set SKUpper QuantitativePaper

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1300000

theorem realPath_shift_joint (D : Trial) (u : ℝ) :
    Measurable (fun z : Level × Point D => realPath D ((z.1:ℝ)-u) z.2) := by
  have hc : Measurable (fun z : Level × Point D => ((z.1:ℝ)-u,z.2)) :=
    ((measurable_subtype_coe.comp measurable_fst).sub_const u).prodMk measurable_snd
  simpa only [Function.comp_def,Function.uncurry] using (realPath_measurable D).comp hc

theorem x_joint (D : Trial) : Measurable (fun z : Level × Point D => x D z.1 z.2) := by
  simpa only [sub_zero,realPath,projIcc_val] using realPath_shift_joint D 0

theorem firstDirection_joint (D : Trial) (d : ℝ) :
    Measurable (fun z : Level × Point D => firstDirection D d z.1 z.2) :=
  realPath_shift_joint D (d/2)

theorem lastDirection_joint (D : Trial) (d : ℝ) (j : ℕ) :
    Measurable (fun z : Level × Point D => lastDirection D d j z.1 z.2) :=
  (x_joint D).sub (realPath_shift_joint D (2*dyadicLag d j))

theorem lagStep_joint (D : Trial) (u : ℝ) :
    Measurable (fun z : Level × Point D => lagStep D u (z.1:ℝ) z.2) :=
  (realPath_shift_joint D u).sub (realPath_shift_joint D (2*u))

theorem window_dyadic_bound {D : Trial} (π : ProbabilityMeasure Level) (d : ℝ) (j k : ℕ)
    (S : Level → Field D.N → Point D → ℝ)
    (hSm : Measurable (fun z : Level × Field D.N × Point D => S z.1 z.2.1 z.2.2))
    (hS : ∀ q v ω, S q v ω ∈ Set.Icc 0 (4*‖v‖^2))
    (hD : ∀ᵐ q ∂(π : Measure Level), ∀ᵐ ω ∂law D,
      S q (x D q ω) ω ≤ 3*S q (firstDirection D d q ω) ω +
        3*(j:ℝ)*(∑ i ∈ range j, S q (lagStep D (dyadicLag d i) q ω) ω) +
        3*S q (lastDirection D d j q ω) ω)
    {C₀ C₁ C₂ : ℝ}
    (h₀ : (∫ ω, (∫ q, S q (firstDirection D d q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤ C₀)
    (h₁ : ∀ i < j, (∫ ω, (∫ q, S q (lagStep D (dyadicLag d i) q ω) ω
      ∂(π : Measure Level))^(k+1) ∂law D) ≤ C₁)
    (h₂ : (∫ ω, (∫ q, S q (lastDirection D d j q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤ C₂) :
    (∫ ω, (∫ q, S q (x D q ω) ω ∂(π : Measure Level))^(k+1) ∂law D) ≤
      ((j:ℝ)+2)^k*(3^(k+1)*C₀ + (3*(j:ℝ))^(k+1)*j*C₁ + 3^(k+1)*C₂) := by
  let Q : Measure Level := π
  let P := law D
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  let I := Fin (j+2)
  let A₀ (q : Level) (ω : Point D) := S q (firstDirection D d q ω) ω
  let A₁ (i : Fin j) (q : Level) (ω : Point D) := S q (lagStep D (dyadicLag d i) q ω) ω
  let A₂ (q : Level) (ω : Point D) := S q (lastDirection D d j q ω) ω
  let T (q : Level) (ω : Point D) := S q (x D q ω) ω
  let F : I → Level → Point D → ℝ := Fin.cases (fun q ω => 3*A₀ q ω)
    (Fin.cases (fun q ω => 3*A₂ q ω) (fun i q ω => 3*(j:ℝ)*A₁ i q ω))
  let C : I → ℝ := Fin.cases (3^(k+1)*C₀) (Fin.cases (3^(k+1)*C₂) (fun _ => (3*(j:ℝ))^(k+1)*C₁))
  let B : I → ℝ := Fin.cases (3*4) (Fin.cases (3*16) (fun _ => 3*(j:ℝ)*16))
  have hm {V : Level → Point D → Field D.N}
      (hV : Measurable (Function.uncurry V)) :
      Measurable (Function.uncurry (fun q ω => S q (V q ω) ω)) := by
    have hv : Measurable (fun z : Level × Point D => (z.1,(V z.1 z.2,z.2))) :=
      measurable_fst.prodMk (hV.prodMk measurable_snd)
    exact hSm.comp hv
  have hA₀ : Measurable (Function.uncurry A₀) := hm (firstDirection_joint D d)
  have hA₁ (i : Fin j) : Measurable (Function.uncurry (A₁ i)) := hm (lagStep_joint D (dyadicLag d i))
  have hA₂ : Measurable (Function.uncurry A₂) := hm (lastDirection_joint D d j)
  have hT : Measurable (Function.uncurry T) := hm (x_joint D)
  have hF (i : I) : Measurable (Function.uncurry (F i)) := by
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · exact hA₀.const_mul _
    · exact hA₂.const_mul _
    · exact fun i => (hA₁ i).const_mul _
  have h1 (q : Level) (ω : Point D) : A₀ q ω ∈ Set.Icc 0 4 := by
    have ht := hS q (firstDirection D d q ω) ω
    exact ⟨ht.1,ht.2.trans (by
      change 4 * ‖realPath D ((q:ℝ)-d/2) ω‖ ^ 2 ≤ 4
      have e := pow_le_one₀ (norm_nonneg _) (realPath_norm D ((q:ℝ)-d/2) ω) (n := 2)
      linarith only [e])⟩
  have h2 (i : Fin j) (q : Level) (ω : Point D) : A₁ i q ω ∈ Set.Icc 0 16 := by
    have ht := hS q (lagStep D (dyadicLag d i) q ω) ω
    exact ⟨ht.1,ht.2.trans (by
      have e := pow_le_pow_left₀ (norm_nonneg _) (lagStep_norm D (dyadicLag d i) q ω) 2
      linarith only [e])⟩
  have h3 (q : Level) (ω : Point D) : A₂ q ω ∈ Set.Icc 0 16 := by
    have ht := hS q (lastDirection D d j q ω) ω
    exact ⟨ht.1,ht.2.trans (by
      have e : ‖lastDirection D d j q ω‖ ≤ 2 := (norm_sub_le _ _).trans
        ((add_le_add (meanNorm D q ω) (realPath_norm D _ _)).trans_eq (by norm_num))
      have ee := pow_le_pow_left₀ (norm_nonneg _) e 2
      linarith only [ee])⟩
  have hFb (i : I) (q : Level) (ω : Point D) : F i q ω ∈ Set.Icc 0 (B i) := by
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · exact ⟨mul_nonneg (by norm_num) (h1 q ω).1,mul_le_mul_of_nonneg_left (h1 q ω).2 (by norm_num)⟩
    · exact ⟨mul_nonneg (by norm_num) (h3 q ω).1,mul_le_mul_of_nonneg_left (h3 q ω).2 (by norm_num)⟩
    · exact fun i => ⟨mul_nonneg (by positivity) (h2 i q ω).1,
        mul_le_mul_of_nonneg_left (h2 i q ω).2 (by positivity)⟩
  have hdom : ∀ᵐ q ∂Q, ∀ᵐ ω ∂P, T q ω ≤ ∑ i : I, F i q ω := by
    filter_upwards [hD] with q hq
    filter_upwards [hq] with ω hω
    have he : (∑ i : I, F i q ω) =
      3*A₀ q ω + 3*(j:ℝ)*(∑ i ∈ range j, S q (lagStep D (dyadicLag d i) q ω) ω) + 3*A₂ q ω := by
      simp only [I,F,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
      rw [← Finset.mul_sum]
      change 3*A₀ q ω+(3*A₂ q ω+3*(j:ℝ)* (∑ i : Fin j, S q (lagStep D (dyadicLag d (i:ℕ)) q ω) ω)) = _
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => S q (lagStep D (dyadicLag d i) q ω) ω)]
      ring
    rw [he]
    exact hω
  have hCe (i : I) : (∫ ω, (∫ q, F i q ω ∂Q)^(k+1) ∂P) ≤ C i := by
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · change (∫ ω, (∫ q, 3*A₀ q ω ∂Q)^(k+1) ∂P) ≤ 3^(k+1)*C₀
      simp_rw [integral_const_mul,mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left h₀ (by positivity)
    · change (∫ ω, (∫ q, 3*A₂ q ω ∂Q)^(k+1) ∂P) ≤ 3^(k+1)*C₂
      simp_rw [integral_const_mul,mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    · intro i
      change (∫ ω, (∫ q, (3*(j:ℝ))*A₁ i q ω ∂Q)^(k+1) ∂P) ≤ (3*(j:ℝ))^(k+1)*C₁
      simp_rw [integral_const_mul,mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h₁ i i.isLt) (by positivity)
  have hl := LowerTruncation.moment_average_le_sum Q P (univ : Finset I) F T k B C hT
    (fun q ω => (hS q (x D q ω) ω).1) (fun i _ => hF i) (fun i _ => hFb i) hdom (fun i _ => hCe i)
  refine hl.trans_eq ?_
  simp only [I,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,C,Fin.sum_univ_succ,
    Fin.cases_zero,Fin.cases_succ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end
end SKSharp.Path
