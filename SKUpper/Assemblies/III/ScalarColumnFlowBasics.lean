module
public import SKUpper.Definitions.Local.III.ScalarColumnFlow
public import QuantitativeFollowup.ScalarFutureDiagonal

@[expose] public section
noncomputable section
open Set
namespace SKUpper

theorem scalarColumnSpeed_mem_Icc (D : Trial) (hN : 2 ≤ D.N) :
    scalarSpeed D ∈ Icc (D.β ^ 2 / 2) (D.β ^ 2) := by
  have hn : (2 : ℝ) ≤ D.N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < D.N := by linarith
  let a := ((D.N : ℝ) - 1) / D.N
  have hlo : (1 : ℝ) / 2 ≤ a := (le_div_iff₀ hnpos).2 (by linarith)
  have hhi : a ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
  have hρ := D.timeRange
  have h1ρ : 0 ≤ 1 - D.ρ := sub_nonneg.mpr hρ.2
  have hdlo : 1/2 ≤ D.ρ + (1-D.ρ)*a := by
    linarith [mul_le_mul_of_nonneg_left hlo h1ρ, hρ.1]
  have hdhi : D.ρ + (1-D.ρ)*a ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hhi h1ρ]
  have hspeed : scalarSpeed D = D.β^2 * (D.ρ + (1-D.ρ)*a) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime a
    simp only [div_eq_mul_inv]
    ring
  rw [hspeed]
  exact ⟨by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdlo (sq_nonneg D.β),
    by simpa using mul_le_mul_of_nonneg_left hdhi (sq_nonneg D.β)⟩

theorem scalarColumnTransition_eq_pinned (D : Trial) (a b : Level)
    (h : (a : ℝ) ≤ (b : ℝ)) (f : ℝ → ℝ) (x : ℝ) :
    scalarColumnTransition D a b f x =
      QuantitativeFollowup.scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D)
        a b h f x := by
  unfold scalarColumnTransition
  simp only [projIcc_val, dite_eq_left h]

theorem scalarColumnTransition_self (D : Trial) (hn : 2 ≤ D.N) (a : Level)
    (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    scalarColumnTransition D a a f x = f x := by
  have hβ := D.positiveBeta
  have hd : 0 < scalarSpeed D :=
    lt_of_lt_of_le (by positivity) (scalarColumnSpeed_mem_Icc D hn).1
  rw [scalarColumnTransition_eq_pinned D a a le_rfl]
  exact QuantitativeFollowup.scalarTransitionExpectation_self _ (Real.sqrt_pos.2 hd).ne' _ a f hf x

theorem scalarColumnGradient_deriv (D : Trial) (w x : ℝ) :
    deriv (scalarColumnGradient D w) x =
      Paper.parisiHessian (Real.sqrt (scalarSpeed D)) (imageProfile D) (w, x) :=
  (Paper.hasDerivAt_parisiGradient_spatial_all _ _ w x).deriv

theorem scalarColumnPotentialJet_bound (β : ℝ) (hβ : 0 < β)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      ∀ (q x : ℝ), q ∈ Icc (0 : ℝ) 1 →
        ‖iteratedDeriv j (fun y => Paper.parisiPotential
          (Real.sqrt (scalarSpeed D)) (imageProfile D) (q,y)) x‖ ≤ K := by
  obtain ⟨K, hK, bound⟩ := HexagonPaper.currentScalarPositiveSpatialJetBound β hβ j hj
  refine ⟨K, hK, ?_⟩
  intro D hD hn q x hq
  have speed := scalarColumnSpeed_mem_Icc D hn
  rw [hD] at speed
  exact bound _ speed _ q x hq

theorem scalarColumnGenerator_product (D : Trial) (w : ℝ) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Differentiable ℝ (deriv f)) (hg' : Differentiable ℝ (deriv g)) (x : ℝ) :
    scalarColumnGenerator D w (fun y => f y * g y) x =
      scalarColumnGenerator D w f x * g x + f x * scalarColumnGenerator D w g x +
        scalarSpeed D * deriv f x * deriv g x := by
  have hFirst : deriv (fun y => f y * g y) = fun y => deriv f y * g y + f y * deriv g y := by
    funext y
    exact deriv_mul (hf y) (hg y)
  have hSecond :
      deriv (fun y => deriv f y * g y + f y * deriv g y) x =
        (deriv (deriv f) x * g x + deriv f x * deriv g x) +
          (deriv f x * deriv g x + f x * deriv (deriv g) x) :=
    (((hf' x).hasDerivAt.mul (hg x).hasDerivAt).add
      ((hf x).hasDerivAt.mul (hg' x).hasDerivAt)).deriv
  unfold scalarColumnGenerator
  rw [hFirst, hSecond]
  ring

theorem scalarColumnGenerator_spatialDeriv (D : Trial) (w : ℝ) {f : ℝ → ℝ} (x : ℝ)
    (hf : DifferentiableAt ℝ (deriv f) x)
    (hf' : DifferentiableAt ℝ (deriv (deriv f)) x)
    (hb : DifferentiableAt ℝ (scalarColumnDrift D w) x) :
    deriv (scalarColumnGenerator D w f) x =
      scalarColumnGenerator D w (deriv f) x + deriv (scalarColumnDrift D w) x * deriv f x := by
  have h :
      deriv (fun y => scalarSpeed D / 2 * deriv (deriv f) y +
        scalarColumnDrift D w y * deriv f y) x =
        scalarSpeed D / 2 * deriv (deriv (deriv f)) x +
          (deriv (scalarColumnDrift D w) x * deriv f x +
            scalarColumnDrift D w x * deriv (deriv f) x) :=
    ((hf'.hasDerivAt.const_mul _).add (hb.hasDerivAt.mul hf.hasDerivAt)).deriv
  unfold scalarColumnGenerator
  rw [h]
  ring

end SKUpper
