module
public import SKUpper.Statements.I.AffineVarianceConcavityParts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace SKUpper

private abbrev GaussianVarianceParam {N J K : ℕ} (G : GaussianVarianceGrid N J K) :=
  {θ : ℝ // θ ∈ Icc G.left G.right}

private def gaussianVariancePotential {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (n : ℕ) (p : GaussianVarianceParam G × GaussianVarianceGrid.Drivers J) : ℝ :=
  G.reversePotential p.1.1 n p.2

private def gaussianVarianceCoefficientBound {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (k : Fin J) : ℝ :=
  1 + |G.intercept k| + |G.slope k| * (|G.left| + |G.right|)

private lemma gaussianVariance_abs_param {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (θ : GaussianVarianceParam G) : |(θ : ℝ)| ≤ |G.left| + |G.right| := by
  have hl := θ.property.1
  have hr := θ.property.2
  rw [abs_le]
  constructor
  · have := neg_abs_le G.left
    have hzero : -|G.right| ≤ 0 := neg_nonpos.mpr (abs_nonneg G.right)
    linarith
  · have := le_abs_self G.right
    have hzero : 0 ≤ |G.left| := abs_nonneg G.left
    linarith

private lemma gaussianVariance_sqrt_bound {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (θ : GaussianVarianceParam G) (k : Fin J) :
    Real.sqrt (G.varianceAt θ k) ≤ gaussianVarianceCoefficientBound G k := by
  have hv := G.nonnegativeVariance θ θ.property k
  have habs := gaussianVariance_abs_param G θ
  have hvar : G.varianceAt θ k ≤
      |G.intercept k| + |G.slope k| * (|G.left| + |G.right|) := by
    unfold GaussianVarianceGrid.varianceAt
    calc
      G.intercept k + G.slope k * (θ : ℝ) ≤
          |G.intercept k| + |G.slope k * (θ : ℝ)| := by
            exact add_le_add (le_abs_self _) (le_abs_self _)
      _ = |G.intercept k| + |G.slope k| * |(θ : ℝ)| := by rw [abs_mul]
      _ ≤ |G.intercept k| + |G.slope k| * (|G.left| + |G.right|) := by
            gcongr
  unfold gaussianVarianceCoefficientBound
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hm : 1 ≤ 1 + |G.intercept k| + |G.slope k| * (|G.left| + |G.right|) := by
      have h1 : 0 ≤ |G.intercept k| := abs_nonneg _
      have h2 : 0 ≤ |G.slope k| := abs_nonneg _
      have h3 : 0 ≤ |G.left| + |G.right| := by positivity
      nlinarith
    nlinarith

private lemma replaceBlock_norm_le {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (i : ℕ) (z y : GaussianVarianceGrid.Drivers J) :
    ‖G.replaceBlock i z y‖ ≤ (J + 1 : ℝ) * (‖z‖ + ‖y‖) := by
  let x := G.replaceBlock i z y
  have hcoord (k : Fin J) : ‖x k‖ ≤ ‖z‖ + ‖y‖ := by
    simp only [x, GaussianVarianceGrid.replaceBlock, PiLp.toLp_apply]
    split_ifs with hk
    · have hy := PiLp.norm_apply_le y k
      have hy' : |y k| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using hy
      linarith [norm_nonneg z]
    · have hz := PiLp.norm_apply_le z k
      have hz' : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using hz
      linarith [norm_nonneg y]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hsum : (∑ k : Fin J, ‖x k‖ ^ 2) ≤ (J : ℝ) * (‖z‖ + ‖y‖) ^ 2 := by
      calc
        (∑ k : Fin J, ‖x k‖ ^ 2) ≤ ∑ k : Fin J, (‖z‖ + ‖y‖) ^ 2 := by
          exact Finset.sum_le_sum fun k _ => by
            have hn := norm_nonneg (x k)
            have hR : 0 ≤ ‖z‖ + ‖y‖ := by positivity
            nlinarith [hcoord k]
        _ = (J : ℝ) * (‖z‖ + ‖y‖) ^ 2 := by simp
    have hJ : (J : ℝ) ≤ (J + 1 : ℝ) ^ 2 := by
      norm_cast
      nlinarith
    nlinarith [hsum, sq_nonneg (‖z‖ + ‖y‖)]

private lemma integrable_exp_norm_stdGaussian {J : ℕ} (c : ℝ) :
    Integrable (fun y : GaussianVarianceGrid.Drivers J => Real.exp (c * ‖y‖))
      (stdGaussian (GaussianVarianceGrid.Drivers J)) := by
  let μ := stdGaussian (GaussianVarianceGrid.Drivers J)
  obtain ⟨C, hC, hFernique⟩ :=
    (ProbabilityTheory.IsGaussian.exists_integrable_exp_sq μ)
  have hdom (y : GaussianVarianceGrid.Drivers J) :
      ‖Real.exp (c * ‖y‖)‖ ≤ Real.exp (c ^ 2 / (4 * C)) *
        Real.exp (C * ‖y‖ ^ 2) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (c * ‖y‖) ≤ Real.exp (c ^ 2 / (4 * C) + C * ‖y‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hsq := sq_nonneg (2 * C * ‖y‖ - c)
        have hfrac : (4 * C) * (c ^ 2 / (4 * C)) = c ^ 2 := by field_simp [ne_of_gt hC]
        nlinarith
      _ = Real.exp (c ^ 2 / (4 * C)) * Real.exp (C * ‖y‖ ^ 2) := by rw [Real.exp_add]
  apply Integrable.mono' (hFernique.const_mul (Real.exp (c ^ 2 / (4 * C))))
  · fun_prop
  · exact Filter.Eventually.of_forall hdom

private lemma gaussianVarianceCharacter_abs {N : ℕ} (χ : GaussianSpinCharacter N)
    (σ : QuantitativePaper.Configuration N) : |χ.eval σ| = 1 := by
  cases χ with
  | constant => simp [GaussianSpinCharacter.eval]
  | site i => cases h : σ i <;> norm_num [GaussianSpinCharacter.eval, Paper.spinSign, h]
  | bond i j => cases h : σ i <;> cases h' : σ j <;>
      norm_num [GaussianSpinCharacter.eval, Paper.spinSign, h, h']

private lemma gaussianVariance_energy_le {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (θ : GaussianVarianceParam G) (z : GaussianVarianceGrid.Drivers J)
    (σ : QuantitativePaper.Configuration N) :
    G.energy θ z σ ≤ (∑ k, gaussianVarianceCoefficientBound G k) * ‖z‖ := by
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (fun k : Fin J => Real.sqrt (G.varianceAt θ k) * z k * (G.character k).eval σ)
  have hterm (k : Fin J) :
      |Real.sqrt (G.varianceAt θ k) * z k * (G.character k).eval σ| ≤
        gaussianVarianceCoefficientBound G k * ‖z‖ := by
    rw [abs_mul, abs_mul, gaussianVarianceCharacter_abs, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (gaussianVariance_sqrt_bound G θ k)
      (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z k))
      (abs_nonneg _) (le_trans (Real.sqrt_nonneg _) (gaussianVariance_sqrt_bound G θ k))
  have hnorm : |G.energy θ z σ| ≤ (∑ k, gaussianVarianceCoefficientBound G k) * ‖z‖ := by
    unfold GaussianVarianceGrid.energy
    calc
      |∑ k, Real.sqrt (G.varianceAt θ k) * z k * (G.character k).eval σ| ≤
          ∑ k, |Real.sqrt (G.varianceAt θ k) * z k * (G.character k).eval σ| := hsum
      _ ≤ ∑ k, gaussianVarianceCoefficientBound G k * ‖z‖ :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k, gaussianVarianceCoefficientBound G k) * ‖z‖ := by rw [Finset.sum_mul]
  exact (le_abs_self _).trans hnorm

private lemma gaussianVariance_replaceBlock_continuous {N J K : ℕ}
    (G : GaussianVarianceGrid N J K) (i : ℕ) :
    Continuous (fun q : GaussianVarianceGrid.Drivers J × GaussianVarianceGrid.Drivers J =>
      G.replaceBlock i q.1 q.2) := by
  change Continuous (fun q : GaussianVarianceGrid.Drivers J × GaussianVarianceGrid.Drivers J =>
    WithLp.toLp 2 (fun k : Fin J => if (G.block k).val = i then q.2 k else q.1 k))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J => ℝ)).comp (by
    apply continuous_pi
    intro k
    by_cases hk : (G.block k).val = i
    · simp [hk]
      fun_prop
    · simp [hk]
      fun_prop)

private def gaussianVariancePotentialGood {N J K : ℕ} (G : GaussianVarianceGrid N J K)
    (n : ℕ) : Prop :=
  Continuous (gaussianVariancePotential G n) ∧
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ p : GaussianVarianceParam G × GaussianVarianceGrid.Drivers J,
        gaussianVariancePotential G n p ≤ A + B * ‖p.2‖

private theorem gaussianVariance_potential_good {N J K : ℕ} (G : GaussianVarianceGrid N J K) :
    ∀ n, n ≤ K + 1 → gaussianVariancePotentialGood G n := by
  intro n
  induction n with
  | zero =>
      intro _
      constructor
      · change Continuous (fun p : GaussianVarianceParam G × GaussianVarianceGrid.Drivers J =>
          Real.log (∑ σ : QuantitativePaper.Configuration N,
            Real.exp (G.energy p.1.1 p.2 σ)))
        apply continuous_iff_continuousAt.mpr
        intro p
        have hpos : 0 < ∑ σ : QuantitativePaper.Configuration N,
            Real.exp (G.energy p.1.1 p.2 σ) := by
          apply Finset.sum_pos
          · intro σ _
            exact Real.exp_pos _
          · exact ⟨fun _ => false, by simp⟩
        have hsum : Continuous (fun q : GaussianVarianceParam G × GaussianVarianceGrid.Drivers J =>
            ∑ σ : QuantitativePaper.Configuration N,
              Real.exp (G.energy q.1.1 q.2 σ)) := by
          unfold GaussianVarianceGrid.energy GaussianVarianceGrid.varianceAt
          fun_prop
        change ContinuousAt (fun q : GaussianVarianceParam G × GaussianVarianceGrid.Drivers J =>
          Real.log (∑ σ : QuantitativePaper.Configuration N, Real.exp (G.energy q.1.1 q.2 σ))) p
        have hlog : ContinuousAt Real.log
            (∑ σ : QuantitativePaper.Configuration N, Real.exp (G.energy p.1.1 p.2 σ)) :=
          Real.continuousAt_log (ne_of_gt hpos)
        exact hlog.comp_of_eq (hsum.continuousAt (x := p)) (by simp)
      · let A : ℝ := Fintype.card (QuantitativePaper.Configuration N)
        let B : ℝ := ∑ k : Fin J, gaussianVarianceCoefficientBound G k
        have hApos : 0 < A := by
          dsimp [A]
          exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (QuantitativePaper.Configuration N))
        have hA : 0 ≤ A := hApos.le
        have hB : 0 ≤ B := by
          dsimp [B]
          exact Finset.sum_nonneg fun k _ => by
            dsimp [gaussianVarianceCoefficientBound]
            positivity
        refine ⟨A, B, ?_⟩
        refine ⟨hA, hB, ?_⟩
        intro p
        change Real.log (∑ σ : QuantitativePaper.Configuration N,
          Real.exp (G.energy p.1.1 p.2 σ)) ≤ A + B * ‖p.2‖
        have hZpos : 0 < ∑ σ : QuantitativePaper.Configuration N,
            Real.exp (G.energy p.1.1 p.2 σ) := by
          apply Finset.sum_pos
          · intro σ _
            exact Real.exp_pos _
          · exact ⟨fun _ => false, by simp⟩
        have hZle : (∑ σ : QuantitativePaper.Configuration N,
            Real.exp (G.energy p.1.1 p.2 σ)) ≤ A * Real.exp (B * ‖p.2‖) := by
          calc
            _ ≤ ∑ _σ : QuantitativePaper.Configuration N, Real.exp (B * ‖p.2‖) := by
              apply Finset.sum_le_sum
              intro σ _
              exact Real.exp_le_exp.mpr (gaussianVariance_energy_le G p.1 p.2 σ)
            _ = A * Real.exp (B * ‖p.2‖) := by simp [A]
        have hlog := Real.log_le_log hZpos hZle
        calc
          _ ≤ Real.log (A * Real.exp (B * ‖p.2‖)) := hlog
          _ = Real.log A + B * ‖p.2‖ := by
            rw [Real.log_mul (ne_of_gt hApos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
          _ ≤ A + B * ‖p.2‖ := by
            have hh := Real.log_le_sub_one_of_pos hApos
            linarith
  | succ n ih =>
      intro hn
      have hnK : n ≤ K := by omega
      have hprev := ih (by omega)
      rcases hprev with ⟨hcont, ⟨A, B, hA, hB, hgrowth⟩⟩
      have hm : 0 < G.mass (K - n) := by
        exact lt_of_lt_of_le G.oldMass.1 (G.monotoneMass (Nat.zero_le _))
      let D : ℝ := J + 1
      let c : ℝ := G.mass (K - n) * B * D
      have hD : 0 ≤ D := by dsimp [D]; positivity
      have hc : 0 ≤ c := by dsimp [c]; positivity
      let I := ∫ y : GaussianVarianceGrid.Drivers J,
        Real.exp (c * ‖y‖) ∂stdGaussian (GaussianVarianceGrid.Drivers J)
      have hIint : Integrable (fun y : GaussianVarianceGrid.Drivers J => Real.exp (c * ‖y‖))
          (stdGaussian (GaussianVarianceGrid.Drivers J)) := integrable_exp_norm_stdGaussian c
      have hIpos : 0 < I := by
        dsimp [I]
        exact integral_exp_pos hIint
      constructor
      ·
        apply continuous_iff_seqContinuous.mpr
        intro qseq q hq
        let μ := stdGaussian (GaussianVarianceGrid.Drivers J)
        let Fseq : ℕ → GaussianVarianceGrid.Drivers J → ℝ := fun j y =>
          Real.exp (G.mass (K - n) * gaussianVariancePotential G n
            ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y))
        let F0 : GaussianVarianceGrid.Drivers J → ℝ := fun y =>
          Real.exp (G.mass (K - n) * gaussianVariancePotential G n
            (q.1, G.replaceBlock (K - n) q.2 y))
        let c0 : ℝ := Real.exp (G.mass (K - n) * A + c * (‖q.2‖ + 1))
        have hnear : ∀ᶠ j in atTop, ‖(qseq j).2‖ ≤ ‖q.2‖ + 1 := by
          have hz : Tendsto (fun j => (qseq j).2) atTop (𝓝 q.2) :=
            (continuous_snd.tendsto q).comp hq
          filter_upwards [hz (Metric.ball_mem_nhds q.2 (by norm_num : (0 : ℝ) < 1))]
            with j hj
          have hdist : ‖(qseq j).2 - q.2‖ < 1 := by simpa [dist_eq_norm] using hj
          calc
            ‖(qseq j).2‖ = ‖((qseq j).2 - q.2) + q.2‖ := by congr 1 <;> abel
            _ ≤ ‖(qseq j).2 - q.2‖ + ‖q.2‖ := norm_add_le _ _
            _ ≤ ‖q.2‖ + 1 := by linarith
        have hboundInt : Integrable (fun y : GaussianVarianceGrid.Drivers J =>
            c0 * Real.exp (c * ‖y‖)) μ := by
          simpa [c0, μ, mul_comm] using (hIint.const_mul c0)
        have hExpBound (j : ℕ) (hj : ‖(qseq j).2‖ ≤ ‖q.2‖ + 1)
            (y : GaussianVarianceGrid.Drivers J) :
            ‖Fseq j y‖ ≤ c0 * Real.exp (c * ‖y‖) := by
          have hval := hgrowth ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y)
          have hrep := replaceBlock_norm_le G (K - n) (qseq j).2 y
          have hexp : G.mass (K - n) * gaussianVariancePotential G n
                ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y) ≤
              G.mass (K - n) * A + c * (‖q.2‖ + 1) + c * ‖y‖ := by
            calc
              _ ≤ G.mass (K - n) * (A + B *
                    ‖G.replaceBlock (K - n) (qseq j).2 y‖) :=
                    mul_le_mul_of_nonneg_left hval hm.le
              _ ≤ G.mass (K - n) * A + c * (‖(qseq j).2‖ + ‖y‖) := by
                    dsimp [c, D]
                    have hmb : 0 ≤ G.mass (K - n) * B := mul_nonneg hm.le hB
                    nlinarith [mul_le_mul_of_nonneg_left hrep hmb]
              _ ≤ G.mass (K - n) * A + c * (‖q.2‖ + 1) + c * ‖y‖ := by
                    dsimp [c]
                    nlinarith [hc, hj]
          change |Real.exp (G.mass (K - n) * gaussianVariancePotential G n
            ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y))| ≤ c0 * Real.exp (c * ‖y‖)
          rw [abs_of_pos (Real.exp_pos _)]
          calc
            Real.exp (G.mass (K - n) * gaussianVariancePotential G n
                ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y)) ≤
                Real.exp (G.mass (K - n) * A + c * (‖q.2‖ + 1) + c * ‖y‖) :=
                  Real.exp_le_exp.mpr hexp
            _ = c0 * Real.exp (c * ‖y‖) := by
                  dsimp [c0]
                  rw [← Real.exp_add]
        have hfixedMap : Continuous (fun y : GaussianVarianceGrid.Drivers J =>
            (q.1, G.replaceBlock (K - n) q.2 y)) := by
          have hpair : Continuous (fun y : GaussianVarianceGrid.Drivers J => (q.2, y)) := by
            fun_prop
          have hr := (gaussianVariance_replaceBlock_continuous G (K - n)).comp hpair
          exact Continuous.prodMk continuous_const hr
        have hfixedV : Continuous (fun y : GaussianVarianceGrid.Drivers J =>
            gaussianVariancePotential G n (q.1, G.replaceBlock (K - n) q.2 y)) :=
          hcont.comp hfixedMap
        have hfixedMeas : AEStronglyMeasurable F0 μ := by
          change AEStronglyMeasurable
            (fun y => Real.exp (G.mass (K - n) *
              gaussianVariancePotential G n (q.1, G.replaceBlock (K - n) q.2 y))) μ
          exact ((Real.continuous_exp.comp (continuous_const.mul hfixedV)).measurable).aestronglyMeasurable
        have hfixedBound (y : GaussianVarianceGrid.Drivers J) :
            ‖F0 y‖ ≤ c0 * Real.exp (c * ‖y‖) := by
          have hval := hgrowth (q.1, G.replaceBlock (K - n) q.2 y)
          have hrep := replaceBlock_norm_le G (K - n) q.2 y
          have hexp : G.mass (K - n) * gaussianVariancePotential G n
                (q.1, G.replaceBlock (K - n) q.2 y) ≤
              G.mass (K - n) * A + c * (‖q.2‖ + 1) + c * ‖y‖ := by
            calc
              _ ≤ G.mass (K - n) * (A + B *
                    ‖G.replaceBlock (K - n) q.2 y‖) :=
                    mul_le_mul_of_nonneg_left hval hm.le
              _ ≤ G.mass (K - n) * A + c * (‖q.2‖ + ‖y‖) := by
                    dsimp [c, D]
                    have hmb : 0 ≤ G.mass (K - n) * B := mul_nonneg hm.le hB
                    nlinarith [mul_le_mul_of_nonneg_left hrep hmb]
              _ ≤ G.mass (K - n) * A + c * (‖q.2‖ + 1) + c * ‖y‖ := by
                    dsimp [c]
                    nlinarith [hc]
          change |Real.exp (G.mass (K - n) * gaussianVariancePotential G n
            (q.1, G.replaceBlock (K - n) q.2 y))| ≤ c0 * Real.exp (c * ‖y‖)
          rw [abs_of_pos (Real.exp_pos _)]
          calc
            Real.exp (G.mass (K - n) * gaussianVariancePotential G n
                (q.1, G.replaceBlock (K - n) q.2 y)) ≤
                Real.exp (G.mass (K - n) * A + c * (‖q.2‖ + 1) + c * ‖y‖) :=
                  Real.exp_le_exp.mpr hexp
            _ = c0 * Real.exp (c * ‖y‖) := by
                  dsimp [c0]
                  rw [← Real.exp_add]
        have hfixedInt : Integrable F0 μ := hboundInt.mono' hfixedMeas
          (Filter.Eventually.of_forall hfixedBound)
        have hmeas (j : ℕ) : AEStronglyMeasurable (Fseq j) μ := by
          have hmapp : Continuous (fun y : GaussianVarianceGrid.Drivers J =>
              ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y)) := by
            have hpair : Continuous (fun y : GaussianVarianceGrid.Drivers J => ((qseq j).2, y)) := by
              fun_prop
            have hr := (gaussianVariance_replaceBlock_continuous G (K - n)).comp hpair
            exact Continuous.prodMk continuous_const hr
          have hv := hcont.comp hmapp
          change AEStronglyMeasurable
            (fun y => Real.exp (G.mass (K - n) *
              gaussianVariancePotential G n
                ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y))) μ
          exact ((Real.continuous_exp.comp (continuous_const.mul hv)).measurable).aestronglyMeasurable
        have hlim (y : GaussianVarianceGrid.Drivers J) :
            Tendsto (fun j => Fseq j y) atTop (𝓝 (F0 y)) := by
          have hmapy : Continuous
              (fun r : GaussianVarianceParam G × GaussianVarianceGrid.Drivers J =>
                (r.1, G.replaceBlock (K - n) r.2 y)) := by
            have hpair : Continuous (fun z : GaussianVarianceGrid.Drivers J => (z, y)) := by
              fun_prop
            have hr : Continuous (fun z : GaussianVarianceGrid.Drivers J =>
                G.replaceBlock (K - n) z y) :=
              (gaussianVariance_replaceBlock_continuous G (K - n)).comp hpair
            exact Continuous.prodMk continuous_fst (hr.comp continuous_snd)
          have harg : Tendsto (fun j =>
              ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y)) atTop
              (𝓝 (q.1, G.replaceBlock (K - n) q.2 y)) :=
            (hmapy.continuousAt (x := q)).tendsto.comp hq
          have hv := (hcont.continuousAt (x := (q.1, G.replaceBlock (K - n) q.2 y))).tendsto.comp harg
          have hscalar : Continuous (fun x : ℝ => Real.exp (G.mass (K - n) * x)) := by fun_prop
          change Tendsto (fun j => Real.exp (G.mass (K - n) *
              gaussianVariancePotential G n
                ((qseq j).1, G.replaceBlock (K - n) (qseq j).2 y))) atTop
            (𝓝 (Real.exp (G.mass (K - n) *
              gaussianVariancePotential G n (q.1, G.replaceBlock (K - n) q.2 y))))
          exact (hscalar.continuousAt
            (x := gaussianVariancePotential G n (q.1, G.replaceBlock (K - n) q.2 y))).tendsto.comp hv
        have hInt : Tendsto (fun j => ∫ y, Fseq j y ∂μ) atTop (𝓝 (∫ y, F0 y ∂μ)) := by
          apply tendsto_integral_filter_of_dominated_convergence
            (fun y => c0 * Real.exp (c * ‖y‖))
          · exact Filter.Eventually.of_forall hmeas
          · filter_upwards [hnear] with j hj
            exact Filter.Eventually.of_forall (hExpBound j hj)
          · exact hboundInt
          · exact Filter.Eventually.of_forall hlim
        have hlog : ContinuousAt Real.log (∫ y, F0 y ∂μ) :=
          Real.continuousAt_log (ne_of_gt (integral_exp_pos hfixedInt))
        have hresult := (hlog.div_const (G.mass (K - n))).tendsto.comp hInt
        change Tendsto (fun j => gaussianVariancePotential G (n + 1) (qseq j)) atTop
          (𝓝 (Real.log (∫ y, F0 y ∂μ) / G.mass (K - n)))
        change Tendsto
          ((fun x : ℝ => Real.log x / G.mass (K - n)) ∘
            (fun j => ∫ y, Fseq j y ∂μ)) atTop
          (𝓝 (Real.log (∫ y, F0 y ∂μ) / G.mass (K - n)))
        exact hresult
      ·
        let A' := A + |Real.log I| / G.mass (K - n)
        let B' := B * D
        have hA' : 0 ≤ A' := by
          dsimp [A']
          positivity
        have hB' : 0 ≤ B' := mul_nonneg hB hD
        refine ⟨A', B', ?_⟩
        refine ⟨hA', hB', ?_⟩
        intro p
        let f : GaussianVarianceGrid.Drivers J → ℝ := fun y =>
          Real.exp (G.mass (K - n) * gaussianVariancePotential G n
            (p.1, G.replaceBlock (K - n) p.2 y))
        let Cz := Real.exp (G.mass (K - n) * A + c * ‖p.2‖)
        have hmap : Continuous (fun y : GaussianVarianceGrid.Drivers J =>
            (p.1, G.replaceBlock (K - n) p.2 y)) := by
          have hpair : Continuous (fun y : GaussianVarianceGrid.Drivers J => (p.2, y)) := by
            fun_prop
          have hr := (gaussianVariance_replaceBlock_continuous G (K - n)).comp hpair
          exact Continuous.prodMk continuous_const hr
        have hv := hcont.comp hmap
        have hmeas : AEStronglyMeasurable f
            (stdGaussian (GaussianVarianceGrid.Drivers J)) := by
          change AEStronglyMeasurable
            (fun y => Real.exp (G.mass (K - n) *
              gaussianVariancePotential G n (p.1, G.replaceBlock (K - n) p.2 y))) _
          exact ((Real.continuous_exp.comp (continuous_const.mul hv)).measurable).aestronglyMeasurable
        have hdom (y : GaussianVarianceGrid.Drivers J) : f y ≤ Cz * Real.exp (c * ‖y‖) := by
          have hval := hgrowth (p.1, G.replaceBlock (K - n) p.2 y)
          have hrep := replaceBlock_norm_le G (K - n) p.2 y
          have hexp : G.mass (K - n) * gaussianVariancePotential G n
                (p.1, G.replaceBlock (K - n) p.2 y) ≤
              G.mass (K - n) * A + c * ‖p.2‖ + c * ‖y‖ := by
            calc
              _ ≤ G.mass (K - n) * (A + B *
                    ‖G.replaceBlock (K - n) p.2 y‖) :=
                    mul_le_mul_of_nonneg_left hval hm.le
              _ ≤ G.mass (K - n) * A + c * (‖p.2‖ + ‖y‖) := by
                    dsimp [c, D]
                    have hmb : 0 ≤ G.mass (K - n) * B := mul_nonneg hm.le hB
                    nlinarith [mul_le_mul_of_nonneg_left hrep hmb]
              _ = G.mass (K - n) * A + c * ‖p.2‖ + c * ‖y‖ := by ring
          calc
            f y ≤ Real.exp (G.mass (K - n) * A + c * ‖p.2‖ + c * ‖y‖) := by
              exact Real.exp_le_exp.mpr hexp
            _ = Cz * Real.exp (c * ‖y‖) := by
                  dsimp [Cz]
                  rw [← Real.exp_add]
        have hfint : Integrable f (stdGaussian (GaussianVarianceGrid.Drivers J)) :=
          (hIint.const_mul Cz).mono' hmeas (Filter.Eventually.of_forall fun y => by
            simpa [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hdom y)
        have hIf : (∫ y, f y ∂stdGaussian (GaussianVarianceGrid.Drivers J)) ≤ Cz * I := by
          calc
            (∫ y, f y ∂stdGaussian (GaussianVarianceGrid.Drivers J)) ≤
                ∫ y, Cz * Real.exp (c * ‖y‖) ∂stdGaussian (GaussianVarianceGrid.Drivers J) :=
              integral_mono hfint (hIint.const_mul Cz) hdom
            _ = Cz * I := by simp [I, MeasureTheory.integral_const_mul]
        have hpos : 0 < ∫ y, f y ∂stdGaussian (GaussianVarianceGrid.Drivers J) :=
          integral_exp_pos (by simpa [f] using hfint)
        have hlog : Real.log (∫ y, f y ∂stdGaussian (GaussianVarianceGrid.Drivers J)) ≤
            G.mass (K - n) * A + c * ‖p.2‖ + Real.log I := by
          calc
            _ ≤ Real.log (Cz * I) := Real.log_le_log hpos (by simpa [Cz] using hIf)
            _ = G.mass (K - n) * A + c * ‖p.2‖ + Real.log I := by
              rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hIpos)]
              simp [Real.log_exp]
        change Real.log (∫ y, f y ∂stdGaussian (GaussianVarianceGrid.Drivers J)) /
          G.mass (K - n) ≤ A' + B' * ‖p.2‖
        apply (div_le_iff₀ hm).2
        calc
          Real.log (∫ y, f y ∂stdGaussian (GaussianVarianceGrid.Drivers J)) ≤
              G.mass (K - n) * A + c * ‖p.2‖ + Real.log I := hlog
          _ ≤ G.mass (K - n) * A + G.mass (K - n) * (B * D) * ‖p.2‖ +
                |Real.log I| := by
              dsimp [c]
              nlinarith [le_abs_self (Real.log I)]
          _ = (A' + B' * ‖p.2‖) * G.mass (K - n) := by
              dsimp [A', B']
              field_simp [ne_of_gt hm]
              ring

public theorem affineVarianceConcavityEndpointVarianceLimit_of_deps :
    AffineVarianceConcavityEndpointVarianceLimitStatement := by
  intro N J K G
  let P := GaussianVarianceParam G
  have hgood := gaussianVariance_potential_good G (K + 1) (le_refl _)
  rcases hgood with ⟨hcont, _⟩
  have hroot : Continuous (fun θ : P => G.root (θ : ℝ)) := by
    have hparam : Continuous (fun θ : P =>
        (θ, (0 : GaussianVarianceGrid.Drivers J))) :=
      Continuous.prodMk continuous_id continuous_const
    have hcv : Continuous (fun θ : P =>
        gaussianVariancePotential G (K + 1) (θ, (0 : GaussianVarianceGrid.Drivers J))) :=
      hcont.comp hparam
    convert hcv using 1
    funext θ
    simp [gaussianVariancePotential, GaussianVarianceGrid.root, GaussianVarianceGrid.node]
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun θ : GaussianVarianceParam G => G.root (θ : ℝ))
  exact hroot

end SKUpper
