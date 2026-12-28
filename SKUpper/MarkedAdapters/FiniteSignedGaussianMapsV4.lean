module
public import SKUpper.MarkedAdapters.FiniteProfileSignedAmplitudeV4
import all SKUpper.Assemblies.III.PositiveTreeComparisonV2
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
open Set
open scoped Classical ContDiff NNReal

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

open private sourceTestDomain_positiveTime extendedMean_monotone from SKUpper.Assemblies.III.PositiveTreeComparisonV2

theorem strictMono_sourceAxisClockV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters) (i : Fin ((D.N-1)+2)) :
    StrictMono ((twoProbeRow D ζ).clock i) := by
  have hρ := sourceTestDomain_positiveTime dom
  have hp : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hm := extendedMean_monotone D hρ
  intro a b hab
  have hf : fieldSpeed D.β D.ρ * (a : ℝ) < fieldSpeed D.β D.ρ * (b : ℝ) :=
    mul_lt_mul_of_pos_left hab hp
  have hprobe (z : Level) :
      fieldSpeed D.β D.ρ * (a : ℝ) + (1-(z:ℝ))*incidentVariance D*extendedMean D a <
      fieldSpeed D.β D.ρ * (b : ℝ) + (1-(z:ℝ))*incidentVariance D*extendedMean D b :=
    add_lt_add_of_lt_of_le hf (mul_le_mul_of_nonneg_left (hm hab.le)
      (mul_nonneg (sub_nonneg.mpr z.property.2) (incidentVariance_nonneg D)))
  dsimp only [twoProbeRow]
  split_ifs
  all_goals first | simpa using hf | exact hprobe (ζ 0) | exact hprobe (ζ 1)

private def signedIncrement (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (i : Fin ((D.N-1)+2)) (t : ℝ) : ℝ :=
  let Δ := fun x => (twoProbeRow D (sourceAxis ζ color x)).clock i b -
    (twoProbeRow D (sourceAxis ζ color x)).clock i a
  (1-t^2)*Δ 0 + t^2*Δ 1

private theorem contDiff_signedIncrement (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (i : Fin ((D.N-1)+2)) (n : ℕ∞ω) :
    ContDiff ℝ n (signedIncrement D ζ color a b i) := by
  unfold signedIncrement
  fun_prop

private theorem contDiffOn_diagonalGaussianMap {m : ℕ}
    (v : Fin m → ℝ → ℝ) (U : Set ℝ) (n : ℕ∞ω)
    (h : ∀ i, ContDiffOn ℝ n (fun t => Real.sqrt ((v i t).toNNReal : ℝ)) U) :
    ContDiffOn ℝ n (fun t => rowGaussianDiagonal (fun i => (v i t).toNNReal)) U := by
  let K : Fin m → QuantitativePaper.Field m →L[ℝ] QuantitativePaper.Field m :=
    fun i => (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)
  have hMap (t : ℝ) : rowGaussianDiagonal (fun i => (v i t).toNNReal) =
      ∑ i, Real.sqrt ((v i t).toNNReal : ℝ) • K i := by
    apply ContinuousLinearMap.ext
    intro z
    ext j
    simp only [rowGaussianDiagonal_apply, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      K, smul_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
      smul_eq_mul,PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  apply (ContDiffOn.sum (s := Finset.univ) (fun i _ => (h i).smul contDiffOn_const)).congr
  intro t _
  exact hMap t

private theorem exists_symmetric_interval_of_closed_subset {U : Set ℝ}
    (hu : IsOpen U) (hs : Icc (-1 : ℝ) 1 ⊆ U) :
    ∃ r > 1, Ioo (-r) r ⊆ U := by
  obtain ⟨δ₀,hδ₀,hball₀⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hs ⟨le_rfl,by norm_num⟩))
  obtain ⟨δ₁,hδ₁,hball₁⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hs ⟨by norm_num,le_rfl⟩))
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  refine ⟨1+δ,by linarith,?_⟩
  intro x hx
  rcases lt_trichotomy x (-1) with hx₀ | rfl | hx₀
  · apply hball₀
    rw [Metric.mem_ball, Real.dist_eq,abs_of_neg (by linarith)]
    have hle : δ ≤ δ₀ := min_le_left _ _
    linarith [hx.1]
  · exact hs ⟨le_rfl,by norm_num⟩
  · by_cases hx₁ : x ≤ 1
    · exact hs ⟨hx₀.le,hx₁⟩
    · apply hball₁
      rw [Metric.mem_ball, Real.dist_eq,abs_of_pos (by linarith)]
      have hle : δ ≤ δ₁ := min_le_right _ _
      linarith [hx.2]

theorem finiteProfileSignedFieldMaps_smoothV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) {k : ℕ} (G : OriginalTree k) :
    ∃ r > 1, ∀ j < G.depth, ContDiffOn ℝ ∞
      (sourceSignedFieldMapV4 D ζ color (G.level (j+1)) (G.level j)) (Ioo (-r) r) := by
  let m := (D.N-1)+2
  let v := fun (j : Fin G.depth) (i : Fin m) =>
    signedIncrement D ζ color (G.level (j.1+1)) (G.level j.1) i
  let U := ⋂ j : Fin G.depth, ⋂ i : Fin m,
    if G.level (j.1+1) = G.level j.1 then univ else {t : ℝ | 0 < v j i t}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (contDiff_signedIncrement D ζ color _ _ i 0).continuous
  have hpos (j : Fin G.depth) (i : Fin m) (h : G.level (j.1+1) < G.level j.1)
      (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < v j i t := by
    have h₀ := sub_pos.mpr (strictMono_sourceAxisClockV4 D K tag dom (sourceAxis ζ color 0) i h)
    have h₁ := sub_pos.mpr (strictMono_sourceAxisClockV4 D K tag dom (sourceAxis ζ color 1) i h)
    have hsq : t^2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 (abs_le.mpr ht)
    change 0 < (1-t^2) * _ + t^2 * _
    by_cases hz : t = 0
    · simpa [hz] using h₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hsq) h₀.le)
        (mul_pos (sq_pos_of_ne_zero hz) h₁)
  have hsub : Icc (-1 : ℝ) 1 ⊆ U := by
    intro t ht
    refine mem_iInter.mpr fun j => mem_iInter.mpr fun i => ?_
    by_cases h : G.level (j.1+1) = G.level j.1
    · simp [h]
    · simp only [ite_eq_right h,mem_ofPred_eq]
      exact hpos j i (lt_of_le_of_ne (G.schedule.1 (Nat.le_succ _)) h) t ht
  obtain ⟨r,hr,hrU⟩ := exists_symmetric_interval_of_closed_subset hU hsub
  refine ⟨r,hr,fun j hj => ?_⟩
  let J : Fin G.depth := ⟨j,hj⟩
  let a := G.level (j+1)
  let b := G.level j
  have hcoord (i : Fin m) : ContDiffOn ℝ ∞ (fun t => Real.sqrt ((v J i t).toNNReal : ℝ)) (Ioo (-r) r) := by
    by_cases h : a = b
    · have hz : (fun t : ℝ => Real.sqrt ((v J i t).toNNReal : ℝ)) = fun _ => 0 := by
        funext t
        simp [v,signedIncrement,J,show G.level (j+1) = G.level j from h]
      rw [hz]
      exact contDiffOn_const
    · have hp (t : ℝ) (ht : t ∈ Ioo (-r) r) : 0 < v J i t := by
        have hh := mem_iInter.mp (mem_iInter.mp (hrU ht) J) i
        have hne : G.level (j+1) ≠ G.level j := h
        simpa only [J,ite_eq_right hne,mem_ofPred_eq] using hh
      have hC : ContDiffOn ℝ ∞ (fun t => Real.sqrt (v J i t)) (Ioo (-r) r) :=
        (contDiff_signedIncrement D ζ color a b i ∞).contDiffOn.sqrt (fun t ht => (hp t ht).ne')
      apply hC.congr
      intro t ht
      rw [Real.coe_toNNReal _ (hp t ht).le]
  have hdiag := contDiffOn_diagonalGaussianMap (v J) (Ioo (-r) r) ∞ hcoord
  change ContDiffOn ℝ ∞ (fun t => (rowGaussianEnergy m).comp
    (rowGaussianDiagonal (fun i => (v J i t).toNNReal))) (Ioo (-r) r)
  exact ((ContinuousLinearMap.compL ℝ (QuantitativePaper.Field m) (QuantitativePaper.Field m)
    (FiniteStateField (SourceSpin D))) (rowGaussianEnergy m)).contDiff.comp_contDiffOn hdiag

end SKUpper.Marked
