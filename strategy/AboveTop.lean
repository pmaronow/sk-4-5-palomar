module
public import Core
public import FRSB.GammaEndpoints
public import FRSB.TerminalOverlap

@[expose] public section

open Set Filter MeasureTheory FRSB Paper
open scoped Topology
namespace SKSharp
noncomputable section

private theorem boundedRight {f : ℝ → ℝ} {q B : ℝ} (h : ContinuousAt f q)
    (hq : q < 1) (hB : f q < B) : ∃ u ∈ Ioo q 1, ∀ x ∈ Icc q u, f x < B := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (h.eventually_lt (continuousAt_const (y := B)) hB)
  let d := min (ε/2) ((1-q)/2)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have hd₁ : d ≤ ε/2 := min_le_left _ _
  have hd₂ : d ≤ (1-q)/2 := min_le_right _ _
  refine ⟨q+d,⟨by linarith,by linarith⟩,fun x hx => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith [hx.2]

variable {β : ℝ} (J : Core β)

private abbrev μβ (β : ℝ) := parisiMinimizer β 0

private theorem support_cdf_one {x : ℝ} (hx : J.q ≤ x) : parisiCDF (μβ β) x = 1 :=
  parisiCDF_eq_one_above_support _ (fun _ hy => (J.support ▸ hy).2) hx

private theorem support_right_min (hβ : β ≠ 0) :
    ∀ x ∈ Icc (0:ℝ) 1, optimalityPotential β hβ (μβ β) J.q ≤
      optimalityPotential β hβ (μβ β) x := by
  have hq : J.q ∈ parisiSupport (μβ β) := J.support.symm ▸ ⟨J.top.1.le,le_rfl⟩
  obtain ⟨u,hu,he⟩ := hq
  rw [← he]
  exact optimalityPotential_min_of_support β hβ _ (isParisiMinimizer_selected β 0) u hu

private theorem top_second_neg (hβ : β ≠ 0) : GammaSecond β (μβ β) J.q < 0 := by
  let μ := μβ β
  have hq : J.q ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self J.top
  have hm : momentQuotient β μ J.q ≤ 1 := by
    rw [← momentQuotient_terminal_mass_of_support_interval β hβ μ (isParisiMinimizer_selected β 0)
      J.q J.top.1 J.top.2.le J.support]
    exact measureReal_le_one
  have hden := quotientDenominator_pos β hβ μ J.q hq
  have hsecond : GammaSecond β μ J.q ≤ 0 := by
    rw [momentQuotient, div_le_iff₀ (by positivity : 0 < 2*quotientDenominator β μ J.q), one_mul] at hm
    rw [GammaSecond, support_cdf_one J le_rfl]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rcases hsecond.lt_or_eq with h|h
  · exact h
  exfalso
  have hthird : 0 < GammaThird β μ 1 J.q := by
    have hthird := GammaThird_pos_of_GammaSecond_zero β hβ μ J.q ⟨J.top.1,J.top.2.le⟩
    rw [support_cdf_one J le_rfl] at hthird
    exact hthird zero_lt_one h
  have hC3 : ContinuousOn (GammaThird β μ 1) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul (continuousOn_moment β hβ μ _)
  obtain ⟨u,hu,hpositive⟩ := boundedRight
    ((hC3.continuousAt (Icc_mem_nhds J.top.1 J.top.2)).neg) J.top.2
    (show -GammaThird β μ 1 J.q < 0 by linarith)
  have hclosed : Icc J.q u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc J.top.1.le hu.2.le
  have hopen : Ioo J.q 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_left J.top.1.le
  have hCDF (x : ℝ) (hx : x ∈ Ioo J.q 1) : parisiCDF μ x = 1 := support_cdf_one J hx.1.le
  have hC2 : ContinuousOn (GammaSecond β μ) (Icc J.q u) := by
    have hc : ContinuousOn (fun x => β^4*(quotientNumerator β μ x-2*quotientDenominator β μ x))
        (Icc J.q u) := continuousOn_const.mul (((continuousOn_quotientNumerator β hβ μ).mono hclosed).sub
          (continuousOn_const.mul ((continuousOn_quotientDenominator β hβ μ).mono hclosed)))
    refine hc.congr fun x hx => ?_
    rw [GammaSecond, support_cdf_one J hx.1, mul_one]
  have hmono2 : StrictMonoOn (GammaSecond β μ) (Icc J.q u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hC2
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_GammaSecond_of_constant_CDF β hβ μ 1 J.q 1 hopen hCDF
      ⟨hx.1,hx.2.trans hu.2⟩).deriv]
    have hh := hpositive x (Ioo_subset_Icc_self hx)
    change -GammaThird β μ 1 x < 0 at hh
    linarith
  have hmono1 : StrictMonoOn (GammaPrime β μ) (Icc J.q u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) ((continuousOn_GammaPrime β hβ μ).mono hclosed)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_GammaPrime_of_constant_CDF β hβ μ 1 J.q 1 hopen hCDF
      ⟨hx.1,hx.2.trans hu.2⟩).deriv, ← h]
    exact hmono2 ⟨le_rfl,hu.1.le⟩ (Ioo_subset_Icc_self hx) hx.1
  have hprime : GammaPrime β μ J.q = 1 :=
    GammaPrime_eq_one_on_support_interval β hβ μ (isParisiMinimizer_selected β 0)
      J.q J.top.1 J.top.2.le J.support J.q ⟨J.top.1.le,le_rfl⟩
  have hgamma : Gamma β μ J.q = J.q :=
    Gamma_eq_identity_on_support_interval β hβ μ (isParisiMinimizer_selected β 0)
      J.q J.support J.q ⟨J.top.1.le,le_rfl⟩
  have hmono0 : StrictMonoOn (fun x => Gamma β μ x-x) (Icc J.q u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (((continuousOn_Gamma β hβ μ).mono hclosed).sub continuousOn_id)
    intro x hx
    rw [interior_Icc] at hx
    rw [((hasDerivAt_Gamma_GammaPrime β hβ μ ⟨J.top.1.trans hx.1,hx.2.trans hu.2⟩).sub
      (hasDerivAt_id x)).deriv, sub_pos, ← hprime]
    exact hmono1 ⟨le_rfl,hu.1.le⟩ (Ioo_subset_Icc_self hx) hx.1
  have hanti : StrictAntiOn (optimalityPotential β hβ μ) (Icc J.q u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x _ => (hasDerivAt_optimalityPotential β hβ μ x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_optimalityPotential β hβ μ x).deriv,
      gammaPrimitive_eq β hβ μ (hclosed (Ioo_subset_Icc_self hx))]
    have hh := hmono0 (show J.q ∈ Icc J.q u from ⟨le_rfl,hu.1.le⟩) (Ioo_subset_Icc_self hx) hx.1
    simp only [hgamma,sub_self] at hh
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact (support_right_min J hβ u (hclosed ⟨hu.1.le,le_rfl⟩)).not_gt
    (hanti ⟨le_rfl,hu.1.le⟩ ⟨hu.1.le,le_rfl⟩ hu.1)

theorem equilibriumGamma_aboveTop {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc J.q 1,
      c*(x-J.q)^2 ≤ x-Gamma β (parisiMinimizer β 0) x := by
  let μ := μβ β
  let F := Gamma β μ
  let P := GammaPrime β μ
  let D := fun x => x-F x
  have hβ' := (zero_lt_one.trans hβ).ne'
  have hF : ContinuousOn F (Icc (0:ℝ) 1) := continuousOn_Gamma β hβ' μ
  have hP : ContinuousOn P (Icc (0:ℝ) 1) := continuousOn_GammaPrime β hβ' μ
  have hD : ContinuousOn D (Icc (0:ℝ) 1) := continuousOn_id.sub hF
  have hCDF (x : ℝ) (hx : x ∈ Ioo J.q 1) : parisiCDF μ x = 1 := support_cdf_one J hx.1.le
  have hqP : P J.q = 1 := GammaPrime_eq_one_on_support_interval β hβ' μ
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support J.q ⟨J.top.1.le,le_rfl⟩
  have hqF : F J.q = J.q := Gamma_eq_identity_on_support_interval β hβ' μ
    (isParisiMinimizer_selected β 0) J.q J.support J.q ⟨J.top.1.le,le_rfl⟩
  have hqD : D J.q = 0 := sub_eq_zero.mpr hqF.symm
  have hD' (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt D (1-P x) x :=
    (hasDerivAt_id x).sub (hasDerivAt_Gamma_GammaPrime β hβ' μ hx)
  let k := -GammaSecond β μ J.q / 2
  have hk : 0 < k := by unfold k; linarith [top_second_neg J hβ']
  let S := fun x => β^4*(quotientNumerator β μ x-2*quotientDenominator β μ x)
  have hS : ContinuousOn S (Icc (0:ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_quotientNumerator β hβ' μ).sub
      (continuousOn_const.mul (continuousOn_quotientDenominator β hβ' μ)))
  have hSides (x : ℝ) (hx : J.q ≤ x) : GammaSecond β μ x = S x := by
    rw [GammaSecond, support_cdf_one J hx, mul_one]
  have hS0 : S J.q < -k := by
    rw [← hSides _ le_rfl]
    dsimp [k]
    linarith [top_second_neg J hβ']
  obtain ⟨u,hu,hnegative⟩ := boundedRight (hS.continuousAt (Icc_mem_nhds J.top.1 J.top.2))
    J.top.2 hS0
  have hclosed : Icc J.q u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc J.top.1.le hu.2.le
  have hopen : Ioo J.q 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_left J.top.1.le
  have hmonoP : MonotoneOn (fun x => -P x-k*(x-J.q)) (Icc J.q u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -GammaSecond β μ x-k)
      (convex_Icc ..) (((hP.mono hclosed).neg).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hh := hasDerivAt_GammaPrime_of_constant_CDF β hβ' μ 1 J.q 1 hopen hCDF
        ⟨hx.1,hx.2.trans hu.2⟩
      have hd : HasDerivAt (fun y => -P y-k*(y-J.q)) (-GammaSecond β μ x-k) x := by
        simpa only [mul_one, Pi.sub_def, Pi.neg_def, id_eq] using
          hh.neg.sub (((hasDerivAt_id x).sub_const J.q).const_mul k)
      exact hd.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hh := hnegative x (Ioo_subset_Icc_self hx)
      rw [hSides x hx.1.le]
      linarith
  have hlocalP (x : ℝ) (hx : x ∈ Icc J.q u) : P x ≤ 1-k*(x-J.q) := by
    have hh := hmonoP (show J.q ∈ Icc J.q u from ⟨le_rfl,hu.1.le⟩) hx hx.1
    change -P J.q-k*(J.q-J.q) ≤ -P x-k*(x-J.q) at hh
    rw [hqP,sub_self,mul_zero,sub_zero] at hh
    linarith
  have hmonoD : MonotoneOn (fun x => D x-k/2*(x-J.q)^2) (Icc J.q u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1-P x-k*(x-J.q))
      (convex_Icc ..) ((hD.mono hclosed).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have ht : HasDerivAt (fun y => y-J.q) 1 x := (hasDerivAt_id x).sub_const _
      have hp : HasDerivAt (fun y => k/2*(y-J.q)^2) (k*(x-J.q)) x := by
        rw [show k*(x-J.q) = k/2*(1*(x-J.q)+(x-J.q)*1) by ring]
        simpa only [pow_two, Pi.mul_apply] using (ht.mul ht).const_mul (k/2)
      exact ((hD' x ⟨J.top.1.trans hx.1,hx.2.trans hu.2⟩).sub hp).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      linarith [hlocalP x (Ioo_subset_Icc_self hx)]
  have hlocal (x : ℝ) (hx : x ∈ Icc J.q u) : k/2*(x-J.q)^2 ≤ D x := by
    have hh := hmonoD (show J.q ∈ Icc J.q u from ⟨le_rfl,hu.1.le⟩) hx hx.1
    change D J.q-k/2*(J.q-J.q)^2 ≤ D x-k/2*(x-J.q)^2 at hh
    rw [hqD,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hh
    linarith
  have huP : P u < 1 := by
    linarith [hlocalP u ⟨hu.1.le,le_rfl⟩,mul_pos hk (sub_pos.mpr hu.1)]
  have huD : 0 < D u := (mul_pos (half_pos hk) (sq_pos_of_pos (sub_pos.mpr hu.1))).trans_le
    (hlocal _ ⟨hu.1.le,le_rfl⟩)
  have h1D : 0 < D 1 := sub_pos.mpr (Gamma_terminal_lt_one β μ)
  obtain ⟨s,_,hleft,hright⟩ := constantMassGammaShape β hβ' μ J.q 1 J.top.1.le J.top.2
    le_rfl (by rw [support_cdf_one J le_rfl]; exact zero_lt_one)
    (fun x hx => (support_cdf_one J hx.1).trans (support_cdf_one J le_rfl).symm)
  have hPleft {x : ℝ} (hx : x ∈ Icc u 1) (hx1 : x < 1) (hxs : x ≤ s) : P x ≤ 1 := by
    have h := hleft.antitoneOn
      (show u ∈ Ioc J.q s ∩ Ioo J.q 1 from ⟨⟨hu.1,hx.1.trans hxs⟩,hu⟩)
      (show x ∈ Ioc J.q s ∩ Ioo J.q 1 from
        ⟨⟨hu.1.trans_le hx.1,hxs⟩,hu.1.trans_le hx.1,hx1⟩) hx.1
    exact h.trans huP.le
  have hglobal {x : ℝ} (hx : x ∈ Icc u 1) : min (D u) (D 1) ≤ D x := by
    rcases hx.2.eq_or_lt with rfl|hx1
    · exact min_le_right _ _
    by_cases hPx : P x ≤ 1
    · have hm : MonotoneOn D (Icc u x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => 1-P y) (convex_Icc ..)
          (hD.mono (Icc_subset_Icc (J.top.1.le.trans hu.1.le) hx1.le)) ?_ ?_
        · intro y hy
          rw [interior_Icc] at hy
          exact (hD' y ⟨J.top.1.trans (hu.1.trans hy.1),hy.2.trans hx1⟩).hasDerivWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          apply sub_nonneg.mpr
          by_cases hys : y ≤ s
          · exact hPleft ⟨hy.1.le,(hy.2.trans hx1).le⟩ (hy.2.trans hx1) hys
          · have hh := hright.monotoneOn
              (show y ∈ Ico s 1 ∩ Ioo J.q 1 from
                ⟨⟨le_of_not_ge hys,hy.2.trans hx1⟩,hu.1.trans hy.1,hy.2.trans hx1⟩)
              (show x ∈ Ico s 1 ∩ Ioo J.q 1 from
                ⟨⟨(le_of_not_ge hys).trans hy.2.le,hx1⟩,hu.1.trans_le hx.1,hx1⟩) hy.2.le
            exact hh.trans hPx
      exact (min_le_left _ _).trans (hm ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1)
    · have hsx : s < x := lt_of_not_ge (fun hh => hPx (hPleft hx hx1 hh))
      have hm : AntitoneOn D (Icc x 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => 1-P y) (convex_Icc ..)
          (hD.mono (Icc_subset_Icc (J.top.1.le.trans (hu.1.le.trans hx.1)) le_rfl)) ?_ ?_
        · intro y hy
          rw [interior_Icc] at hy
          exact (hD' y ⟨J.top.1.trans (hu.1.trans_le (hx.1.trans hy.1.le)),hy.2⟩).hasDerivWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          apply sub_nonpos.mpr
          have hh := hright.monotoneOn
            (show x ∈ Ico s 1 ∩ Ioo J.q 1 from
              ⟨⟨hsx.le,hx1⟩,hu.1.trans_le hx.1,hx1⟩)
            (show y ∈ Ico s 1 ∩ Ioo J.q 1 from
              ⟨⟨(hsx.trans hy.1).le,hy.2⟩,hu.1.trans (hx.1.trans_lt hy.1),hy.2⟩) hy.1.le
          exact (le_of_lt (lt_of_not_ge hPx)).trans hh
      exact (min_le_right _ _).trans (hm ⟨le_rfl,hx.2⟩ ⟨hx.2,le_rfl⟩ hx.2)
  let c := min (k/2) (min (D u) (D 1))
  have hc : 0 < c := lt_min (half_pos hk) (lt_min huD h1D)
  refine ⟨c,hc,fun x hx => ?_⟩
  rcases le_or_gt x u with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hlocal x ⟨hx.1,h⟩)
  · exact ((mul_le_of_le_one_right hc.le (pow_le_one₀ (sub_nonneg.mpr hx.1)
      (by linarith [hx.2,J.top.1]))).trans (min_le_right _ _)).trans (hglobal ⟨h.le,hx.2⟩)

end
end SKSharp
