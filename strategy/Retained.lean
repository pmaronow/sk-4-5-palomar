module
public import Oscillation

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup QuantitativePaper FourPapersCommon
open scoped Classical
namespace SKSharp
noncomputable section

theorem retained_card {β B M L δ R A r : ℝ} {J : Core β} {n : ℕ}
    {l : Fin n → ℝ} {D : Trial} (d : Design D J l B M L δ R) (v : Fin n → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v)
    (hρ : 0 < D.ρ) (hd : defect D ≤ A*R^2) (_hA : 0 < A) (hr : 0 < r)
    (hs : 64*L*B*A*R^2 < r^3) :
    7*n < 8*(Finset.univ.filter (fun i => L*windowCost D (l i) L < r^3/8)).card := by
  let good : Fin n → Prop := fun i => L*windowCost D (l i) L < r^3/8
  let bad := Finset.univ.filter fun i => ¬good i
  have hL := d.tiling.length
  have hB := d.positive
  have hn : 0 < (n:ℝ) := by
    by_contra! hn
    have hc := d.tiling.cover
    have hw := J.width
    nlinarith only [hc,hw,mul_nonpos_of_nonpos_of_nonneg hn hL.le]
  have hsum := windowSum D hρ l (show 0 ≤ B*↑n by positivity) (d.dominates v hf)
  have hbudget : (∑ i, L*windowCost D (l i) L) < (n:ℝ)*(r^3/64) := by
    rw [← Finset.mul_sum]
    calc
      L*(∑ i, windowCost D (l i) L) ≤ L*((B*n)*(A*R^2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hL.le
      _ = (n:ℝ)*((64*L*B*A*R^2)/64) := by ring
      _ < (n:ℝ)*(r^3/64) := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hs (by norm_num)) hn
  have hcost : (bad.card:ℝ)*(r^3/8) ≤ ∑ i, L*windowCost D (l i) L := by
    calc
      (bad.card:ℝ)*(r^3/8) = ∑ _i ∈ bad, r^3/8 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, L*windowCost D (l i) L := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_not_gt ((Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, L*windowCost D (l i) L :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg hL.le (windowCost_nonneg D (l i) L))
  have hbad : 8*bad.card < n := by
    have h : 8*(bad.card:ℝ)*(r^3/64) < (n:ℝ)*(r^3/64) := by
      convert hcost.trans_lt hbudget using 1; ring
    exact_mod_cast (lt_of_mul_lt_mul_right h (by positivity : 0 ≤ r^3/64))
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) good
  change 7*n < 8*(Finset.univ.filter good).card
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  change (Finset.univ.filter good).card + bad.card = n at hcard
  omega

private theorem meanErrorOnWindow (D : Trial) {l L : ℝ} (hρ : 0 < D.ρ) (hL : 0 < L)
    (hi : Icc (l-L) (l+2*L) ⊆ Icc (0:ℝ) 1) :
    (∫ z in Ioc (l-L) (l+2*L), (realMean D D.profile z-z)^2) ≤
      L*windowCost D l L := by
  let π := projIcc (0:ℝ) 1 zero_le_one
  have hcMean : Continuous (realMean D D.profile) :=
    continuous_vectorMeanOverlapReal D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hc : Continuous (fun z => (realMean D D.profile z-z)^2) := by fun_prop
  have hf : Measurable (localMoment D) :=
    QuantitativePaper.measurable_vectorConditionalReplicaDefect D.positiveSize D.profile.val D.β
      (oldTime D) D.s D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hI : IntegrableOn (fun z => localMoment D (π z)) (Ioc (l-L) (l+2*L)) := by
    apply (integrable_const (4:ℝ)).mono' (hf.comp continuous_projIcc.measurable).aestronglyMeasurable
    filter_upwards with z
    obtain ⟨ha,hb⟩ := QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) (π z)
    change ‖localMoment D (π z)‖ ≤ 4
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ localMoment D (π z) from ha)]
    exact hb
  unfold windowCost
  rw [← windowIntegral l hL hf]
  apply integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hI
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have he := pointError D D.profile hρ (π z)
  have ht : ((π z : Level) : ℝ) = z := congrArg Subtype.val
    (projIcc_of_mem zero_le_one (hi (Ioc_subset_Icc_self hz)))
  change (realMean D D.profile z - (π z:ℝ))^2 ≤ localMoment D (π z) at he
  rwa [ht] at he

private theorem pointwiseWindowError {φ : ℝ → ℝ} (hm : Monotone φ) (hc : Continuous φ)
    {a b r x : ℝ} (hr : 0 < r) (hl : a ≤ x-r/2) (hu : x+r/2 ≤ b)
    (he : (∫ z in Ioc a b, (φ z-z)^2) < r^3/8) : |φ x-x| ≤ r := by
  have avoid {s : ℝ} (hs : Ioc s (s+r/2) ⊆ Ioc a b)
      (h : ∀ z ∈ Ioc s (s+r/2), r/2 ≤ |φ z-z|) : False := by
    have hi : IntegrableOn (fun z => (φ z-z)^2) (Ioc a b) :=
      (show Continuous (fun z => (φ z-z)^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h₁ := setIntegral_mono_set hi (.of_forall (fun z => sq_nonneg _)) (.of_forall hs)
    have h₂ : (∫ _ in Ioc s (s+r/2), (r/2)^2) ≤ ∫ z in Ioc s (s+r/2), (φ z-z)^2 := by
      apply integral_mono_ae (integrable_const _) (hi.mono_set hs)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (h z hz) 2
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      max_eq_left (by linarith)] at h₂
    have hbad := h₂.trans_lt (h₁.trans_lt he)
    ring_nf at hbad
    exact (lt_irrefl _ hbad)
  refine abs_le.mpr ⟨?_,?_⟩
  · by_contra! h
    refine avoid (s := x-r/2) (Ioc_subset_Ioc hl (by linarith)) ?_
    intro z hz
    have hz' : z ≤ x := by linarith [hz.2]
    exact (show r/2 ≤ -(φ z-z) by linarith [hm hz',hz.1]).trans (neg_le_abs _)
  · by_contra! h
    refine avoid (s := x) (Ioc_subset_Ioc (by linarith) hu) ?_
    intro z hz
    exact (show r/2 ≤ φ z-z by linarith [hm hz.1.le,hz.2]).trans (le_abs_self _)

theorem retained_control (D : Trial) {l L r : ℝ} (hs : 4*r ≤ L) (hr : 0 < r)
    (hρ : 0 < D.ρ) (hi : Icc (l-L) (l+2*L) ⊆ Icc (0:ℝ) 1)
    (he : L*windowCost D l L < r^3/8) :
    (∀ x ∈ Icc l (l+L), |realMean D D.profile x-x| ≤ r) ∧
    (∀ u ∈ Icc (l-L/2) (l+L+L/2), ∃ y ∈ Icc (l-L) (l+2*L),
      clock D D.profile y = u ∧ |y-u| ≤ r) := by
  have hL : 0 < L := by linarith
  have hMean : Continuous (realMean D D.profile) :=
    continuous_vectorMeanOverlapReal D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  constructor
  · intro x hx
    exact pointwiseWindowError (realMeanMono D D.profile hρ) hMean hr
      (by linarith [hx.1]) (by linarith [hx.2]) ((meanErrorOnWindow D hρ hL hi).trans_lt he)
  · intro u hu
    let a := min u (l+L)
    have ha : l-L/2 ≤ a := le_min hu.1 (by linarith)
    have hb : a ≤ l+L := min_le_right _ _
    have huw : u ∈ Icc a (a+L/2) := ⟨min_le_left _ _,by
      dsimp [a]
      rcases le_total u (l+L) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; exact hu.2⟩
    have hI : IntegrableOn (fun z => (clock D D.profile z-z)^2) (Ioc (l-L) (l+2*L)) := by
      have hc := clockCont D D.profile
      exact (show Continuous (fun z => (clock D D.profile z-z)^2) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hd : Icc (a-L/2) (a+2*(L/2)) ⊆ Icc (l-L) (l+2*L) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hd' : Ioc (a-L/2) (a+2*(L/2)) ⊆ Ioc (l-L) (l+2*L) :=
      Ioc_subset_Ioc (by linarith) (by linarith)
    have herr := (setIntegral_mono_set hI (.of_forall (fun z => sq_nonneg _)) (.of_forall hd')).trans_lt
      ((errorOnWindow D D.profile hρ hL hi).trans_lt he)
    obtain ⟨y,hy,hclock,hnear⟩ := bracketed (clockMono D D.profile hρ).monotone
      (clockCont D D.profile) hr (show r ≤ L/2 by linarith) herr huw
    exact ⟨y,hd hy,hclock,hnear⟩

end
end SKSharp
