module
public import Core

@[expose] public section

open MeasureTheory Set FRSB
namespace SKSharp
noncomputable section

def ramp (x : ℝ) := 10*x^3 - 15*x^4 + 6*x^5

theorem rampDeriv (x : ℝ) : HasDerivAt ramp (30*x^2*(1-x)^2) x := by
  convert! ((((hasDerivAt_id' x).pow 3).const_mul 10).sub
    (((hasDerivAt_id' x).pow 4).const_mul 15)).add
    (((hasDerivAt_id' x).pow 5).const_mul 6) using 1
  norm_num
  ring

theorem rampMono : Monotone ramp :=
  monotone_of_hasDerivAt_nonneg rampDeriv (fun x =>
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))

def stepCDF (q R t : ℝ) := ramp (max 0 (min 1 ((t-(q-R))/R)))

theorem stepMono (q : ℝ) {R : ℝ} (hR : 0 < R) : Monotone (stepCDF q R) :=
  fun _ _ h => rampMono (max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hR.le)))

theorem stepCont (q R : ℝ) : Continuous (stepCDF q R) := by
  have h : Continuous ramp := by unfold ramp; fun_prop
  exact h.comp (show Continuous (fun t => max 0 (min 1 ((t-(q-R))/R))) by fun_prop)

theorem stepZero {q R t : ℝ} (hR : 0 < R) (ht : t ≤ q-R) : stepCDF q R t = 0 := by
  unfold stepCDF
  rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) hR.le))]
  norm_num [ramp]

theorem stepOne {q R t : ℝ} (hR : 0 < R) (ht : q ≤ t) : stepCDF q R t = 1 := by
  unfold stepCDF
  rw [min_eq_left ((one_le_div hR).mpr (by linarith)),max_eq_right zero_le_one]
  norm_num [ramp]

variable {β s R z : ℝ}

def initial (β s z : ℝ) := max s (equilibrium β z)

theorem initialMono (β s : ℝ) : Monotone (initial β s) :=
  monotone_const.max (Paper.parisiCDF_monotone _)

theorem clip (hs : 0 ≤ s) (β z : ℝ) : |initial β s z - equilibrium β z| ≤ s := by
  have h : 0 ≤ equilibrium β z := Paper.parisiCDF_nonneg _ _
  unfold initial
  rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
  exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

namespace Core

variable (J : Core β)

def topMass := 1 - smoothPart β J.q

def regular (z : ℝ) := smoothPart β (projIcc 0 J.q J.top.1.le z)

def spreadCDF (s R z : ℝ) := max s (J.regular z + J.topMass * stepCDF J.q R z)

theorem left (hb : 0 < β) {x : ℝ} (hx : x ∈ Ico (0:ℝ) J.q) :
    equilibrium β x = smoothPart β x :=
  parisiCDF_eq_momentQuotient_on_support_interval β hb.ne' _ (isParisiMinimizer_selected β 0)
    J.q J.top.1 J.top.2.le J.support x hx

theorem tail {x : ℝ} (hx : J.q ≤ x) : equilibrium β x = 1 :=
  parisiCDF_eq_one_above_support _ (fun _ hy => (J.support ▸ hy : _ ∈ Icc (0:ℝ) J.q).2) hx

theorem nonnegative (hb : 0 < β) : 0 ≤ J.topMass := by
  apply sub_nonneg.mpr
  unfold smoothPart
  rw [← momentQuotient_terminal_mass_of_support_interval β hb.ne' _
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support]
  exact measureReal_le_one

theorem regularMono (hb : 0 < β) : Monotone J.regular := by
  have h := (parisiSmoothDensity_regular_of_support_interval β hb.ne' _
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support).2
  intro x y hxy
  let p := projIcc 0 J.q J.top.1.le
  have hu : (p x : ℝ) ≤ p y := monotone_projIcc _ hxy
  change smoothPart β (p x) ≤ smoothPart β (p y)
  rcases hu.eq_or_lt with he|hlt
  · rw [he]
  obtain ⟨z,hz,e⟩ := secantDensity hb J.top J.support (p x).property.1 (p y).property.2 hlt
  exact sub_nonneg.mp ((mul_nonneg
    (h z ⟨(p x).property.1.trans hz.1.le,hz.2.le.trans (p y).property.2⟩)
    (sub_nonneg.mpr hlt.le)).trans_eq e.symm)

theorem spreadMono (hb : 0 < β) (s : ℝ) (hR : 0 < R) : Monotone (J.spreadCDF s R) :=
  monotone_const.max ((J.regularMono hb).add
    ((stepMono J.q hR).const_mul (J.nonnegative hb)))

theorem spreadCont (hb : 0 < β) (s R : ℝ) : Continuous (J.spreadCDF s R) := by
  have h := (moments_contDiffOn_on_support_interval β hb.ne' _
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support).2.continuousOn
  have hu : Continuous J.regular :=
    (continuousOn_iff_continuous_domRestrict.mp h).comp continuous_projIcc
  exact continuous_const.max (hu.add (continuous_const.mul (stepCont _ _)))

theorem spreadAt (hs : s ≤ 1) (hR : 0 < R) (hz : J.q ≤ z) :
    J.spreadCDF s R z = 1 := by
  have he : (projIcc 0 J.q J.top.1.le z : ℝ) = J.q :=
    le_antisymm (projIcc 0 J.q J.top.1.le z).property.2
      (by simpa using (show (projIcc 0 J.q J.top.1.le J.q : ℝ) ≤ projIcc 0 J.q J.top.1.le z
        from monotone_projIcc _ hz))
  unfold spreadCDF regular topMass
  rw [he,stepOne hR hz,mul_one,add_sub_cancel,max_eq_right hs]

theorem spreadBefore (hb : 0 < β) (s : ℝ) (hR : 0 < R) (hz : 0 ≤ z) (ht : z ≤ J.q-R) :
    J.spreadCDF s R z = initial β s z := by
  have hz' : z ∈ Ico (0:ℝ) J.q := ⟨hz,by linarith⟩
  unfold spreadCDF regular initial
  rw [stepZero hR ht,mul_zero,add_zero,projIcc_of_mem _ (Ico_subset_Icc_self hz'),J.left hb hz']

theorem spreadAbove (hb : 0 < β) (hs : s ≤ 1) (hR : 0 < R) (hz : 0 ≤ z) :
    initial β s z ≤ J.spreadCDF s R z := by
  rcases lt_or_ge z J.q with h|h
  · have hx : 0 ≤ stepCDF J.q R z :=
      (show 0 = ramp 0 by norm_num [ramp]).trans_le (rampMono (le_max_left _ _))
    unfold spreadCDF regular initial
    rw [J.left hb ⟨hz,h⟩,projIcc_of_mem _ ⟨hz,h.le⟩]
    exact max_le_max le_rfl (le_add_of_nonneg_right (mul_nonneg (J.nonnegative hb) hx))
  rw [J.spreadAt hs hR h,initial,J.tail h,max_eq_right hs]

theorem inside (J : Core β) : Icc J.a J.c ⊆ Ioo (0:ℝ) 1 :=
  fun _ h => ⟨J.start.trans_le h.1,h.2.trans_lt (J.interior.trans J.top.2)⟩

theorem coreEq (hs : s ≤ equilibrium β J.a) {t : ℝ} (ht : t ∈ Icc J.a J.c) :
    initial β s t = equilibrium β t :=
  max_eq_right (hs.trans (Paper.parisiCDF_monotone _ ht.1))

end Core
end
end SKSharp
