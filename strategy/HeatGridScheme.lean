module
public import HeatGridLaw
public import FRSB.CDFMeasureExt
public import Paper.ParisiSchemeMeasure
public import Paper.ParisiPDEFormula

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical ENNReal

namespace SKSharp.Heat.GridLaw
noncomputable section

open Paper QuantitativePaper QuantitativeFollowup SpinGlass.Targets

variable (G : GridLaw)

abbrev steps : ℕ := G.height - 2

theorem steps_add_two : G.steps+2 = G.height := by have := G.height_ge; exact Nat.sub_add_cancel this

theorem upward_previous : G.upward (G.steps+1) = G.clock 2 := by
  rw [GridNodes.clock,show G.height+1-2 = G.steps+1 by have := G.steps_add_two; omega]

def forwardMass (p : ℕ) : ℝ := if p=0 then 0 else G.cdf (G.upward p)

theorem forwardMass_mono : Monotone G.forwardMass := by
  intro i j h
  by_cases hi : i=0
  · by_cases hj : j=0
    · simp [forwardMass,hi,hj]
    · simpa [forwardMass,hi,hj,← G.cdf_eq] using parisiCDF_nonneg G.profile ↑(G.upward j)
  · have hj : j ≠ 0 := by omega
    simpa only [forwardMass,ite_eq_right hi,ite_eq_right hj] using G.cdf_mono (G.upward_mono h)

def scheme : RSBScheme G.steps where
  q p := G.upward p
  q_zero := by rw [G.upward_zero]; rfl
  q_top := by rw [G.steps_add_two,G.upward_height]; rfl
  q_mono := fun p _ => G.upward_mono (Nat.le_succ p)
  m := G.forwardMass
  m_zero := by simp [forwardMass]
  m_top := by
    rw [forwardMass,ite_eq_right (by omega : G.steps+1 ≠ 0),G.upward_previous,G.top_previous]
  m_mono := fun p _ => G.forwardMass_mono (Nat.le_succ p)

theorem scheme_first_zero : G.scheme.q 1 = 0 := by change (G.upward 1 : ℝ)=0; rw [G.upward_one]; rfl

theorem scheme_first_mass : G.scheme.m 1 = G.floor := by
  change G.forwardMass 1 = _
  simp [forwardMass,G.upward_one,G.cdf_zero]

theorem actual_cdf_cell {p : ℕ} (hp : 0 < p) (hP : p < G.height)
    {t : ℝ} (ht : t ∈ Ico (G.scheme.q p) (G.scheme.q (p+1))) :
    parisiCDF G.profile t = G.cdf (G.upward p) := by
  let h := G.height-p
  have hh : 0 < h := by dsimp [h]; omega
  have hH : h < G.height := by dsimp [h]; omega
  have h₁ : G.clock h = G.upward (p+1) := by
    rw [GridNodes.clock,show G.height+1-h = p+1 by dsimp [h]; omega]
  have h₂ : G.clock (h+1) = G.upward p := by
    rw [GridNodes.clock,show G.height+1-(h+1) = p by dsimp [h]; omega]
  have hc : t ∈ Icc (0:ℝ) 1 := ⟨(G.upward p).property.1.trans ht.1,ht.2.le.trans (G.upward (p+1)).property.2⟩
  let T : ClockLevel := ⟨t,hc⟩
  have hcut := G.adjacent_cut hh hH
  rw [h₁,h₂] at hcut
  have htA : Iic T =ᵐ[G.free] Iic (G.upward p) := by
    filter_upwards [hcut] with q hq
    apply propext
    exact ⟨fun h => (Iff.of_eq hq).mp (h.trans_lt ht.2),fun h => h.trans ht.1⟩
  change parisiCDF G.profile (T:ℝ) = _
  rw [G.cdf_eq]
  change G.floor + G.free.real (Iic T) = G.floor + G.free.real (Iic (G.upward p))
  rw [measureReal_congr htA]

theorem scheme_profile : parisiSchemeMeasure G.scheme = G.profile := by
  apply FRSB.eq_of_parisiCDF_ae_eq
  apply Eventually.of_forall
  intro t
  by_cases ht0 : t < 0
  · rw [FRSB.parisiCDF_eq_zero_of_lt_zero _ ht0,FRSB.parisiCDF_eq_zero_of_lt_zero _ ht0]
  by_cases ht1 : 1 ≤ t
  · rw [parisiCDF_eq_one_of_one_le _ ht1,parisiCDF_eq_one_of_one_le _ ht1]
  let A := (Finset.Icc 1 G.height).filter (fun p => G.scheme.q p ≤ t)
  have hA : A.Nonempty := by
    refine ⟨1,?_⟩
    simp only [A,Finset.mem_filter,Finset.mem_Icc,le_refl,true_and,G.scheme_first_zero]
    exact ⟨by have := G.height_ge; omega,le_of_not_gt ht0⟩
  let p := A.max' hA
  have hp : p ∈ A := A.max'_mem hA
  have hP : p ∈ Finset.Icc 1 G.height := (Finset.mem_filter.mp hp).1
  have hl : 0 < p := (Finset.mem_Icc.mp hP).1
  have hh : p ≤ G.height := (Finset.mem_Icc.mp hP).2
  have hpt : G.scheme.q p ≤ t := (Finset.mem_filter.mp hp).2
  have hp' : p < G.height := by
    refine lt_of_le_of_ne hh (fun he => ?_)
    rw [he,← G.steps_add_two,G.scheme.q_top] at hpt
    exact ht1 hpt
  have hnext : t < G.scheme.q (p+1) := by
    by_contra hn
    have hj : p+1 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,le_of_not_gt hn⟩
    have := A.le_max' _ hj
    change p+1 ≤ p at this
    omega
  have ht : t ∈ Ico (G.scheme.q p) (G.scheme.q (p+1)) := ⟨hpt,hnext⟩
  rw [parisiCDF_scheme_cell G.scheme (by have := G.steps_add_two; omega) ht,G.actual_cdf_cell hl hp' ht]
  simp [scheme,forwardMass,show p ≠ 0 by omega]

def rowSchedule (n : ℕ) (β t : ℝ) (hβ : 0 ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (clock : ℝ → ℝ) (hm : Monotone clock) (h0 : clock 0 = 0) (h1 : clock 1 = 1) :
    SKRow.Schedule n G.steps where
  scheme := G.scheme
  first_zero := G.scheme_first_zero
  floor := G.floor
  floor_pos := G.floor_pos
  floor_le := G.scheme_first_mass.ge
  beta := β
  beta_nonneg := hβ
  oldTime := t
  oldTime_range := ht
  clock := clock
  clock_mono := hm
  clock_zero := h0
  clock_one := h1

theorem rowSchedule_level (n : ℕ) (β t : ℝ) (hβ : 0 ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (clock : ℝ → ℝ) (hm : Monotone clock) (h0 : clock 0 = 0) (h1 : clock 1 = 1) (j : ℕ) :
    (G.rowSchedule n β t hβ ht clock hm h0 h1).level j = (G.clock j : ℝ) := by
  cases j with
  | zero =>
    change 1 = (G.upward (G.height+1-0) : ℝ)
    rw [show G.height+1-0=G.height+1 by rfl]
    have h : G.upward (G.height+1) = 1 := by
      apply le_antisymm (show G.upward (G.height+1) ≤ (1:ClockLevel) from (G.upward _).property.2)
      exact G.upward_height ▸ G.upward_mono (Nat.le_succ _)
    rw [h]
    rfl
  | succ j =>
    change (G.upward (G.steps+2-j) : ℝ) = (G.upward (G.height+1-(j+1)) : ℝ)
    rw [G.steps_add_two,show G.height+1-(j+1)=G.height-j by omega]

theorem rowSchedule_mass (n : ℕ) (β t : ℝ) (hβ : 0 ≤ β) (ht : t ∈ Icc (0:ℝ) 1)
    (clock : ℝ → ℝ) (hm : Monotone clock) (h0 : clock 0 = 0) (h1 : clock 1 = 1) (j : ℕ) :
    (G.rowSchedule n β t hβ ht clock hm h0 h1).mass j = G.mass j := by
  cases j with
  | zero => exact G.mass_zero.symm
  | succ j =>
    change vectorRootInterpolationMass G.scheme G.floor j = G.mass (j+1)
    unfold vectorRootInterpolationMass mass
    rw [ite_eq_right (by omega : j+1 ≠ 0)]
    have he : j<G.steps+1 ↔ j+1<G.height := by have := G.steps_add_two; omega
    by_cases hj : j < G.steps+1
    · rw [ite_eq_left hj,ite_eq_left (he.mp hj)]
      change (if G.steps+1-j=0 then 0 else G.cdf (G.upward (G.steps+1-j))) = _
      rw [ite_eq_right (by omega : G.steps+1-j ≠ 0),GridNodes.clock]
      rw [show G.height+1-(j+1+1)=G.steps+1-j by have := G.steps_add_two; omega]
    · simp only [ite_eq_right hj,ite_eq_right (fun h => hj (he.mpr h))]

end
end SKSharp.Heat.GridLaw
