module
public import KTransition

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory StochasticCalculus Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 650000 in
private theorem scalarDynkin_grid_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [SigmaFiniteFiltration P V]
    {X d J : ℝ≥0 → Ω → ℝ} {σ : ℝ}
    (hc : BoundedDriftItoCharacteristics P V X d J σ)
    (β : ℝ) (hβ : β ≠ 0) (ν : Paper.ParisiMeasure) (n : ℕ)
    (F : MomentPolynomial) {a l r : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1-a) :
    scalarDynkinMoment P X β (parisiGridMeasure ν n) F a r -
      scalarDynkinMoment P X β (parisiGridMeasure ν n) F a l =
      ∫ t in l..r, ∫ ω, scalarDynkinSource X d β σ (parisiGridMeasure ν n) F a t ω ∂P := by
  let T := fun i => min (a+r) (parisiGradientMeshTime n (a+l) i) - a
  let S := fun t => ∫ ω, scalarDynkinSource X d β σ (parisiGridMeasure ν n) F a t ω ∂P
  let M := scalarDynkinMoment P X β (parisiGridMeasure ν n) F a
  let G := fun i => M (T i)-∫ t in l..T i, S t
  have hSi : ∀ t u, IntervalIntegrable S volume t u :=
    scalarDynkinSource_expected_intervalIntegrable hc β (parisiGridMeasure ν n) F a
  have hT0 (i : ℕ) : 0 ≤ T i := by
    dsimp only [T,parisiGradientMeshTime]
    exact sub_nonneg.mpr (le_min (by linarith only [hl,hlr])
      ((le_add_of_nonneg_right hl).trans (le_max_left _ _)))
  have hTstart : T 0 = l := by
    dsimp only [T]
    rw [parisiGradientMeshTime_zero n (add_nonneg ha.1 hl),min_eq_right (add_le_add_right hlr _),
      add_sub_cancel_left]
  have hTend : T (n+1) = r := by
    have h₁ : a+r ≤ 1 := by linarith only [hr]
    dsimp only [T]
    rw [parisiGradientMeshTime_terminal n ((add_le_add_right hlr _).trans h₁),min_eq_left h₁,
      add_sub_cancel_left]
  have hStep (i : ℕ) : T i ≤ T (i+1) :=
    sub_le_sub_right (min_le_min_left _ (parisiGradientMeshTime_mono n (a+l) (Nat.le_succ i))) _
  have htel := parisiGradientMesh_norm_telescope G (fun _ => 0) T (n+1)
    (fun _ _ => intervalIntegrable_const) (by
      intro i hi
      rcases (hStep i).eq_or_lt with heq | hlt
      · simp only [G,heq,sub_self,norm_zero,intervalIntegral.integral_zero,le_refl]
      · let s := parisiGridRSBScheme ν n
        obtain ⟨hq0,hq1⟩ := hjbGrid_cell_q ν n i hi
        have hq : s.q (i+1) < s.q (i+1+1) := by
          simpa only [s,hq0,hq1,show i+1+1=i+2 by omega] using hjbGridTime_step_lt n i
        have hgl : parisiGradientMeshTime n (a+l) i < parisiGradientMeshTime n (a+l) (i+1) := by
          contrapose! hlt
          exact sub_le_sub_right (min_le_min_left _ hlt) _
        have hcap : parisiGradientMeshTime n (a+l) i ≤ a+r := by
          contrapose! hlt
          dsimp only [T]
          rw [min_eq_left hlt.le,min_eq_left (hlt.le.trans ((parisiGradientMeshTime_mono n (a+l)) (Nat.le_succ i)))]
        have hcell := parisiGradientMeshTime_cell_subset n (a+l) i hgl
        have hLeft : s.q (i+1) ≤ a+T i := by
          have hh := (hcell ⟨le_rfl,hgl.le⟩).1
          simpa only [s,hq0,T,min_eq_right hcap,add_sub_cancel] using hh
        have hRight : a+T (i+1) ≤ s.q (i+1+1) := by
          have hh := (hcell ⟨hgl.le,le_rfl⟩).2
          dsimp only [T]
          rw [add_sub_cancel]
          exact (min_le_right _ _).trans (by simpa only [s,hq1,show i+1+1=i+2 by omega] using hh)
        have hh := scalarDynkin_finite_cell_closed hc β hβ s (p := i+1) (by omega) hq
          F a (T i) (T (i+1)) (hT0 i) hLeft (hStep i) hRight
        rw [parisiSchemeMeasure_grid_eq ν n] at hh
        change M (T (i+1))-M (T i) = ∫ t in T i..T (i+1), S t at hh
        have hS := intervalIntegral.integral_interval_sub_left (hSi l (T (i+1))) (hSi l (T i))
        have he : G (i+1)-G i = 0 := by dsimp only [G]; linarith only [hh,hS]
        rw [he,norm_zero,intervalIntegral.integral_zero])
  rw [hTstart,hTend,intervalIntegral.integral_zero] at htel
  have hz := norm_eq_zero.mp (le_antisymm htel (norm_nonneg _))
  simp only [G,hTstart,hTend,intervalIntegral.integral_same,sub_zero] at hz
  dsimp only [M,S] at hz
  linarith only [hz]

theorem scalarDynkin_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Filtration ℝ≥0 ‹MeasurableSpace Ω›} [SigmaFiniteFiltration P V]
    {X d J : ℝ≥0 → Ω → ℝ} {σ : ℝ}
    (hc : BoundedDriftItoCharacteristics P V X d J σ)
    (β : ℝ) (hβ : β ≠ 0) (ν : Paper.ParisiMeasure) (F : MomentPolynomial)
    {a l r : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1-a) :
    scalarDynkinMoment P X β ν F a r - scalarDynkinMoment P X β ν F a l =
      ∫ t in l..r, ∫ ω, scalarDynkinSource X d β σ ν F a t ω ∂P := by
  let νn := parisiGridMeasure ν
  let S (ρ : Paper.ParisiMeasure) (t : ℝ) := ∫ ω, scalarDynkinSource X d β σ ρ F a t ω ∂P
  have hν := tendsto_parisiGridMeasure ν
  have hM0 := tendsto_scalarDynkinMoment_of_weak hc β ν νn hν F a l
  have hM1 := tendsto_scalarDynkinMoment_of_weak hc β ν νn hν F a r
  have hS₀ := tendsto_scalarDynkinSource_integral_of_weak hc β ν νn hν F a l ha ⟨hl,hlr.trans hr⟩
  have hS₁ := tendsto_scalarDynkinSource_integral_of_weak hc β ν νn hν F a r ha ⟨hl.trans hlr,hr⟩
  have hSi (ρ : Paper.ParisiMeasure) (t : ℝ) : IntervalIntegrable (S ρ) volume 0 t :=
    scalarDynkinSource_expected_intervalIntegrable hc β ρ F a 0 t
  have heq (ρ : Paper.ParisiMeasure) : (∫ t in (0:ℝ)..r, S ρ t) - (∫ t in (0:ℝ)..l, S ρ t) =
      ∫ t in l..r, S ρ t := intervalIntegral.integral_interval_sub_left (hSi ρ r) (hSi ρ l)
  have hlim := hS₁.sub hS₀
  change Tendsto (fun n => (∫ t in (0:ℝ)..r, S (νn n) t) - (∫ t in (0:ℝ)..l, S (νn n) t))
    atTop (𝓝 ((∫ t in (0:ℝ)..r, S ν t) - (∫ t in (0:ℝ)..l, S ν t))) at hlim
  simp_rw [heq] at hlim
  apply tendsto_nhds_unique (hM1.sub hM0)
  exact hlim.congr' (.of_forall fun n => (scalarDynkin_grid_interval hc β hβ ν n F ha hl hlr hr).symm)

end
end SKSharp.Scalar
