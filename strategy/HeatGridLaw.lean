module
public import HeatGridNodes
public import QuantitativeFollowup.ParisiFreeMeasure

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical ENNReal

namespace SKSharp.Heat
noncomputable section

open Paper QuantitativePaper QuantitativeFollowup SpinGlass.Targets

structure GridLaw extends GridNodes where
  profile : Paper.ParisiMeasure
  floor : ℝ
  floor_pos : 0 < floor
  free : Measure ClockLevel
  finite_free : IsFiniteMeasure free
  ae_nodes : ∀ᵐ q ∂free, q ∈ nodes
  free_zero : free {0} = 0
  free_one : free {1} = 0
  combine : ENNReal.ofReal floor • Measure.dirac (0:ClockLevel) + free = (profile : Measure ClockLevel)

namespace GridLaw
variable (G : GridLaw)

instance : IsFiniteMeasure G.free := G.finite_free

abbrev cdf (q : ClockLevel) : ℝ := G.floor + G.free.real (Iic q)

theorem cdf_eq (q : ClockLevel) : parisiCDF G.profile q = G.cdf q := by
  change (G.profile : Measure ClockLevel).real (Iic q) = _
  have h : (0:ClockLevel) ∈ Iic q := q.property.1
  rw [Measure.real,← G.combine,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem h,smul_eq_mul,mul_one,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal G.floor_pos.le]
  rfl

theorem cdf_zero : G.cdf 0 = G.floor := by
  have h : Iic (0:ClockLevel) = {0} := by
    ext q
    exact ⟨fun h => le_antisymm h (show (0:ClockLevel) ≤ q from q.property.1),fun h => (mem_singleton_iff.mp h).le⟩
  simp [h,Measure.real,G.free_zero]

theorem cdf_one : G.cdf 1 = 1 := by
  rw [← G.cdf_eq]
  exact parisiCDF_eq_one_of_one_le _ le_rfl

theorem cdf_mono : Monotone G.cdf := fun p q h => by
  rw [← G.cdf_eq,← G.cdf_eq]
  exact parisiCDF_monotone _ h

theorem finite_integrable (f : ClockLevel → ℝ) : Integrable f G.free := by
  rw [Measure.ae_mem_finset_iff.mp G.ae_nodes]
  exact integrable_finsetSum_measure.mpr (fun q _ => (integrable_dirac (by simp)).smul_measure (measure_ne_top G.free {q}))

theorem ae_ne_zero : ∀ᵐ q ∂G.free, q ≠ 0 := by rw [ae_iff]; simpa using G.free_zero

theorem ae_ne_one : ∀ᵐ q ∂G.free, q ≠ 1 := by rw [ae_iff]; simpa using G.free_one

theorem adjacent_cut {h : ℕ} (hh : 0 < h) (hG : h < G.height) :
    Iio (G.clock h) =ᵐ[G.free] Iic (G.clock (h+1)) := by
  filter_upwards [G.ae_nodes] with q hq
  apply propext
  constructor
  · intro hl
    exact le_of_not_gt (fun hu => G.outside_gap hh hG hq ⟨hu,hl⟩)
  · exact fun hu => hu.trans_lt (G.clock_strict hh (Nat.lt_succ_self _) (by omega))

theorem top_previous : G.cdf (G.clock 2) = 1 := by
  have h := G.adjacent_cut (h := 1) Nat.one_pos (by have := G.height_ge; omega)
  rw [G.clock_one] at h
  have hu : Iio (1:ClockLevel) =ᵐ[G.free] Iic (1:ClockLevel) := by
    filter_upwards [G.ae_ne_one] with q hq
    exact propext ⟨le_of_lt,fun hh => (show q < (1:ClockLevel) from lt_of_le_of_ne hh hq)⟩
  change G.floor + G.free.real (Iic (G.clock 2)) = 1
  rw [← measureReal_congr h,measureReal_congr hu]
  exact G.cdf_one

def mass (h : ℕ) : ℝ :=
  if h = 0 then 1 else if h < G.height then G.cdf (G.clock (h+1)) else G.floor

theorem mass_zero : G.mass 0 = 1 := by simp [mass]

theorem mass_root : G.mass G.height = G.floor := by
  have h := G.height_ge
  simp [mass,show G.height ≠ 0 by omega]

theorem mass_inside {h : ℕ} (hh : h < G.height) : G.mass h = G.cdf (G.clock (h+1)) := by
  by_cases hz : h=0
  · simp [hz,G.mass_zero,G.clock_one,G.cdf_one]
  · simp [mass,hz,hh]

abbrev weight := CompactWeights.ofFree G.floor G.free

theorem left_mass {h : ℕ} (hh : 0 < h) (hG : h ≤ G.height) :
    G.weight.left (G.clock h) = G.mass h := by
  change G.floor + G.free.real (Iio (G.clock h)) = _
  rcases lt_or_eq_of_le hG with hG|rfl
  · rw [G.mass_inside hG,measureReal_congr (G.adjacent_cut hh hG)]
  · rw [G.mass_root,G.clock_height]
    have he : Iio (0:ClockLevel) = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun q h => q.property.1.not_gt h)
    simp [he]

theorem right_mass {h : ℕ} (hh : 0 < h) (hG : h ≤ G.height) :
    G.weight.right (G.clock h) = G.mass (h-1) := by
  change G.cdf (G.clock h) = _
  rw [G.mass_inside (by omega : h-1 < G.height),show h-1+1=h by omega]

theorem open_null {h : ℕ} (hh : 0 < h) (hG : h ≤ G.height) :
    G.free (Ioo (G.clock (min (h+1) G.height)) (G.clock h)) = 0 := by
  rcases lt_or_eq_of_le hG with hG|rfl
  · rw [min_eq_left (by omega)]
    have he : Ioo (G.clock (h+1)) (G.clock h) =ᵐ[G.free] (∅ : Set ClockLevel) := by
      filter_upwards [G.ae_nodes] with p hp
      apply propext
      simp only [mem_empty_iff_false,iff_false]
      exact G.outside_gap hh hG hp
    rw [measure_congr he,measure_empty]
  · simp

theorem restrict_slice {h : ℕ} (hh : 0 < h) (hG : h < G.height) :
    G.free.restrict (Ioc (G.clock (h+1)) (G.clock h)) = G.free {G.clock h} • Measure.dirac (G.clock h) := by
  have he : Ioc (G.clock (h+1)) (G.clock h) =ᵐ[G.free] ({G.clock h} : Set ClockLevel) := by
    filter_upwards [G.ae_nodes] with q hq
    apply propext
    constructor
    · intro hi
      exact le_antisymm hi.2 (le_of_not_gt (fun ht => G.outside_gap hh hG hq ⟨hi.1,ht⟩))
    · rintro rfl
      exact ⟨G.clock_strict hh (Nat.lt_succ_self _) (by omega),le_rfl⟩
  rw [Measure.restrict_congr_set he, Measure.restrict_singleton]

theorem slice {h : ℕ} (hh : h < G.height) (f : ClockLevel → ℝ) :
    (∫ q in Ioc (G.clock (min (h+2) G.height)) (G.clock (h+1)), f q ∂G.free) =
      (G.mass h-G.mass (h+1))*f (G.clock (h+1)) := by
  by_cases hp : h+1 < G.height
  · rw [min_eq_left (by omega),G.restrict_slice (by omega : 0 < h+1) hp,integral_smul_measure,integral_dirac]
    have hq := G.clock_antitone (show h+1 ≤ h+2 by omega)
    have hz : G.free.real (Iic (G.clock (h+2))) + G.free.real (Ioc (G.clock (h+2)) (G.clock (h+1))) =
        G.free.real (Iic (G.clock (h+1))) := by
      have hd : Disjoint (Iic (G.clock (h+2))) (Ioc (G.clock (h+2)) (G.clock (h+1))) :=
        disjoint_left.mpr (fun q hqa hqb => hqb.1.not_ge hqa)
      rw [← measureReal_union (μ := G.free) hd measurableSet_Ioc,Iic_union_Ioc_eq_Iic hq]
    have hm := congrArg (fun m : Measure ClockLevel => m.real univ) (G.restrict_slice (by omega : 0 < h+1) hp)
    simp only [Measure.real,Measure.restrict_apply_univ,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at hm
    change G.free.real (Ioc (G.clock (h+2)) (G.clock (h+1))) = G.free.real {G.clock (h+1)} at hm
    rw [hm] at hz
    rw [G.mass_inside hh,G.mass_inside hp]
    change G.free.real {G.clock (h+1)} * _ = ((G.floor+G.free.real _) - (G.floor+G.free.real _))*_
    rw [←hz]
    ring
  · have he : h+1 = G.height := by omega
    rw [min_eq_right (by omega),he,G.mass_root,G.mass_inside hh,he,G.clock_height,G.cdf_zero]
    simp

def compactGrid : CompactGrid where
  weight := G.weight
  height := G.height
  height_pos := by have := G.height_ge; omega
  clock := G.clock
  clock_one := G.clock_one
  clock_root := G.clock_height
  clock_antitone := G.clock_antitone
  clock_strict := fun _ _ => G.clock_strict
  mass := G.mass
  mass_one := G.mass_zero
  left_mass := fun _ => G.left_mass
  right_mass := fun _ => G.right_mass
  integrable := G.finite_integrable
  open_null := fun _ => G.open_null
  slice := fun _ => G.slice

end GridLaw
end
end SKSharp.Heat
