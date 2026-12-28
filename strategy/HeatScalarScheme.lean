module
public import HeatNativeScheme
public import HeatSKProduct
public import Paper.ParisiSchemeMeasure

@[expose] public section

open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open FourPapersCommon QuantitativeFollowup QuantitativePaper SpinGlass.Targets

variable {n k : ℕ} (P : Schedule n k)

def scalarClock (q : ClockLevel) : ClockLevel :=
  ⟨P.clock q, ⟨P.clock_zero ▸ P.clock_mono q.property.1, P.clock_one ▸ P.clock_mono q.property.2⟩⟩

theorem scalarClock_mono : Monotone P.scalarClock := fun _ _ h => P.clock_mono h

theorem scalarClock_measurable : Measurable P.scalarClock := P.scalarClock_mono.measurable

@[simp] theorem scalarClock_zero : P.scalarClock 0 = 0 := Subtype.ext P.clock_zero

@[simp] theorem scalarClock_one : P.scalarClock 1 = 1 := Subtype.ext P.clock_one

def scalarScheme : RSBScheme k where
  q p := P.clock (P.scheme.q p)
  q_zero := P.scheme.q_zero ▸ P.clock_zero
  q_top := P.scheme.q_top ▸ P.clock_one
  q_mono := fun p hp => P.clock_mono (P.scheme.q_mono p hp)
  m := P.scheme.m
  m_zero := P.scheme.m_zero
  m_top := P.scheme.m_top
  m_mono := P.scheme.m_mono

theorem scalarScheme_first_zero : P.scalarScheme.q 1 = 0 := (congrArg P.clock P.first_zero).trans P.clock_zero

theorem scalarScheme_clock : schemeClock P.scalarScheme = P.scalarClock ∘ schemeClock P.scheme := by
  funext j
  cases j with
  | zero => exact P.scalarClock_one.symm
  | succ j =>
    apply Subtype.ext
    change ↑(anisotropicFiniteMeshNode P.scalarScheme (k+2-j)) =
      P.clock (anisotropicFiniteMeshNode P.scheme (k+2-j))
    rw [anisotropicFiniteMeshNode_coe _ _ (by omega),anisotropicFiniteMeshNode_coe _ _ (by omega)]
    rfl

theorem scalarScheme_profile :
    Paper.parisiSchemeMeasure P.scalarScheme = (Paper.parisiSchemeMeasure P.scheme).map P.scalarClock := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro B hB
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply P.scalarClock_measurable hB]
  change Paper.parisiSchemeRawMeasure P.scalarScheme B = Paper.parisiSchemeRawMeasure P.scheme (P.scalarClock ⁻¹' B)
  have hA (i : Fin (k+1)) : Paper.parisiSchemeAtom P.scalarScheme i = P.scalarClock (Paper.parisiSchemeAtom P.scheme i) := rfl
  simp only [Paper.parisiSchemeRawMeasure,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,hA,
    Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (P.scalarClock_measurable hB)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P.scalarClock (Paper.parisiSchemeAtom P.scheme i) ∈ B <;> simp [scalarScheme,hi]

end
end SKSharp.Heat.SKRow.Schedule
