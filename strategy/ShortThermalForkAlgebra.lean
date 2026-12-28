module
public import ShortThermalSameTrace

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Thermal
noncomputable section

variable {I : Type*} [MeasurableSpace I] (ν : Measure I) [IsFiniteMeasure ν]

def signedArm (f : Option I → ℝ) : ℝ :=
  f none - ∫ u, f (some u) ∂ν

omit [IsFiniteMeasure ν] in
theorem signedArm_const {a c : ℝ} (hmass : ν.real univ = 1-a) :
    signedArm ν (fun _ => c) = a*c := by
  unfold signedArm
  rw [integral_const, smul_eq_mul, hmass]
  ring

theorem atSplit_scalar_incidence (a m s b h k : ℝ) (hh : h = b-a*m^2) :
    (s*(b+2*a*m^2-3*a*m^2) - k*(3*a-3*a)) -
      (m*(2*m*b+a*m^3-3*a*m^3) - k*(3*a-3*a)) = h*(s-2*m^2) := by
  rw [hh]
  ring

theorem atSplit_trace_incidence (m s k : ℝ) :
    (s*m^2-k) - (m^4-k) = m^2*(s-m^2) := by ring

theorem onStem_scalar_incidence (m z s k : ℝ) :
    (z*m*s-k) - (z*m^3-k) = z*m*(s-m^2) := by ring

theorem atSplit_signedArm (a m h j : ℝ) (F R : I → ℝ)
    (hmass : ν.real univ = 1-a)
    (hh : h = 1-a*m^2-∫ u, F u ∂ν)
    (hF : Integrable F ν) (hR : Integrable (fun u => (F u-2*m^2)*R u) ν) :
    h*(1-2*m^2)*j - (∫ u, h*(F u-2*m^2)*(j-R u) ∂ν) =
      h*(h-a*m^2)*j + ∫ u, h*(F u-2*m^2)*R u ∂ν := by
  let G := fun u => F u-2*m^2
  have hG : Integrable G ν := hF.sub (integrable_const _)
  have hGmass : (∫ u, G u ∂ν) = (∫ u, F u ∂ν)-(1-a)*(2*m^2) := by
    change (∫ u, F u-2*m^2 ∂ν) = _
    rw [integral_sub hF (integrable_const _), integral_const, smul_eq_mul, hmass]
  have decomp (u : I) : h*(F u-2*m^2)*(j-R u) = (h*G u)*j-h*(G u*R u) := by
    unfold G
    ring
  simp_rw [decomp]
  rw [integral_sub ((hG.const_mul h).mul_const j) (hR.const_mul h),
    integral_mul_const, integral_const_mul, hGmass]
  have hmass' : (∫ u, F u ∂ν) = 1-a*m^2-h := by linarith only [hh]
  rw [hmass']
  ring

theorem onStem_signedArm (a m h mp L : ℝ) (F R : I → ℝ)
    (hmass : ν.real univ = 1-a) (hh : h = 1-a*m^2-∫ u, F u ∂ν)
    (hF : Integrable F ν) (hR : Integrable (fun u => (F u-m^2)*R u) ν) :
    -(mp*m*(1-m^2)*L - (∫ u, mp*m*(F u-m^2)*(L-R u) ∂ν)) =
      -mp*m*h*L - ∫ u, mp*m*(F u-m^2)*R u ∂ν := by
  let G := fun u => F u-m^2
  have hG : Integrable G ν := hF.sub (integrable_const _)
  have hGmass : (∫ u, G u ∂ν) = (∫ u, F u ∂ν)-(1-a)*m^2 := by
    change (∫ u, F u-m^2 ∂ν) = _
    rw [integral_sub hF (integrable_const _), integral_const, smul_eq_mul, hmass]
  have decomp (u : I) : mp*m*(F u-m^2)*(L-R u) = ((mp*m)*G u)*L-(mp*m)*(G u*R u) := by
    unfold G
    ring
  simp_rw [decomp]
  rw [integral_sub ((hG.const_mul (mp*m)).mul_const L) (hR.const_mul (mp*m)),
    integral_mul_const, integral_const_mul, hGmass]
  have hmass' : (∫ u, F u ∂ν) = 1-a*m^2-h := by linarith only [hh]
  rw [hmass']
  ring

variable {ι : Type*} [Fintype ι]

def entryProductSum (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

theorem entryProductSum_eq_trace (A B : Matrix ι ι ℝ) (hB : B.IsSymm) :
    entryProductSum A B = Matrix.trace (A*B) := by
  simp only [entryProductSum, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB.apply i j]

omit [IsFiniteMeasure ν] in
theorem entryProductSum_sub_integral (A K : Matrix ι ι ℝ) (F : I → Matrix ι ι ℝ)
    (hF : ∀ i j, Integrable (fun u => F u i j) ν) :
    entryProductSum A (K-Matrix.of fun i j => ∫ u, F u i j ∂ν) =
      entryProductSum A K - ∫ u, entryProductSum A (F u) ∂ν := by
  unfold entryProductSum
  simp only [Matrix.sub_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hF i j).const_mul (A i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hF i j).const_mul (A i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]

end
end SKSharp.Thermal
