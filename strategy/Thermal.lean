module
public import Mathlib

@[expose] public section

open MeasureTheory Set Real
namespace SKSharp.Thermal
noncomputable section

theorem projected {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * (μ[g | m] x) ∂μ) =
      (∫ x, f x * g x ∂μ) -
        ∫ x, (f x - μ[f | m] x) * (g x - μ[g | m] x) ∂μ := by
  have hp : MemLp (μ[f | m]) 2 μ := hf.condExp (by norm_num)
  have hq : MemLp (μ[g | m]) 2 μ := hg.condExp (by norm_num)
  have hi := hf.integrable_mul (hg.sub hq)
  have hj := hp.integrable_mul (hg.sub hq)
  have ha : (∫ x, μ[f | m] x * g x ∂μ) = ∫ x, μ[f | m] x * μ[g | m] x ∂μ :=
    (integral_condExp hm (f := μ[f | m] * g)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (hp.integrable_mul hg) (hg.integrable (by norm_num))))
  simp_rw [sub_mul]
  erw [integral_sub hi hj]
  simp only [Pi.sub_apply,Pi.mul_apply]
  simp_rw [mul_sub]
  erw [integral_sub (hf.integrable_mul hg) (hf.integrable_mul hq),
    integral_sub (hp.integrable_mul hg) (hp.integrable_mul hq)]
  simp only [Pi.mul_apply,ha]
  ring

theorem scalarCoefficient {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : ℝ} (ha : μ.real univ = 1-a)
    (S Q V : ℝ) {f : Ω → ℝ} (hf : Integrable f μ) :
    S-Q-a*(V-Q)-(∫ u, f u-Q ∂μ) = S-a*V-(∫ u, f u ∂μ) := by
  rw [integral_sub hf (integrable_const _),integral_const,smul_eq_mul,ha]
  ring

theorem twoOrders {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a A B H : ℝ} {C E R : Ω → ℝ}
    (hC : Integrable C μ) (hR : Integrable (fun u => C u * R u) μ)
    (hE : Integrable (fun u => E u * R u) μ)
    (hc : A - a*B - (∫ u, C u ∂μ) = H) (Y L w₁ w₂ : ℝ) :
    w₁ * (-A*(Y-L) + a/2*B*(Y-2*L) +
      (∫ u, C u * (Y-2*L + (L-R u)) ∂μ)) +
    w₂ * (-H*L - (∫ u, E u * R u ∂μ)) =
      w₁ * ((-H-a/2*B)*Y) +
      (w₁-w₂) * (H*L + (∫ u, E u * R u ∂μ)) -
      w₁ * (∫ u, (C u+E u) * R u ∂μ) := by
  have ha (u : Ω) : C u * (Y-2*L + (L-R u)) = C u*(Y-L) - C u*R u := by ring
  simp_rw [ha, add_mul (C _) (E _) (R _)]
  rw [integral_sub (hC.mul_const (Y-L)) hR,integral_mul_const,integral_add hR hE,← hc]
  ring

def taper (v p : ℝ) : ℝ := 1 - v/(max p v)

def weight (v p : ℝ) : ℝ := (taper v p)^2/(max p v)^2

theorem taperBounds {v p q : ℝ} (hv : 0 < v) (h : p ≤ q) :
    0 ≤ taper v p ∧ taper v p ≤ taper v q ∧ taper v q ≤ 1 := by
  unfold taper
  have hp := hv.trans_le (le_max_right p v)
  have hq := hv.trans_le (le_max_right q v)
  refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr (le_max_right _ _)),?_,
    sub_le_self _ (by positivity)⟩
  exact sub_le_sub_left (div_le_div_of_nonneg_left hv.le hp (max_le_max h le_rfl)) _

theorem weightDifference {v p q : ℝ} (hv : 0 < v) (h : p ≤ q) (hq : v ≤ q) :
    |weight v p - weight v q| ≤ 2*taper v q*(q-p)/((max p v)^2*q) := by
  let P := max p v
  let x := taper v p
  let y := taper v q
  have hP : v ≤ P := le_max_right _ _
  have hP0 := hv.trans_le hP
  have hq0 := hv.trans_le hq
  have hPQ : P ≤ q := max_le h hq
  have hpP : p ≤ P := le_max_left _ _
  obtain ⟨hx,hxy,hy⟩ := taperBounds hv h
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hx.trans hxy
  have hsmall : y/q ≤ y/P := div_le_div_of_nonneg_left hy0 hP0 hPQ
  have ht : |x/P - y/q| ≤ (q-p)/(P*q) := by
    have hfact : x/P-y/q = (q-P)/(P*q)*(x+y-1) := by
      unfold x y taper
      rw [max_eq_left hq]
      change (1-v/P)/P-(1-v/q)/q = (q-P)/(P*q)*(1-v/P+(1-v/q)-1)
      field_simp
      ring
    have hc : |x+y-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [hfact,abs_mul,abs_of_nonneg (show 0 ≤ (q-P)/(P*q) by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hc).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hsum : x/P+y/q ≤ 2*y/P := by
    rw [mul_div_assoc]
    linarith only [hsmall,div_le_div_of_nonneg_right hxy hP0.le]
  unfold weight
  rw [max_eq_left hq,← div_pow,← div_pow]
  change |(x/P)^2 - (y/q)^2| ≤ 2*y*(q-p)/(P^2*q)
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ x/P+y/q by positivity)]
  calc
    _ ≤ (q-p)/(P*q) * (2*y/P) := by
      rw [mul_comm]
      exact mul_le_mul ht hsum (by positivity) (by positivity)
    _ = 2*y*(q-p)/(P^2*q) := by field_simp

def resolution (v p u : ℝ) := √(max p v) / (u * √(u-p))

theorem differenceKernel {v p q u : ℝ} (hv : 0 < v) (hp : 0 ≤ p) (h : p < q)
    (hq : v ≤ q) (hu : q ≤ u) :
    |weight v p - weight v q| * (max p v) * resolution v p u ≤
      2*taper v q / (√(max p v) * q * √q) := by
  let P := max p v
  have hP : 0 < P := hv.trans_le (le_max_right _ _)
  have hq0 := hp.trans_lt h
  have ht : 0 ≤ taper v q := (taperBounds hv (le_refl q)).1
  have hz := sub_pos.mpr h
  have hz' := sub_pos.mpr (h.trans_le hu)
  have hu' := hq0.trans_le hu
  have hr : resolution v p u ≤ √P/(q*√(q-p)) := by
    unfold resolution
    gcongr
  have hh : 0 ≤ resolution v p u := by unfold resolution; positivity
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (weightDifference hv h.le hq) hP.le)
    hr hh (by positivity)
  refine h1.trans ?_
  calc
    _ = 2*taper v q * √(q-p) / (√P*q^2) := by
      change 2*taper v q*(q-p)/(P^2*q)*P*(√P/(q*√(q-p))) = _
      field_simp
      ring_nf
      simp only [sq_sqrt hP.le,sq_sqrt hz.le]
      ring
    _ ≤ 2*taper v q * √q / (√P*q^2) := by gcongr; linarith
    _ = _ := by
      change _ = 2*taper v q / (√P*q*√q)
      field_simp
      rw [sq_sqrt hq0.le]

theorem commonKernel {v p q u : ℝ} (hv : 0 < v) (hp : 0 ≤ p)
    (h : p ≤ q) (hu : p < u) :
    weight v p * (u-p) * resolution v p u ≤
      taper v q / (max p v * √(max p v) * √u) := by
  let P := max p v
  have hP : 0 < P := hv.trans_le (le_max_right _ _)
  have hu0 := hp.trans_lt hu
  have hz := sub_pos.mpr hu
  obtain ⟨hx,hy,ht⟩ := taperBounds hv h
  have hsq : taper v p ^ 2 ≤ taper v q := (pow_le_of_le_one hx (hy.trans ht) (by decide)).trans hy
  have hn := hx.trans hy
  calc
    _ = taper v p ^ 2 * √(u-p) / (P*√P*u) := by
      change taper v p ^ 2/P^2 * (u-p) * (√P/(u*√(u-p))) = _
      field_simp
      ring_nf
      simp only [sq_sqrt hP.le,sq_sqrt hz.le]
      ring
    _ ≤ taper v q * √u / (P*√P*u) := by gcongr; linarith
    _ = _ := by
      change _ = taper v q / (P*√P*√u)
      field_simp
      rw [sq_sqrt hu0.le]

theorem absorb {I L K : ℝ} (hi : 0 ≤ I) (hl : 0 ≤ L)
    (h : I ≤ K*L + K*√I*√L + I/4) : I ≤ 2*(K+K^2)*L := by
  have hy := sq_nonneg (√I/2-K*√L)
  nlinarith [sq_sqrt hi,congrArg (fun x => K^2*x) (sq_sqrt hl)]

end
end SKSharp.Thermal
