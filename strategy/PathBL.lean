module
public import PathDensity
public import PathTruncate

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → Level} {w E B U K R : ℝ} {j k : ℕ} {f : Level → ℝ}

def energyPrice (w K U E B : ℝ) (j l : ℕ) :=
  (2*((j:ℝ)+1)/w)^2 * truncation K U E B (2*j) l

lemma Density.energy_bound (d : Density χ t (freeMeasure D) f K)
    (hχ : χ.real univ ≤ 1) (hk : 0 < k) (hu : 0 < U)
    (l : ℕ) (he : MomentBound (law D) k (collect χ t (innovation D)) E)
    (hB : 0 ≤ B)
    (hy : ∀ᵐ z ∂χ, MomentBound (law D) ((2*j+l)*k) (fun ω => Y D (t z) ω/w) B) :
    MomentBound (law D) k (powerEnergy D f w j) (energyPrice w K U E B j l) := by
  have hm := truncate_average d.level hχ hk hu d.measurable d.nonneg d.bounds l he hB hy
  have h := hm.scale ((2*((j:ℝ)+1)/w)^2)
  rw [abs_of_nonneg (sq_nonneg _)] at h
  exact h.ae (.of_forall fun ω => (d.energy w j ω).symm)

def deviation (E : ℝ) (m : ℕ) := √((1 + ((m:ℝ)+1)^2) * E)

lemma Density.centered (d : Density χ t (freeMeasure D) f K)
    (ht : 0 < D.ρ) (hj : Even (j+1)) (m : ℕ)
    (he : MomentBound (law D) (m+1) (powerEnergy D f w j) E) :
    let F := collect χ t fun q => absScore D q w (j+1)
    MomentBound (law D) (2*(m+1)) (fun ω => F ω - ∫ z, F z ∂law D) (deviation E m) := by
  have hf := Delay.average_bounded (absScore_joint (χ := χ) D d.level w (j+1))
  have hb (q) : |f q| ≤ K := (abs_of_nonneg (d.bounds q).1).trans_le (d.bounds q).2
  have hh := powerMoment D f w j ht d.measurable d.nonneg hb m
  have hn : 0 ≤ E := he.nonneg
  intro F
  refine ⟨hf.sub (memLp_const _),Real.sqrt_nonneg _,?_⟩
  have hle : (∫ ω, powerEnergy D f w j ω^(m+1) ∂law D) ≤ E^(m+1) := by
    refine le_trans ?_ he.bound
    refine integral_mono ((Power.boundedPow he.bounded _).integrable le_top)
      ((Power.boundedPow he.bounded.abs _).integrable le_top) (fun ω => ?_)
    exact (le_abs_self _).trans_eq (abs_pow _ _)
  change (∫ ω, |F ω - ∫ z, F z ∂law D|^(2*(m+1)) ∂law D) ≤ _
  simp only [F,d.score w hj,pow_mul,sq_abs,deviation,Real.sq_sqrt (by positivity :
    0 ≤ (1 + ((m:ℝ)+1)^2) * E),mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem score_ceiling (ht : 0 < D.ρ) (hj : Even (j+1)) (hm : Measurable t) (hχ : χ.real univ ≤ 1)
    (hk : 0 ≤ K) (hd : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hu : 0 < U) (m l : ℕ)
    (he : MomentBound (law D) (m+1) (collect χ t (innovation D)) E)
    (hB : 0 ≤ B)
    (hy : ∀ᵐ z ∂χ, MomentBound (law D) ((2*j+l)*(m+1)) (fun ω => Y D (t z) ω/w) B)
    (hr : (∫ z, ∫ ω, |Y D (t z) ω/w|^(j+1) ∂law D ∂χ) ≤ R) :
    Ceiling (law D) (2*(m+1)) (collect χ t fun q => absScore D q w (j+1)) R
      (deviation (energyPrice w K U E B j l) m) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  obtain ⟨f,d⟩ := Density.of_map hm hk hd
  have ha := d.energy_bound hχ (by omega) hu l he hB hy
  refine Ceiling.from_center (d.centered ht hj m ha) ?_
  have hi := (absScore_joint (χ := χ) D hm w (j+1)).integrable le_top
  exact (integral_integral_swap hi).symm.trans_le hr

end
end SKSharp.Path
