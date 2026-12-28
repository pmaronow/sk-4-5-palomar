module
public import LowerBudgetNumeric
public import EnergyTailClock

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.BudgetScale
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 1000000

theorem delayed_clock_bound {D : Trial} (hρ : 0 < D.ρ)
    {t W v c : ℝ} (ht : 0 < t) (hW : t^100 ≤ W) (hv : t ≤ v) (hc : 0 < c)
    (hM : c/t^300 ≤ clockMass D.N D.β D.ρ) (hs : (17280/c)*t^7 ≤ 1)
    (q : Level) (hq : (q:ℝ)+t^50 ≤ 1) (hqv : v ≤ cdf D q)
    (p : ℕ) (hp : (p:ℝ) ≤ t⁻¹) :
    let b := level ((q:ℝ)+t^50)
    q < b ∧ |2/W| * riskRadius D q b p ≤ t^20 := by
  let b := level ((q:ℝ)+t^50)
  have ht₀ : 0 < t^50 := pow_pos ht 50
  have hW₀ : 0 < W := (pow_pos ht 100).trans_le hW
  have hv₀ : 0 < v := ht.trans_le hv
  have hb : (b:ℝ) = (q:ℝ)+t^50 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨add_nonneg q.prop.1 ht₀.le,hq⟩)
  have hqb : q < b := by
    change (q:ℝ) < b
    rw [hb]
    linarith only [ht₀]
  refine ⟨hqb,?_⟩
  have hClock := Energy.elapsedClock_lower D hρ hv₀.le q b hqb.le hqv
  rw [hb,add_sub_cancel_left] at hClock
  have hm : c/t^248 ≤ elapsedClock D q b := by
    calc
      _ = (c/t^300)*t^2*t^50 := by
        rw [show (300:ℕ)=248+2+50 by decide,pow_add t (248+2) 50,pow_add t 248 2]
        field_simp
      _ ≤ clockMass D.N D.β D.ρ*v^2*t^50 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM
          (pow_le_pow_left₀ ht.le hv 2) (pow_nonneg ht.le _) (Energy.clockMass_pos D hρ).le) ht₀.le
      _ ≤ _ := hClock
  have hd : c/t^48 ≤ W^2*elapsedClock D q b := by
    calc
      _ = (t^100)^2*(c/t^248) := by
        rw [← pow_mul,show (248:ℕ)=48+200 by decide,pow_add t 48 200]
        norm_num
        field_simp
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (pow_nonneg ht.le 100) hW 2) hm
        (by positivity) (sq_nonneg _)
  have h : 17280*(p:ℝ)/(W^2*elapsedClock D q b) ≤ t^40 := by
    calc
      _ ≤ (17280*t⁻¹)/(c/t^48) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num))
          (by positivity) hd
      _ = ((17280/c)*t^7)*t^40 := by
        rw [show (48:ℕ)=1+7+40 by decide,pow_add t (1+7) 40,pow_add t 1 7,pow_one]
        field_simp
      _ ≤ _ := mul_le_of_le_one_left (pow_nonneg ht.le 40) hs
  change |2/W| * riskRadius D q b p ≤ t^20
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (pow_nonneg ht.le 20)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2/W),riskRadius,mul_pow,
    Real.sq_sqrt (by positivity [positive hρ hqb]),div_pow,← pow_mul]
  exact (le_of_eq (by ring : (2:ℝ)^2/W^2*(4320*p/elapsedClock D q b) =
    17280*p/(W^2*elapsedClock D q b))).trans h

theorem balanced_valid {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T}
    [IsFiniteMeasure χ] {f : T → Level} {t W L B v K E R c : ℝ} {m j l : ℕ}
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hf : Measurable f)
    (ht : 0 < t) (hB : 1 ≤ B) (hW : t^100 ≤ W) (hv : t ≤ v) (hc : 0 < c)
    (hM : c/t^300 ≤ clockMass D.N D.β D.ρ)
    (hc₀ : 17280/c*t^7 ≤ 1) (hp : (((j+1)*(2*m+2):ℕ):ℝ) ≤ t⁻¹)
    (hHead : ∀ᵐ z ∂χ, (f z:ℝ)+t^50 ≤ 1)
    (hCDF : ∀ᵐ z ∂χ, v ≤ cdf D (f z))
    (hEven : Even (j+1))
    (hMarginal : Delay.Marginal χ (fun z => (f z:ℝ)) L)
    (hK : 0 ≤ K) (hDom : χ.map f ≤ ENNReal.ofReal K • freeMeasure D)
    (hE : MomentBound (law D) (2*m+2) (collect χ f (innovation D)) E)
    (hScore : ∀ᵐ z ∂χ, MomentBound (law D) (2*((j+1)*(2*m+2))) (fun ω => Y D (f z) ω/W) B)
    (hPair : ∀ᵐ z ∂χ, replicaMoment D (f z) W (2*((j+1)*(2*m+2))) ≤ B^(2*((j+1)*(2*m+2))))
    (hHigh : ∀ᵐ z ∂χ, MomentBound (law D) ((2*j+l)*(m+1)) (fun ω => Y D (f z) ω/W) B)
    (hMean : (∫ z, ∫ ω, |Y D (f z) ω/W|^(j+1) ∂law D ∂χ) ≤ R) :
    (balanced t W L B v K E R m j l).Valid D χ f := by
  have hδ : 0 < t^20 := pow_pos ht _
  have hClock : ∀ᵐ z ∂χ,
      let b := level ((f z:ℝ)+t^50)
      f z < b ∧ |2/W| * riskRadius D (f z) b ((j+1)*(2*m+2)) ≤ t^20 := by
    filter_upwards [hHead,hCDF] with z hh hz
    exact delayed_clock_bound hρ ht hW hv hc hM hc₀ (f z) hh hz _ hp
  have hd : DelayData D χ f (t^50) L W (2*m) j B (t^20) :=
    ⟨hN,hρ,hf,hMarginal,pow_nonneg ht.le _,(zero_le_one.trans hB),hδ,hClock,hScore,hPair⟩
  exact ⟨hd,pow_pos ht _,ht.trans_le hv,hCDF,pow_pos ht _,hEven,hK,hDom,
    mul_pos (by norm_num) (zero_lt_one.trans_le hB),hE,hHigh,hMean⟩

end
end SKSharp.BudgetScale
