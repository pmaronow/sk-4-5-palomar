module
public import UClippedPhysical
public import UTrialIntervals
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import all UTrialIntervals
import all SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped BigOperators ENNReal

namespace SKSharp
noncomputable section

open private shellIntervalDiameter shellIntervalHolder from SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice

theorem sum_log_mass_le {ι : Type*} (S : Finset ι) (m : ι → ℝ)
    {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (hCount : (S.card : ℝ) ≤ n)
    (hm : ∀ i ∈ S, 0 ≤ m i) :
    (∑ i ∈ S, Real.log (1+c*m i)) ≤ n*Real.log (1+c*(∑ i ∈ S, m i)/n) := by
  let w := (1:ℝ)/n
  let v := 1-(S.card:ℝ)/n
  let p := fun i => 1+c*m i
  have hw : 0 < w := one_div_pos.mpr hn
  have hv : 0 ≤ v := by
    dsimp [v]
    exact sub_nonneg.mpr ((div_le_one hn).2 hCount)
  have hSum : v+∑ _i ∈ S, w = 1 := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    dsimp [v,w]
    ring
  have hPos (i : ι) (hi : i ∈ S) : p i ∈ Ioi (0:ℝ) := by
    dsimp [p]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (hm i hi))
  have hJ := strictConcaveOn_log_Ioi.concaveOn.map_add_sum_le (t := S)
    (w := fun _ => w) (p := p) (v := v) (q := 1) (fun _ _ => hw.le) hSum hPos hv
    (show (1:ℝ) ∈ Ioi 0 from zero_lt_one)
  simp only [Real.log_one,smul_eq_mul,mul_zero,zero_add,mul_one,←Finset.mul_sum] at hJ
  have hAvg : v+w*(∑ i ∈ S, p i) = 1+c*(∑ i ∈ S, m i)/n := by
    simp only [p,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
    dsimp [v,w]
    ring
  rw [hAvg] at hJ
  have hj : (∑ i ∈ S, Real.log (1+c*m i))/n ≤ Real.log (1+c*(∑ i ∈ S, m i)/n) := by
    simpa only [w,div_eq_mul_inv,one_mul,mul_comm n⁻¹, p] using hJ
  exact ((div_le_iff₀ hn).mp hj).trans_eq (mul_comm _ _)

set_option maxHeartbeats 850000

theorem clippedPhysicalFamily_price (D : Trial) (hMoment : MomentTrial D)
    (hClock : VarianceClockGeometry D) (i : ℕ)
    (axis : BandIntervalAxis) (n : ℕ) (η : Fin n → Measure Level) (lo hi : Fin n → ℝ)
    (hFamily : ∀ j, lo j ≤ hi j ∧ η j ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (η j).restrict (axis.coordinate D ⁻¹' Icc (lo j) (hi j)) = η j)
    {T count : ℝ} (hT : 0 ≤ T) (hCount : 0 < count)
    (hCount' : (n : ℝ) ≤ count) :
    let M := clockMass D.N D.β D.ρ * bandValue D.s i
    let m := ∑ j, (η j).real univ
    let L := ∑ j, (hi j-lo j)
    (∑ j, ∫ q, clippedPhysicalVarianceAt D T q ∂η j) ≤
      1024*count/M*Real.log (1+m*T*M/(512*count)) +
        (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*L^(2/3:ℝ)*m^(1/3:ℝ) := by
  classical
  let coord := axis.coordinate D
  let M := clockMass D.N D.β D.ρ * bandValue D.s i
  let m (j : Fin n) := (η j).real univ
  let l (j : Fin n) := hi j-lo j
  let ν := T*M/512
  let C := (512:ℝ)*4^(2/3:ℝ)
  have hM : 0 < M := by
    have h := D.positiveSize
    have hβ := D.positiveBeta
    have hρ := hMoment.2.2.1
    have hv := Geometry.bandValue_pos D i
    dsimp [M,clockMass,fieldSpeed]
    positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm (j : Fin n) : 0 ≤ m j := measureReal_nonneg
  have hl (j : Fin n) : 0 ≤ l j := sub_nonneg.mpr (hFamily j).1
  obtain ⟨_,_,_,⟨e,he⟩,_,_,_,_,_,hScalar,_,hRatio⟩ := hClock
  have hMap : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  have hCont : Continuous coord := by
    cases axis
    · exact continuous_subtype_val
    · exact continuous_subtype_val.comp hMap
  have hSlope (q : Level) (hq : q ∈ freeSupport D) (r : Level) (hr : r ∈ freeSupport D) :
      |expectedSelfOverlap D q-expectedSelfOverlap D r| ≤ 4*|coord q-coord r| := by
    cases axis
    · exact hMoment.2.2.2 r hr q
    · exact (hScalar r hr q hq).trans (mul_le_mul_of_nonneg_right hRatio (abs_nonneg _))
  have hPrice (j : Fin n) :
      (∫ q, clippedPhysicalVarianceAt D T q ∂η j) ≤
        (1024/M)*Real.log (1+ν*m j) + C*M^(-(2/3:ℝ))*(l j^(2/3:ℝ)*m j^(1/3:ℝ)) := by
    by_cases hne : η j = 0
    · have hz : m j = 0 := by simp [m,hne]
      simp [hne,hz]
    have hd := shellIntervalDiameter D (η j) coord (lo j) (hi j) hne
      ((hFamily j).2.1.trans Measure.restrict_le_self) (hFamily j).2.2 hCont hSlope
    have hCore := clippedPhysicalVariance_price D hMoment i (η j) (hFamily j).2.1 hT
    have hScale : 512*(restrictedMeanDiameter D (η j)/M)^(2/3:ℝ)*m j^(1/3:ℝ) ≤
        C*M^(-(2/3:ℝ))*(l j^(2/3:ℝ)*m j^(1/3:ℝ)) := by
      calc
        _ ≤ 512*(4*l j/M)^(2/3:ℝ)*m j^(1/3:ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hd.1 hM.le)
              (div_le_div_of_nonneg_right hd.2 hM.le) (by norm_num)) (by norm_num))
            (Real.rpow_nonneg (hm j) _)
        _ = _ := by
          rw [Real.div_rpow (mul_nonneg (by norm_num) (hl j)) hM.le,
            Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (hl j),Real.rpow_neg hM.le]
          dsimp [C]
          ring
    have hArg : 1+m j*T*M/512 = 1+ν*m j := by dsimp [ν]; ring
    exact hCore.trans (add_le_add (by rw [← hArg]) hScale)
  have hLog := sum_log_mass_le Finset.univ m hν hCount
    (by simpa using hCount') (fun j _ => hm j)
  have hShape := shellIntervalHolder l m hl hm
  calc
    _ ≤ ∑ j, ((1024/M)*Real.log (1+ν*m j)+C*M^(-(2/3:ℝ))*(l j^(2/3:ℝ)*m j^(1/3:ℝ))) :=
      Finset.sum_le_sum fun j _ => hPrice j
    _ = (1024/M)*(∑ j, Real.log (1+ν*m j))+
          C*M^(-(2/3:ℝ))*(∑ j, l j^(2/3:ℝ)*m j^(1/3:ℝ)) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    _ ≤ (1024/M)*(count*Real.log (1+ν*(∑ j,m j)/count))+
          C*M^(-(2/3:ℝ))*(∑ j,l j)^(2/3:ℝ)*(∑ j,m j)^(1/3:ℝ) := by
      rw [mul_assoc (C * M^(-(2/3:ℝ)))]
      exact add_le_add (mul_le_mul_of_nonneg_left hLog (by positivity))
        (mul_le_mul_of_nonneg_left hShape (by positivity))
    _ = _ := by
      dsimp [ν,m,l,C,M]
      congr 1
      have he : 1+T*(clockMass D.N D.β D.ρ*bandValue D.s i)/512*
          (∑ j, (η j).real univ)/count =
          1+(∑ j, (η j).real univ)*T*(clockMass D.N D.β D.ρ*bandValue D.s i)/(512*count) := by ring
      rw [he]
      ring

end
end SKSharp
