module
public import SKUpper.Route.Marked.ThirdNativeExtraPrice
import all SKUpper.Route.Marked.ThirdNativeExtraPrice
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativeFollowup
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.rankPay SKUpper.integral_rankPay_le from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sum_excess_degree from SKUpper.Route.Marked.ThirdNativeExtraPrice

def overlayRanks (D : Trial) : Measure ℝ := freeRanks D.s + Measure.dirac 0

instance overlayRanks_finite (D : Trial) : IsFiniteMeasure (overlayRanks D) := by
  let _ := Marked.freeRanks_finite D
  unfold overlayRanks
  infer_instance

theorem integral_overlayRanks {D : Trial} {g : ℝ → ℝ} (hg : Integrable g (freeRanks D.s)) :
    (∫ r, g r ∂overlayRanks D) = g 0 + ∫ r, g r ∂freeRanks D.s := by
  rw [overlayRanks,integral_add_measure hg (integrable_dirac (by simp)),integral_dirac,add_comm]

def addressRank {v : ℕ} : AddressChoice v → ℝ
  | Sum.inl _ => 0
  | Sum.inr iw => iw.2

def addressCDF {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : AddressChoice v → ℝ
  | Sum.inl i => cdf D (T.level i)
  | Sum.inr _ => 1

def occupiedAddress {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : AddressChoice v → Prop
  | Sum.inl i => 2 ≤ outgoingCount T i
  | Sum.inr iw => legalChoice D T (.inr iw)

theorem address_integral_overlay (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F : AddressChoice v → ℝ) (g : ℝ → ℝ) (gm : Measurable g)
    (gi : Integrable g (freeRanks D.s)) (gn : ∀ w, 0 ≤ g w)
    (bd : ∀ b, occupiedAddress D T b → |addressCDF D T b * F b| ≤ g (addressRank b)) :
    |∫ b, F b ∂addressRankMeasure D T| ≤ (k:ℝ) * ∫ w, g w ∂overlayRanks D := by
  have hpos : 0 ≤ (k:ℝ) * ∫ w, g w ∂overlayRanks D := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg gn)
  by_cases hi : Integrable F (addressRankMeasure D T)
  · let E := fun i : Fin (v+1) => {w | legalAddress T (i,freeQuantile D w)}
    let deg := fun i : Fin (v+1) => (outgoingCount T i : ℝ)-1
    have hd (i) : 0 ≤ deg i := by
      have hx : 1 ≤ outgoingCount T i := outgoingCount_pos T i
      dsimp [deg]
      exact sub_nonneg.mpr (by exact_mod_cast hx)
    have hdle (i) : |(deg i * cdf D (T.level i)) * F (.inl i)| ≤ deg i * g 0 := by
      by_cases h : 2 ≤ outgoingCount T i
      · rw [mul_assoc,abs_mul,abs_of_nonneg (hd i)]
        exact mul_le_mul_of_nonneg_left (bd (.inl i) h) (hd i)
      · have hx := outgoingCount_pos T i
        have hy : outgoingCount T i = 1 := by omega
        simp [deg,hy]
    have hfree (i) : |∫ w in E i, F (.inr (i,w)) ∂freeRanks D.s| ≤
        ∫ w in E i, g w ∂freeRanks D.s := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le gi.restrict
      filter_upwards [ae_restrict_mem (μ := freeRanks D.s) (reservedLegalRankFiber_measurableV4 D T i),
        ae_restrict_of_ae (s := E i) (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s)) measurableSet_Ioo)] with w hw hI
      simpa only [Real.norm_eq_abs,addressCDF,addressRank,one_mul] using bd (.inr (i,w)) (And.intro hI hw)
    obtain ⟨hRG,hcost⟩ := integral_rankPay_le D T gm gi gn
    rw [integral_addressRankMeasure_eq_fibersV4 D T (rankPay g) hRG] at hcost
    simp only [rankPay,mul_zero,zero_add] at hcost
    rw [integral_addressRankMeasure_eq_fibersV4 D T F hi,integral_overlayRanks gi]
    calc
      _ ≤ ∑ i, |(deg i * cdf D (T.level i)) * F (.inl i) +
          ∫ w in E i, F (.inr (i,w)) ∂freeRanks D.s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (deg i * g 0 + ∫ w in E i, g w ∂freeRanks D.s) :=
        Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add (hdle i) (hfree i))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,show ∑ i, deg i = (k:ℝ)-1 from sum_excess_degree T,mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (gn 0)) hcost
  · rw [integral_undef hi,abs_zero]
    exact hpos

end SKUpper.Route.MarkedHeat.ThirdNative
