module
public import SitesPairMean

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

def powerLoss (m : ℕ) (d : ℝ) := (m:ℝ)*d*(2:ℝ)^m

theorem power_diff {u v d : ℝ} (hd : 0 ≤ d) (h : d ≤ 1) (e : |u-v| ≤ d) (m : ℕ) :
    abs (|u|^m - |v|^m) ≤ powerLoss m d * (1+|v|^m) := by
  have h₁ : |v| ≤ 1 + |v| := by linarith
  have h₂ : |u| ≤ 1 + |v| := by linarith [abs_sub_abs_le_abs_sub u v]
  have hp : abs (|u|-|v|) ≤ d := (abs_abs_sub_abs_le u v).trans e
  have hi : abs (|u|^m - |v|^m) ≤ (m:ℝ)*d*(1+|v|)^m := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      product_diff (show 1 ≤ 1+|v| by simp) hd (Finset.univ : Finset (Fin m))
        (u := fun _ => |u|) (v := fun _ => |v|) (fun _ _ => by rwa [abs_abs])
        (fun _ _ => by rwa [abs_abs]) (fun _ _ => hp)
  have hh : (1+|v|)^m ≤ (2:ℝ)^m*(1+|v|^m) := by
    have h' := abs_pow_le_add (1+|v|) 1 |v| (abs_nonneg _) (by rw [abs_of_pos (by positivity),abs_one]) m
    rwa [abs_of_pos (by positivity : 0 < 1+|v|),abs_one,one_pow] at h'
  exact hi.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_assoc ..).symm)

def siteStep (n : ℕ) (w : ℝ) := 2/((n+1:ℝ)*w)

theorem overlapPower_diff (hn : 0<n) (u v : Configuration (n+1)) (g : ℝ) {w : ℝ}
    (hw : 0<w) (he : siteStep n w ≤ 1) (m : ℕ) :
    |overlapPower g w m (SKRow.restConfiguration u,SKRow.restConfiguration v) -
      overlapPower g w m (u,v)| ≤ powerLoss m (siteStep n w)*(1+overlapPower g w m (u,v)) := by
  unfold overlapPower
  dsimp only
  apply power_diff (by unfold siteStep; positivity) he
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hw,siteStep,← div_div]
  exact div_le_div_of_nonneg_right (SKRow.restOverlap_error hn u v) hw.le

end
end SKSharp.Heat.Sites
