module
public import SidesWindow
public import LowerLocalMoments

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

open LowerChain
variable {Q ξ G : ℝ} {d : Flank.Chain D W G}

def windowPrice (k : ℕ) (H : ℝ) := 64*H*(((2*k)*2:ℕ):ℝ)^7

lemma scale_bound (hG : 0 ≤ G) (hW : 0 < W)
    (h : G*W+6*Flank.Chain.bound W G A 0 ≤ B) (i : ℕ) :
    G*W+6*Flank.Chain.bound W G A i ≤ (8:ℝ)^i*B := by
  have hx := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8^i by positivity)
  have hg := le_mul_of_one_le_left (mul_nonneg hG hW.le)
    (one_le_pow₀ (n := i) (by norm_num : (1:ℝ) ≤ 8))
  unfold Flank.Chain.bound at hx ⊢
  rw [pow_zero] at hx
  linarith only [hx,hg]

theorem chain_window (h : d.Prices n A) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hξ : 0 < ξ)
    (h01 : d.l 1 ≤ d.l 0) (h12 : d.l 2 ≤ d.l 1)
    (hr : d.r 0 < d.r 1) (hs : d.r 1 < d.r 2)
    (hc : ξ/W^2 ≤ elapsedClock D (d.r 0) (d.r 1))
    (hc' : ξ/W^2 ≤ elapsedClock D (d.r 1) (d.r 2))
    (hk : 2 ≤ k) (hp : 2*((2*k)*2) ≤ n+2) (hA : A ≤ Q*(((2*k)*2:ℕ):ℝ)^7) :
    let R := windowPrice k (endpointCoefficient G Q ξ)*W
    MomentBound (law D) 2 (disp D (d.l 0) (d.r 0)) R ∧
    Window D (Icc (d.l 0) (d.r 0)) (2*k) (2*(2*charge (2*k) R)) := by
  let m := (2*k)*2
  let B := endpointCoefficient G Q ξ/36*(m:ℝ)^7*W
  let R := windowPrice k (endpointCoefficient G Q ξ)*W
  have hkm : k ≤ m := by unfold m;omega
  have hmk := hk.trans hkm
  have he : R = 36*(64*B) := by unfold R B m windowPrice;ring
  obtain ⟨hb,hp₀,hp₂⟩ := endpoint_costs d.active hG hQ hξ hc' hmk hA
  have h₀ : 0 < B := hb
  have h₁ := scale_bound hG d.active hp₀ 1
  have h₂ := scale_bound hG d.active hp₀ 2
  have hs' : d.r 1 ∈ Icc (d.l 2) (d.r 2) :=
    ⟨h12.trans (d.frame 1).ordered,hs.le⟩
  have hpos : 0 < 64*B := by positivity
  have hm : replicaMoment D (d.r 1) 1 m ≤ R^m := by
    have hz := (h.endpoint 2 hs' (right_mem_Icc.mpr (d.frame 2).ordered) hs hmk hp hpos
      (by norm_num at h₂;exact h₂) (hp₂.trans (by change B ≤ 64*B;linarith only [h₀])) 1).2
    rw [inv_one,abs_one,one_mul] at hz
    rw [he]
    exact hz
  have hbr (q) (hq : q ∈ Icc (d.l 0) (d.r 0)) : riskRadius D q (d.r 1) k ≤ R := by
    have h₃ := hc.trans (Energy.elapsedClock_left_le D hq.2 hr.le)
    have h₄ := (endpoint_costs d.active hG hQ hξ h₃ hmk hA).2.2
    have hv : 0 < elapsedClock D q (d.r 1) := lt_of_lt_of_le
      (div_pos hξ (pow_pos d.active _)) h₃
    have h₅ : riskRadius D q (d.r 1) k ≤ riskRadius D q (d.r 1) m := by
      unfold riskRadius
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkm) (by norm_num)) hv.le)
    rw [he]
    change 2 * riskRadius D q (d.r 1) m ≤ B at h₄
    linarith only [h₄,h₅,h₀]
  have hposG := mul_nonneg hG d.active.le
  have hB : G*W+6*Flank.Chain.bound W G A 1 ≤ R := by
    rw [he]
    exact h₁.trans (by change (8:ℝ)^1*B ≤ _;linarith only [h₀])
  have hC : Flank.Chain.bound W G A 0 ≤ R := by
    rw [he]
    change G*W+6*Flank.Chain.bound W G A 0 ≤ B at hp₀
    linarith only [hp₀,hposG,h₀]
  have : Nonempty (Icc (d.l 0) (d.r 0)) := ⟨⟨_,left_mem_Icc.mpr (d.frame 0).ordered⟩⟩
  refine ⟨((h.local 0).1.lower (by omega)).enlarge hC,?_⟩
  exact projected_window (d.frame 0).size (d.frame 0).active
    (side_window (d.frame 1) hk (right_mem_Icc.mpr (d.frame 1).ordered)
      (fun _ hq => Icc_subset_Icc h01 hr.le hq) (fun _ hq => hq.2.trans_lt hr) hbr
      ((h.local 1).1.lower (by omega)) ((h.local 1).2.lower (by omega)) hB hm)

end
end SKSharp.Sides
