module
public import UWindowEnvelope

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 1100000 in
theorem ChainCell.normalized_y_at_order
    {D : Trial} {ζ : Measure Level} {a b q : Level} {W K F top C : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hK : 0 < K) (hF : 0 < F)
    (hClock : ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2)
    (hq : q ∈ trimmedCore ζ (W/F)) (k : ℕ) (hk : 2 ≤ k)
    (hPrice : d.Prices (2*k-2) ((1024*energyConstant (tailConstant top C))*
      ((((2*k-2:ℕ):ℝ)+2)^7))) :
    MomentBound (law D) k (fun ω => Y D q ω/W) (momentConstant top C*(k:ℝ)^7) := by
  let Q := 1024*energyConstant (tailConstant top C)
  let o := 2*k-2
  have ho : o+2 = 2*k := by dsimp [o]; omega
  have ho' : (o:ℝ)+2 = 2*(k:ℝ) := by exact_mod_cast ho
  have ha : q ∈ Icc (d.l 0) (d.r 0) := by
    rw [g.left,g.right,show trim (W/F) 0 = W/F by simp [trim]]
    exact hq
  have hq' := g.center hK hF ha
  have hClock₀ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 0) (d.r 1) := by
    apply (div_le_iff₀ (pow_pos d.active 2)).mpr
    exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^0).trans (hClock 0)
  have hClock' := hClock₀.trans (Energy.elapsedClock_left_le D ha.2
    (g.right_gap (div_pos d.active hF) hK 0).le)
  have hCost : Q*((o:ℝ)+2)^7 ≤ (128*Q)*(k:ℝ)^7 := by apply le_of_eq; rw [ho']; ring
  obtain ⟨hS,_⟩ := center_endpoint hPrice (by norm_num)
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (energyConstant_pos _).le))
    (by norm_num) hq'.1 hq'.2 hClock' hk ho.ge hCost
  have hC : 8*LowerChain.endpointCoefficient 4 (128*Q) (1/16) ≤ momentConstant top C := by
    unfold momentConstant Q
    rw [← mul_assoc,show (128:ℝ)*1024 = 131072 by norm_num]
    exact le_max_right _ _
  exact hS.enlarge (mul_le_mul_of_nonneg_right hC (pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 7))

set_option maxHeartbeats 1500000 in
theorem ChainCell.raw_envelope_at_order {D : Trial} {ζ : Measure Level} {a b : Level} {W K F top C : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hW₁ : W ≤ 1) (hK : 0 < K) (hF : 0 < F)
    (hClock : ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2)
    (k : ℕ) (hk : 2 ≤ k)
    (hPrice : d.Prices (2*k-2) ((1024*energyConstant (tailConstant top C))*
      ((((2*k-2:ℕ):ℝ)+2)^7))) :
    ∃ U : Point D → ℝ, MomentBound (law D) k U (rawEnvelopeCoefficient top C*(k:ℝ)^7) ∧
      ∀ q ∈ trimmedCore ζ (W/F), ∀ ω, |Y D q ω/W| ≤ U ω := by
  let P := law D
  let p := 2*k
  let o := p-2
  let A := (1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7
  let B := Flank.Chain.bound W 4 A 1
  let V := Energy.scoreOscillation D (d.l 0) (d.r 0)
  have hp : o+2 = p := by unfold o p; omega
  have hp₀ : 0 < p := by unfold p; omega
  have hW₀ := d.active
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₇ : 1 ≤ (k:ℝ)^7 := one_le_pow₀ hk₁
  have hk_le : (k:ℝ) ≤ (k:ℝ)^7 := by simpa only [pow_one] using pow_le_pow_right₀ hk₁ (by norm_num : (1:ℕ)≤7)
  let _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hOrd := (d.frame 0).ordered
  have hGap := g.right_gap (div_pos hW₀ hF) hK 0
  have hN := (d.frame 0).size
  have hρ := (d.frame 0).active
  have hClock₀ : (1/8:ℝ) ≤ elapsedClock D (d.r 0) (d.r 1)*W^2 := by simpa using hClock 0
  have hPrices : d.Prices o A := hPrice
  have hClose : d.sizeAt p 1 ≤ B := by rw [← hp]; exact hPrices.close 1
  have hRadius : Flank.radius D W p (d.l 0) (d.r 1) ≤ 4*B :=
    (LowerChain.radius_left_le D hN hρ hW₀.le (g.leftNested 0) (hOrd.trans hGap.le) (by unfold p; omega)).trans
      (mul_le_mul_of_nonneg_left hClose (by norm_num))
  have hDisp : lpNorm (disp D (d.l 0) (d.r 1)) (p:ENNReal) P ≤ 4*B := by
    refine le_trans ?_ hRadius
    unfold Flank.radius
    exact le_add_of_nonneg_left hW₀.le |>.trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hON := Energy.scoreOscillation_moment D hN hρ hOrd hGap ⟨hW₀,hW₁⟩ p (by unfold p; omega)
  have hCost : 2*(4320*(p:ℝ)/(elapsedClock D (d.r 0) (d.r 1)*W)) ≤ 69120*(p:ℝ)*W := by
    have hD : 0 < elapsedClock D (d.r 0) (d.r 1)*W := mul_pos (Path.positive hρ hGap) hW₀
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    have h := mul_le_mul_of_nonneg_left hClock₀ (by positivity : 0 ≤ 69120*(p:ℝ))
    linarith only [h]
  have hVm : Measurable V := Energy.measurable_scoreOscillation D hN hρ hOrd
  have hVb : MemLp V ⊤ P := MemLp.of_bound hVm.aestronglyMeasurable 6 (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (Energy.scoreOscillation_bounds D hOrd ω).1]
    exact (Energy.scoreOscillation_bounds D hOrd ω).2)
  have hV : MomentBound P p V (8*W+24*B+69120*(p:ℝ)*W) := by
    apply (MomentBound.iff_norm hp₀ hVb (by unfold B Flank.Chain.bound Flank.Chain.factor A; positivity [energyConstant_pos (tailConstant top C)])).mpr
    exact hON.trans (by linarith only [hDisp,hCost])
  have hCore : trimmedCore ζ (W/F) = Icc (d.l 0) (d.r 0) := by
    unfold trimmedCore
    rw [g.left,g.right,show trim (W/F) 0=W/F by simp [trim]]
  have hStart : d.l 0 ∈ trimmedCore ζ (W/F) := hCore.symm ▸ left_mem_Icc.mpr hOrd
  have hY := (g.normalized_y_at_order hK hF hClock hStart k hk hPrice).abs
  let U (ω : Point D) := |Y D (d.l 0) ω/W|+W⁻¹*V ω+4
  have hV' := (hV.lower (p:=k) (by unfold p; omega)).scale W⁻¹
  have hConst : MomentBound P k (fun _ => (4:ℝ)) 4 := ⟨memLp_const _,by norm_num,by simp⟩
  have hU := (hY.add hV' (by omega)).add hConst (by omega)
  refine ⟨U,hU.enlarge ?_,?_⟩
  · rw [abs_of_pos (inv_pos.mpr hW₀)]
    have hA₀ : A = (131072*energyConstant (tailConstant top C))*(k:ℝ)^7 := by
      have hCast : (o:ℝ)+2 = 2*(k:ℝ) := by exact_mod_cast hp
      unfold A
      rw [hCast,mul_pow]
      ring
    have hBexp : B ≤ (2*41^2+800*131072*energyConstant (tailConstant top C))*8^3*(k:ℝ)^7*W := by
      unfold B Flank.Chain.bound Flank.Chain.factor
      rw [hA₀]
      have h := mul_le_mul_of_nonneg_right hk₇ (show 0 ≤ (2:ℝ)*41^2 by norm_num)
      have h' := mul_le_mul_of_nonneg_right h hW₀.le
      linarith only [h']
    have hPw : (p:ℝ) ≤ 2*(k:ℝ)^7 := by unfold p; push_cast; exact mul_le_mul_of_nonneg_left hk_le (by norm_num)
    have h := mul_le_mul_of_nonneg_right hPw (mul_nonneg (by norm_num : (0:ℝ)≤69120) hW₀.le)
    unfold rawEnvelopeCoefficient
    apply (le_of_mul_le_mul_left ?_ hW₀)
    have hCancel (s : ℝ) : W*(W⁻¹*s) = s := by rw [← mul_assoc,mul_inv_cancel₀ hW₀.ne',one_mul]
    rw [mul_add,mul_add,hCancel]
    have h1 := mul_le_mul_of_nonneg_right hk₇ hW₀.le
    linarith only [hBexp,h,h1]
  · intro q hq ω
    have hq' : q ∈ Icc (d.l 0) (d.r 0) := hCore ▸ hq
    have ha : d.l 0 ∈ Icc (d.l 0) (d.r 0) := left_mem_Icc.mpr hOrd
    have hOsc : |Energy.scoreStar D q ω-Energy.scoreStar D (d.l 0) ω| ≤ V ω :=
      Energy.scoreOscillation_controls D ha hq' ω
    have hFrame := d.frame 0
    have hg : |expectedSelfOverlap D q-expectedSelfOverlap D (d.l 0)| ≤ 4*W := by
      have hb := hFrame.bracket hq'
      have hc := hFrame.bracket ha
      exact abs_le.mpr ⟨by linarith only [hFrame.width,hb.1,hc.2],by linarith only [hFrame.width,hb.2,hc.1]⟩
    have hYs : |Y D q ω-Y D (d.l 0) ω| ≤ V ω+4*W := by
      unfold Y
      rw [show Energy.scoreStar D q ω-expectedSelfOverlap D q-
        (Energy.scoreStar D (d.l 0) ω-expectedSelfOverlap D (d.l 0)) =
        (Energy.scoreStar D q ω-Energy.scoreStar D (d.l 0) ω)-
          (expectedSelfOverlap D q-expectedSelfOverlap D (d.l 0)) by ring]
      exact (abs_sub _ _).trans (add_le_add hOsc hg)
    have hBasic : |Y D q ω| ≤ V ω+4*W+|Y D (d.l 0) ω| := by
      calc
        _ = |(Y D q ω-Y D (d.l 0) ω)+Y D (d.l 0) ω| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left hYs |Y D (d.l 0) ω|)
    rw [abs_div,abs_of_pos hW₀]
    apply (div_le_iff₀ hW₀).mpr
    unfold U
    rw [abs_div,abs_of_pos hW₀]
    exact hBasic.trans_eq (by field_simp; ring)

end
end SKSharp.UpperFlank
