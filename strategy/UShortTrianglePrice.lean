module
public import UShortPhysicalTriangle

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1300000 in
theorem rank_triangle_covariance_price {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    (χ : Measure T) (ν : Measure ℝ) (P : Measure Ω) [IsFiniteMeasure χ] [IsFiniteMeasure ν] [IsFiniteMeasure P]
    {F : T → Ω → ℝ} {G : ℝ → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    {U V : ℝ} (hU : 0 ≤ U) (hF' : ∀ z ω, |F z ω| ≤ U) (hG' : ∀ y ω, |G y ω| ≤ V)
    {R B K L : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {t x : T → ℝ} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • volume) (hν : ν ≤ ENNReal.ofReal L • volume)
    (hGood : ∀ᵐ z ∂χ, z ∈ cutScope R B t x) (J : ℕ)
    {A₀ B₀ C₀ D₀ G₀ : ℝ} (hC₀ : 0 ≤ C₀) {g : ℝ → ℝ}
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ G₀)
    (hCov : ∀ p, |cutCovKernel P F G p| ≤ C₀*g p.2) (hD₀ : (∫ y,g y^2 ∂ν) ≤ D₀)
    (hList : let N := cellIndex R B+1
      ∀ {w : T → ℝ}, Measurable w → (∀ z, |w z| ≤ 1) → ∀ {u : T → ℝ}, (u = t ∨ u = x) →
        ∀ n : Fin J, (∑ a : Fin N×Fin (2^n.val),
          ∫ ω,(∫ z in cutListRect R t u n a.1 a.2,w z*F z ω ∂χ)^2 ∂P) ≤ A₀)
    (hLevel : let N := cellIndex R B+1
      ∀ n : Fin J, (∑ a : Fin N×Fin (2^n.val),
        ∫ ω,(∫ y in cutLevelRect R n a.1 a.2,G y ω ∂ν)^2 ∂P) ≤ B₀) :
    (∫ z,|∫ y in Ico (t z) (x z),cutCovKernel P F G (z,y) ∂ν| ∂χ) ≤
      2*((J:ℝ)*(Real.sqrt A₀*Real.sqrt B₀)+
        C₀*Real.sqrt (L*cutMesh (2*R) J*χ.real univ)*Real.sqrt ((2*K*R)*D₀)) := by
  let N := cellIndex R B+1
  let Δ := C₀*Real.sqrt (L*cutMesh (2*R) J*χ.real univ)*Real.sqrt ((2*K*R)*D₀)
  let S := cutTriangle t x
  have hS : MeasurableSet S := cutTriangle_measurable ht hx
  let k := cutCovKernel P F G
  let j (z : T) := ∫ y in Ico (t z) (x z),k (z,y) ∂ν
  have hk : Measurable k := cutCovKernel_measurable P hF hG
  have hj : Measurable j := by
    have hi := ((hk.indicator hS).stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
    convert hi using 1
    funext z
    change (∫ y in Ico (t z) (x z),k (z,y) ∂ν) = _
    rw [← integral_indicator measurableSet_Ico]
    rfl
  let w (z : T) : ℝ := if 0 ≤ j z then 1 else -1
  have hw : Measurable w := Measurable.ite (measurableSet_le measurable_const hj) measurable_const measurable_const
  have hW (z : T) : |w z| ≤ 1 := by unfold w; split_ifs <;> norm_num
  have hSgn (z : T) : w z*j z = |j z| := by
    unfold w
    split_ifs with hz
    · rw [one_mul,abs_of_nonneg hz]
    · rw [neg_one_mul,abs_of_nonpos (le_of_not_ge hz)]
  let f (p : T×ℝ) := w p.1*k p
  have hf : Measurable f := (hw.comp measurable_fst).mul hk
  have hfb (p : T×ℝ) : |f p| ≤ C₀*g p.2 := by
    unfold f k
    rw [abs_mul]
    exact (mul_le_mul (hW _) (hCov p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfI : Integrable f (χ.prod ν) :=
    Integrable.of_bound hf.aestronglyMeasurable (C₀*G₀) (.of_forall fun p =>
      (hfb p).trans (mul_le_mul_of_nonneg_left (hgB _) hC₀))
  have hPos : (∫ z,|j z| ∂χ) = ∫ p in S,f p ∂χ.prod ν := by
    rw [← integral_indicator hS,integral_prod _ (hfI.indicator hS)]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    have he : (fun y => S.indicator f (z,y)) = (Ico (t z) (x z)).indicator (fun y => f (z,y)) := rfl
    change |j z| = ∫ y,S.indicator f (z,y) ∂ν
    rw [he,integral_indicator measurableSet_Ico]
    change |j z| = ∫ y in Ico (t z) (x z),w z*k (z,y) ∂ν
    rw [integral_const_mul,hSgn]
  let Fw (z : T) (ω : Ω) := w z*F z ω
  have hFw : Measurable (Function.uncurry Fw) := (hw.comp measurable_fst).mul hF
  have hFw' (z : T) (ω : Ω) : |Fw z ω| ≤ U := by
    unfold Fw
    rw [abs_mul]
    exact (mul_le_mul (hW _) (hF' _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hKernel : f = cutCovKernel P Fw G := by
    funext p
    unfold f k cutCovKernel Fw
    simp only [mul_assoc,integral_const_mul]
  have hPrefix (u : T → ℝ) (hu : Measurable u) (hUeq : u = t ∨ u = x)
      (hScope : ∀ᵐ z ∂χ, z ∈ cutScope R B t u) :
      |∫ p in cutPrefix R t u,f p ∂χ.prod ν| ≤ (J:ℝ)*(Real.sqrt A₀*Real.sqrt B₀)+Δ := by
    apply cut_prefix_price hR ht hu J χ ν f hfI hScope
    · dsimp only
      intro n
      have hRow := cut_depth_covariance_price χ ν P hFw hG hU hFw' hG'
        (R:=R) (t:=t) (x:=u) N n.val (hList hw hW hUeq n) (hLevel n)
      simpa only [hKernel,cutRect] using hRow
    · exact cut_last_rank_price hR hK hL ht hu J χ ν hχ hν hScope hC₀ hf hg hg₀ hgB hfb hD₀
  have hTT : ∀ᵐ z ∂χ, z ∈ cutScope R B t t :=
    hGood.mono fun z hz => ⟨hz.1,hz.2.1,le_rfl,le_add_of_nonneg_right hR.le⟩
  have hDiff := cut_triangle_difference hR ht hx χ ν f hfI hGood
  change (∫ p in S,f p ∂χ.prod ν) = _ at hDiff
  have h := (abs_sub _ _).trans (add_le_add (hPrefix x hx (Or.inr rfl) hGood) (hPrefix t ht (Or.inl rfl) hTT))
  rw [← hDiff,← hPos,abs_of_nonneg (integral_nonneg fun z => abs_nonneg (j z))] at h
  exact h.trans_eq (by unfold Δ; ring)

end
end SKSharp.UpperFlank
