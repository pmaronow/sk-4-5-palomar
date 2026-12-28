module
public import KSitesAnchoredExterior
public import KSpineOutsideVariation

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar SKSharp.Thermal

variable {O : Type} [Fintype O]

set_option maxHeartbeats 1750000 in
theorem scalarOffExteriorSlope_lip (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q u : ClockLevel) (htq : S.cut 0≤q) (hqu : q≤u)
    {βMax M : ℝ} {R : ℕ → ℝ} (hB : (siteScalarBeta D)^2≤βMax^2) (hR : JetCaps (siteScalarBeta D) R)
    (hR₀ : ∀ j,0≤R j) (hM : 0≤M) (hMb : ∀ e P,‖exteriorPhysicalWeight D clock ht G i e P‖≤M) :
    let C := (16*(S.size:ℝ)^2*((S.size+2:ℕ):ℝ)^2+8*(S.size:ℝ)^2)*M*exteriorCovarianceRate βMax R
    ‖scalarOffExteriorSlope D clock ht G a b i μ S u-scalarOffExteriorSlope D clock ht G a b i μ S q‖ ≤ C*((u:ℝ)-q) := by
  intro C
  let w := nativeScalarWeights μ D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  let β := siteScalarBeta D
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  let A : Name O → Bool := keepPair (.inl a) (.inl b)
  let t := S.cut 0
  let H := exteriorPhysicalWeight D clock ht G i
  let F (e : Option Bool) (p : ℝ) (P : Spine (Name O)) :=
    H e P*anchoredExteriorSlope β μ A (exteriorMarkerMask i e) t e.isSome P p
  let B := M*(exteriorRateCap βMax R+βMax^2*jetPrice R hessianSquare)
  let E := M*exteriorCovarianceRate βMax R*((u:ℝ)-q)
  have hF (e : Option Bool) : SpineTestMeasurable (F e) := fun P =>
    (exteriorPhysicalWeight_measurable (E := ℝ) D clock ht G i e P).mul
      (anchoredExteriorSlope_measurable β hβ μ A (exteriorMarkerMask i e) t e.isSome P)
  have hb (e : Option Bool) (p : ℝ) (P : Spine (Name O)) : ‖F e p P‖≤B := by
    rw [show F e p P=H e P*_ from rfl,norm_mul]
    exact mul_le_mul (hMb e P) (anchoredExteriorSlope_bdd hB hR hR₀ μ A _ t _ P p) (norm_nonneg _) hM
  have hDiff (e : Option Bool) (P : Spine (Name O)) : ‖F e u P-F e q P‖≤E := by
    unfold F
    rw [←mul_sub,norm_mul]
    exact (mul_le_mul (hMb e P) (anchoredExteriorSlope_lip hβ hB hR hR₀ μ A
      (exteriorMarkerMask i e) t e.isSome P q u htq hqu) (norm_nonneg _) hM).trans_eq (by dsimp only [E]; ring)
  have hBn : 0≤B := (norm_nonneg _).trans (hb none q S)
  have hEn : 0≤E := (norm_nonneg _).trans (hDiff none S)
  have hs : D.s∈Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hw := nativeScalarWeights_bounded μ D.s hs
  have hL := nativeScalarWeights_left_measurable μ D.s
  have hR' := nativeScalarWeights_right_measurable μ D.s
  let T (p : ℝ) := S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (F none p))
  let V (e : Bool) (p : ℝ) := S.outside w (mark i (!e)) 0 (F (some e) p)
  have hTwo : ‖T u-T q‖≤(1+2*(1:ℝ)+1)^2*(S.size:ℝ)^2*((S.size+2:ℕ):ℝ)^2*E :=
    S.outsideTwo_sub_norm_le w hw hL hR' (mark i false) (mark i true) 0 _ _
      ((hF none).specialize u) ((hF none).specialize q) hBn hBn hEn (hb none u) (hb none q) (hDiff none)
  have hOne (e : Bool) : ‖V e u-V e q‖≤(1+2*(1:ℝ)+1)*(S.size:ℝ)^2*E :=
    S.outside_sub_norm_le w hw hL hR' (mark i (!e)) 0 _ _
      ((hF (some e)).specialize u) ((hF (some e)).specialize q) hBn hBn hEn
      (fun P _ => hb (some e) u P) (fun P _ => hb (some e) q P) (fun P _ => hDiff (some e) P)
  change ‖T u+V true u+V false u-(T q+V true q+V false q)‖≤_
  rw [show T u+V true u+V false u-(T q+V true q+V false q)=
    (T u-T q)+(V true u-V true q)+(V false u-V false q) by ring]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hTwo (hOne true))) (hOne false))).trans_eq
    (by dsimp only [C,E]; ring)

end
end SKSharp.Heat.Sites
