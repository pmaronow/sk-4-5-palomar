module
public import SX.Short.Statements.Higher

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper UpperFlank
open scoped Classical

private theorem clip_bound_aux {C y : ℝ} (hC : 0 ≤ C) :
    |SKUpper.clip C y| ≤ C := by
  unfold SKUpper.clip
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private theorem cost_congr_ae_aux {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    {F G : Z → ℝ} {B : ℝ} (hFG : F =ᵐ[χ] G)
    (hG : Integrable G χ ∧ UpperFlank.listAbs χ G ≤ B) :
    Integrable F χ ∧ UpperFlank.listAbs χ F ≤ B := by
  refine ⟨hG.1.congr hFG.symm, ?_⟩
  have hL : UpperFlank.listAbs χ F = UpperFlank.listAbs χ G := by
    unfold UpperFlank.listAbs
    exact integral_congr_ae (hFG.fun_comp abs)
  rw [hL]
  exact hG.2

private theorem short_price_growth_aux (m h k₀ k : ℕ)
    (hk : 9 * k₀ ≤ k) (hh : h ≤ m + 2) :
    (2:ℝ)^(k₀*(h+1)^2) ≤ SKSharp.Sides.price m k := by
  unfold SKSharp.Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  have hlin : h + 1 ≤ 3 * (m + 1) := by omega
  have hsquare : (h + 1)^2 ≤ 9 * (m + 1)^2 := by
    calc
      (h + 1)^2 ≤ (3 * (m + 1))^2 := Nat.pow_le_pow_left hlin 2
      _ = 9 * (m + 1)^2 := by ring
  have hexp : k₀ * (h + 1)^2 ≤ k * (m + 1)^2 := by
    calc
      k₀ * (h + 1)^2 ≤ k₀ * (9 * (m + 1)^2) := Nat.mul_le_mul_left _ hsquare
      _ = (9 * k₀) * (m + 1)^2 := by ring
      _ ≤ k * (m + 1)^2 := Nat.mul_le_mul_right _ hk
  exact_mod_cast hexp

public theorem ShortVariation : SKSharp.ShortVariationStatement := by
  unfold SKSharp.ShortVariationStatement
  intro hNorm hFresh
  unfold SKSharp.ShortThen
  intro Z _ s a
  obtain ⟨k₀, hFresh⟩ := hFresh (β := s.β) s.beta
  refine Filter.eventually_atTop.2 ⟨9*k₀, ?_⟩
  intro k hk
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro n hn x hkx u hu f w hw hInput
  rcases hInput with ⟨hLocal, hOccupied⟩
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  let _ : IsFiniteMeasure u.ζ := hu.finite
  have hβ : x.D.β = s.β := x.time.2.1
  have hClock : VarianceClockGeometry x.D := x.geometry.2.1
  have hMass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hFreshD := hFresh x.D hβ hClock hMass f.m f.hm f.size f.ht f.hc
  have hK : 9*k₀ ≤ k := hk
  have hK0 : k₀ ≤ k := by omega
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hr1 : x.r ≤ 1 := radius_le x.D.positiveSize
  have hbpos : 0 < x.newClip := Real.rpow_pos_of_pos hr _
  have hb1 : x.newClip ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  have hb2 : x.newClip ≤ 2 := hb1.trans (by norm_num)
  have hC : 0 ≤ x.oldClip := (Real.rpow_pos_of_pos hr _).le
  have he : 0 ≤ 2*x.reach := by positivity
  have hV : 0 ≤ shortFreeVariance x.D :=
    integral_nonneg fun q => replicaVariance_nonneg x.D q
  have hO : Measurable u.o := hu.growth.rankMeas
  have hq : Measurable u.q := hu.growth.markMeas
  have hPast : Measurable (fun z : Z => u.past w z) := by
    apply measurable_pi_iff.mpr
    intro i
    exact rankHistoryMark_measurable hO hq (u.offsets w i)
  have hp (b : Bool) : Measurable (u.p w.length b) :=
    (rankMark_measurable u.ζ _).comp hO
  have hX : Measurable (u.upper w false) := by
    change Measurable (fun z => (u.past w z, u.p w.length false z))
    exact hPast.prodMk (hp false)
  have ht : Measurable (u.p w.length true) := hp true
  have hScreenM := hLocal.2.2.2.1
  let Gm : Z → JointTest (u.len w) x.D.N := fun z y => (hScreenM y).mk _ z
  have hClipM : Measurable (fun y : ℝ => SKUpper.clip x.oldClip y) := by
    unfold SKUpper.clip
    exact measurable_const.max (measurable_const.min measurable_id)
  let G : Z → JointTest (u.len w) x.D.N := fun z y => SKUpper.clip x.oldClip (Gm z y)
  have hGm : ∀ y, Measurable (fun z => Gm z y) := by
    intro y
    exact (hScreenM y).stronglyMeasurable_mk.measurable
  have hGmeas : ∀ y, Measurable (fun z => G z y) := by
    intro y
    exact hClipM.comp (hGm y)
  have hGae : ∀ᵐ z ∂u.χ, Gm z = u.centered f w z := by
    have hy : ∀ᵐ z ∂u.χ, ∀ y, (hScreenM y).mk _ z = u.centered f w z y :=
      ae_all_iff.mpr (fun y => ((hScreenM y).ae_eq_mk).mono fun z hz => hz.symm)
    filter_upwards [hy] with z hz
    funext y
    exact hz y
  have hGscreen : ∀ᵐ z ∂u.χ, G z = u.screened f w z := by
    filter_upwards [hGae] with z hz
    change (fun y => SKUpper.clip x.oldClip (Gm z y)) =
      (fun y => SKUpper.clip x.oldClip (u.centered f w z y))
    funext y
    exact congrArg (SKUpper.clip x.oldClip) (congrFun hz y)
  have hTwig := hLocal.2.2.2.2.1
  have hIgnore : ∀ᵐ z ∂u.χ,
      Heat.Sites.IgnoresMovingPair (D := x.D) (G z) (none,false) (none,true) := by
    filter_upwards [hTwig, hGae] with z hz hEq
    intro y y' hyy
    dsimp [G]
    rw [congrFun hEq y, congrFun hEq y']
    exact congrArg (SKUpper.clip x.oldClip) (hz.1 y y' hyy)
  have hGood : ∀ᵐ z ∂u.χ,
      shortFreshWindow (u.upper w false z) (u.p w.length true z) (u.q z)
        (u.p w.length true z) ∧
      Heat.Sites.IgnoresMovingPair (D := x.D) (G z) (none,false) (none,true) ∧
      ∀ y, |G z y| ≤ x.oldClip := by
    filter_upwards [hOccupied.1, hIgnore] with z hw' hi
    refine ⟨hw', hi, fun y => ?_⟩
    exact clip_bound_aux hC
  have hOcc : ∀ q, u.χ.real {z | q ∈ Icc (u.q z) (u.p w.length true z)} ≤ 2*x.reach :=
    hOccupied.2
  have hPrice := short_price_growth_aux w.length (u.len w) k₀ k hK (by
    have hs : u.seed ≤ 2 := by unfold ShortRun.seed; split <;> omega
    dsimp [ShortRun.len]
    omega)
  change u.Variation f w k
  unfold ShortRun.Variation
  intro a' ha'
  have ha24 : a' ∈ Finset.Icc 2 4 := by
    have hh := Finset.mem_Icc.mp ha'
    exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
  have hResult' := hFreshD Z u.χ (u.len w) a' ha24 x.newClip x.oldClip (2*x.reach)
    hbpos hb2 hC he (u.upper w false) (u.p w.length true) u.q (u.p w.length true) G
    hX ht hq ht hGmeas hGood hOcc
  let Q' := Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc
  let F' := fun z => shortClippedFresh x.D f.ht.1 Q'
    ((u.upper w false z).1, u.p w.length true z) (G z) a' x.newClip -
      shortClippedFresh x.D f.ht.1 Q' (u.upper w false z) (G z) a' x.newClip
  obtain ⟨hInt', hBound''⟩ := hResult'
  have hPrice' := short_price_growth_aux w.length (u.len w) k₀ k hK (by
    have hs : u.seed ≤ 2 := by unfold ShortRun.seed; split <;> omega
    dsimp [ShortRun.len]
    omega)
  have hFactor' :
      0 ≤ x.oldClip * x.newClip^(a'-2) * (2*x.reach) * shortFreeVariance x.D := by
    positivity
  have hCoeff' : (2:ℝ)^(k₀*(u.len w+1)^2) * x.oldClip * x.newClip^(a'-2) *
      (2*x.reach) * shortFreeVariance x.D ≤
      SKSharp.Sides.price w.length k * x.oldClip * x.newClip^(a'-2) *
        (2*x.reach) * shortFreeVariance x.D := by
    calc
      _ = (2:ℝ)^(k₀*(u.len w+1)^2) *
          (x.oldClip * x.newClip^(a'-2) * (2*x.reach) * shortFreeVariance x.D) := by ring
      _ ≤ SKSharp.Sides.price w.length k *
          (x.oldClip * x.newClip^(a'-2) * (2*x.reach) * shortFreeVariance x.D) :=
        mul_le_mul_of_nonneg_right hPrice' hFactor'
      _ = _ := by ring
  have hBoundFinal : UpperFlank.listAbs u.χ F' ≤
      SKSharp.Sides.price w.length k * x.oldClip * x.newClip^(a'-2) *
        (2*x.reach) * shortFreeVariance x.D := by
    exact hBound''.trans hCoeff'
  unfold ShortRun.Cost
  refine cost_congr_ae_aux ?_ ⟨hInt', hBoundFinal⟩
  filter_upwards [hGscreen] with z hz
  rw [hz]
  rfl

end SKSharp.Short.Proofs
