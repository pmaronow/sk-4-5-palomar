module
public import SX.Lower.Statements.Secant
public import KSitesAnchoredExterior
public import KScalarExteriorSlope
public import KScalarExteriorShapePayoff
public import KSpineOutsideLinearity
public import KSpineOutsideBound
public import KSpineOutsideMeasurable
public import KScalarNativeWeights
public import ShortThermalJetBV

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Heat.Sites
  SKSharp.Heat.MarkedNames SKSharp.Scalar SKSharp.Thermal

private theorem small_mono {d A B : ℕ} {x : ℝ} (h : SKSharp.Sides.Small d A x) (hAB : A ≤ B) :
    SKSharp.Sides.Small d B x := by
  refine ⟨h.1, h.2.trans ?_⟩
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hAB)

private theorem const_bound (x : ℝ) (hx : 0 ≤ x) (B D : ℕ) : ∃ C : ℕ, ∀ d : ℕ,
    x * (48 * ((3*((d:ℝ)+1)+2) * (3*((d:ℝ)+1)+2)) * ((3*((d:ℝ)+1)+4) * (3*((d:ℝ)+1)+4))
      + 16 * ((3*((d:ℝ)+1)+2) * (3*((d:ℝ)+1)+2)))
      * SKSharp.Sides.price d B * SKSharp.Sides.price d D * SKSharp.Sides.price d D
      ≤ SKSharp.Sides.price d C := by
  refine ⟨⌈x⌉₊ + 99 + B + 2*D, fun d => ?_⟩
  have pp : SKSharp.Sides.Small d 5 (3*((d:ℝ)+1)+2) := by
    have h := SKSharp.Sides.Small.of_nat (d := d) (A := 5) (n := 3*(d+1)+2) (by omega)
    push_cast at h
    exact h
  have qq : SKSharp.Sides.Small d 7 (3*((d:ℝ)+1)+4) := by
    have h := SKSharp.Sides.Small.of_nat (d := d) (A := 7) (n := 3*(d+1)+4) (by omega)
    push_cast at h
    exact h
  have t48 : SKSharp.Sides.Small d 48 48 := by
    have h := SKSharp.Sides.Small.of_nat (d := d) (A := 48) (n := 48) (by omega)
    norm_num at h
    exact h
  have t16 : SKSharp.Sides.Small d 16 16 := by
    have h := SKSharp.Sides.Small.of_nat (d := d) (A := 16) (n := 16) (by omega)
    norm_num at h
    exact h
  have hx1 : SKSharp.Sides.Small d ⌈x⌉₊ x := SKSharp.Sides.Small.fixed d hx
  have p2 := pp.mul pp
  have q2 := qq.mul qq
  have s1 := (t48.mul p2).mul q2
  have s2 := t16.mul p2
  have sm := s1.add s2
  have full := (((hx1.mul sm).mul (SKSharp.Sides.Small.paid d B)).mul
    (SKSharp.Sides.Small.paid d D)).mul (SKSharp.Sides.Small.paid d D)
  exact (small_mono full (by omega)).2

private theorem outside_norm_le {I : Type} (w : SKSharp.Heat.CompactWeights) [IsFiniteMeasure w.free]
    {b m : ℝ} (hw : w.Bounded b m) (x : I) (S : SKSharp.Heat.Spine I) (F : SKSharp.Heat.Spine I → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ P, |F P| ≤ C) (T : SKSharp.Heat.Spine I)
    (hT : T.size ≤ S.size + 2) :
    |T.outside w x 0 F| ≤ (1 + 2*b + m) * ((S.size:ℝ) + 2)^2 * C := by
  have h1 := SKSharp.Heat.Spine.outside_bound w hw hC x 0 T F
    (fun P _ => by rw [Real.norm_eq_abs]; exact hF P)
  rw [Real.norm_eq_abs] at h1
  have hK : 0 ≤ 1 + 2*b + m := by linarith [hw.b_nonneg, hw.m_nonneg]
  have hsz : (T.size:ℝ) ≤ (S.size:ℝ) + 2 := by exact_mod_cast hT
  calc |T.outside w x 0 F| ≤ (1 + 2*b + m) * (T.size:ℝ)^2 * C := h1
    _ ≤ (1 + 2*b + m) * ((S.size:ℝ) + 2)^2 * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      apply mul_le_mul_of_nonneg_left _ hK
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsz 2

private theorem outside_nested_sub {I : Type} (w : SKSharp.Heat.CompactWeights) [IsFiniteMeasure w.free]
    {b m : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (S : SKSharp.Heat.Spine I) (i j : I) (f g : SKSharp.Heat.Spine I → ℝ)
    (hf : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => f))
    (hg : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => g))
    {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hfB : ∀ P, |f P| ≤ Cf) (hgB : ∀ P, |g P| ≤ Cg) (hCg : 0 ≤ Cg) :
    S.outside w i 0 (fun P => P.outside w j 0 f) - S.outside w i 0 (fun P => P.outside w j 0 g)
      = S.outside w i 0 (fun P => P.outside w j 0 (fun Q => f Q - g Q)) := by
  have hin : ∀ P : SKSharp.Heat.Spine I,
      P.outside w j 0 f - P.outside w j 0 g = P.outside w j 0 (fun Q => f Q - g Q) := by
    intro P
    exact (SKSharp.Heat.Spine.outside_static_sub w hw hCf hL hR j 0 P f g hf hg
      (fun Q => by rw [Real.norm_eq_abs]; exact hfB Q)
      (fun Q => by rw [Real.norm_eq_abs]; exact hgB Q)).symm
  have hmf : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => fun P : SKSharp.Heat.Spine I => P.outside w j 0 f) :=
    SKSharp.Heat.SpineTestMeasurable.outside_each hf w hL hR j 0
  have hmg : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => fun P : SKSharp.Heat.Spine I => P.outside w j 0 g) :=
    SKSharp.Heat.SpineTestMeasurable.outside_each hg w hL hR j 0
  have hK1 : 0 ≤ (1 + 2*b + m) * ((S.size:ℝ) + 2)^2 * Cf :=
    mul_nonneg (mul_nonneg (by linarith [hw.b_nonneg, hw.m_nonneg]) (sq_nonneg _)) hCf
  have hK2 : 0 ≤ (1 + 2*b + m) * ((S.size:ℝ) + 2)^2 * Cg :=
    mul_nonneg (mul_nonneg (by linarith [hw.b_nonneg, hw.m_nonneg]) (sq_nonneg _)) hCg
  have hBf : ∀ P : SKSharp.Heat.Spine I, P.size ≤ S.size + 2 →
      |P.outside w j 0 f| ≤ (1 + 2*b + m) * ((S.size:ℝ) + 2)^2 * Cf :=
    fun P hP => outside_norm_le w hw j S f hCf hfB P hP
  have hBg : ∀ P : SKSharp.Heat.Spine I, P.size ≤ S.size + 2 →
      |P.outside w j 0 g| ≤ (1 + 2*b + m) * ((S.size:ℝ) + 2)^2 * Cg :=
    fun P hP => outside_norm_le w hw j S g hCg hgB P hP
  rw [← SKSharp.Heat.Spine.outside_static_sub_bySize w hw hL hR i 0 S
    (fun P => P.outside w j 0 f) (fun P => P.outside w j 0 g) hmf hmg hK1 hK2
    (fun P hP => by rw [Real.norm_eq_abs]; exact hBf P hP)
    (fun P hP => by rw [Real.norm_eq_abs]; exact hBg P hP)]
  congr 1
  funext P
  exact hin P

private theorem outside_sub_one {I : Type} (w : SKSharp.Heat.CompactWeights) [IsFiniteMeasure w.free]
    {b m : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (S : SKSharp.Heat.Spine I) (i : I) (f g : SKSharp.Heat.Spine I → ℝ)
    (hf : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => f))
    (hg : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => g))
    {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hfB : ∀ P, |f P| ≤ Cf) (hgB : ∀ P, |g P| ≤ Cg) :
    S.outside w i 0 f - S.outside w i 0 g = S.outside w i 0 (fun P => f P - g P) :=
  (SKSharp.Heat.Spine.outside_static_sub w hw hCf hL hR i 0 S f g hf hg
    (fun Q => by rw [Real.norm_eq_abs]; exact hfB Q)
    (fun Q => by rw [Real.norm_eq_abs]; exact hgB Q)).symm

private theorem one_level_bound {I : Type} (choice : SKSharp.Low.SecantChoiceStatement)
    (w : SKSharp.Heat.CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (S : SKSharp.Heat.Spine I) (i : I) (hS : SKSharp.Heat.Placement.StrictAt 0 (S.plug (.leaf 0)))
    (f : SKSharp.Heat.ClockLevel → ℝ) (Dr U : ℝ)
    (hf : Integrable f w.free) (hfn : ∀ z, 0 ≤ f z) (hDr : 0 ≤ Dr) (hU : 0 ≤ U)
    (hcap : SKSharp.Low.SecantCap S f Dr)
    (Φ : SKSharp.Heat.Spine I → ℝ) (hΦm : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => Φ))
    (hΦb : ∃ K : ℝ, ∀ T, |Φ T| ≤ K)
    (hΦc : ∀ T, SKSharp.Low.SecantAdd S T i → ∀ R : ℝ, 0 ≤ R → SKSharp.Low.SecantCap T f R →
      |Φ T| ≤ U * R) :
    |S.outside w i 0 Φ| ≤ 4 * ((S.size:ℝ)+2)^2 * (U * (Dr + ∫ z, f z ∂w.free) + 0) := by
  obtain ⟨K, hK⟩ := hΦb
  exact choice I w hw hL hR S i hS f Dr U 0 hf hfn hDr hU (le_refl 0) hcap Φ hΦm
    ⟨K, fun T _ => hK T⟩
    (fun T hT R hR' hcapT => by rw [add_zero]; exact hΦc T hT R (hDr.trans hR') hcapT)

private theorem two_level_bound {I : Type} (choice : SKSharp.Low.SecantChoiceStatement)
    (w : SKSharp.Heat.CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (S : SKSharp.Heat.Spine I) (i j : I) (hS : SKSharp.Heat.Placement.StrictAt 0 (S.plug (.leaf 0)))
    (f : SKSharp.Heat.ClockLevel → ℝ) (Dr U : ℝ)
    (hf : Integrable f w.free) (hfn : ∀ z, 0 ≤ f z) (hDr : 0 ≤ Dr) (hU : 0 ≤ U)
    (hcap : SKSharp.Low.SecantCap S f Dr)
    (Φ : SKSharp.Heat.Spine I → ℝ) (hΦm : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => Φ))
    (hΦb : ∃ K : ℝ, ∀ T, |Φ T| ≤ K)
    (hΦc : ∀ T, SKSharp.Low.SecantAdd S T i → ∀ T', SKSharp.Low.SecantAdd T T' j →
      ∀ R : ℝ, 0 ≤ R → SKSharp.Low.SecantCap T' f R → |Φ T'| ≤ U * R) :
    |S.outside w i 0 (fun P => P.outside w j 0 Φ)| ≤
      4 * ((S.size:ℝ)+2)^2 * (4 * ((S.size:ℝ)+4)^2 * U * (Dr + ∫ z, f z ∂w.free)
        + 4 * ((S.size:ℝ)+4)^2 * U * ∫ z, f z ∂w.free) := by
  obtain ⟨K, hK⟩ := hΦb
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK S)
  have hI : 0 ≤ ∫ z, f z ∂w.free := integral_nonneg hfn
  have hUo : 0 ≤ 4 * ((S.size:ℝ)+4)^2 * U := by positivity
  have hVo : 0 ≤ 4 * ((S.size:ℝ)+4)^2 * U * ∫ z, f z ∂w.free := mul_nonneg hUo hI
  have hcapOuter : ∀ T, SKSharp.Low.SecantAdd S T i → ∀ R : ℝ, Dr ≤ R →
      SKSharp.Low.SecantCap T f R →
      |T.outside w j 0 Φ| ≤ 4 * ((S.size:ℝ)+4)^2 * U * R
        + 4 * ((S.size:ℝ)+4)^2 * U * ∫ z, f z ∂w.free := by
    intro T hT R hDR hcapT
    have hR0 : 0 ≤ R := hDr.trans hDR
    have hTS : SKSharp.Heat.Placement.StrictAt 0 (T.plug (.leaf 0)) :=
      ⟨hT.support.before, hT.support.ordered⟩
    have hin := choice I w hw hL hR T j hTS f R U 0 hf hfn hR0 hU (le_refl 0) hcapT Φ hΦm
      ⟨K, fun T' _ => hK T'⟩
      (fun T' hT' R' hR'' hcap' => by
        rw [add_zero]; exact hΦc T hT T' hT' R' (hR0.trans hR'') hcap')
    have hsz0 : (T.size:ℝ) ≤ (S.size:ℝ) + 2 := by exact_mod_cast hT.size
    have hpow : ((T.size:ℝ)+2)^2 ≤ ((S.size:ℝ)+4)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hpos : 0 ≤ U * (R + ∫ z, f z ∂w.free) := mul_nonneg hU (add_nonneg hR0 hI)
    calc |T.outside w j 0 Φ|
        ≤ 4 * ((T.size:ℝ)+2)^2 * (U * (R + ∫ z, f z ∂w.free) + 0) := by
          have hR' : U * (Dr + ∫ z, f z ∂w.free) + 0 = U * (Dr + ∫ z, f z ∂w.free) + 0 := rfl
          exact hin
      _ ≤ 4 * ((S.size:ℝ)+4)^2 * (U * (R + ∫ z, f z ∂w.free) + 0) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith
      _ = 4 * ((S.size:ℝ)+4)^2 * U * R + 4 * ((S.size:ℝ)+4)^2 * U * ∫ z, f z ∂w.free := by ring
  have hFm : SKSharp.Heat.SpineTestMeasurable (fun _ : Unit => fun P : SKSharp.Heat.Spine I => P.outside w j 0 Φ) :=
    SKSharp.Heat.SpineTestMeasurable.outside_each hΦm w hL hR j 0
  have hFb : ∃ K' : ℝ, ∀ T : SKSharp.Heat.Spine I, T.size ≤ S.size + 2 → |T.outside w j 0 Φ| ≤ K' :=
    ⟨(1 + 2*1 + 1) * ((S.size:ℝ)+2)^2 * K, fun T hT => outside_norm_le w hw j S Φ hK0 hK T hT⟩
  exact choice I w hw hL hR S i hS f Dr (4 * ((S.size:ℝ)+4)^2 * U)
    (4 * ((S.size:ℝ)+4)^2 * U * ∫ z, f z ∂w.free) hf hfn hDr hUo hVo hcap
    (fun P => P.outside w j 0 Φ) hFm hFb hcapOuter

private noncomputable def famFq {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (pa pb : O) (μ : Paper.ParisiMeasure)
    (T0 : Spine (Name O)) (e : Option Bool) (q : ℝ) (P : Spine (Name O)) : ℝ :=
  exteriorPhysicalWeight D clock ht G 0 e P *
    anchoredExteriorSlope (siteScalarBeta D) μ (keepPair (.inl pa) (.inl pb))
      (exteriorMarkerMask 0 e) (T0.cut 0) e.isSome P q

set_option maxHeartbeats 600000 in
private theorem famFq_meas {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (pa pb : O) (μ : Paper.ParisiMeasure)
    (T0 : Spine (Name O)) (e : Option Bool) (hβ : siteScalarBeta D ≠ 0) :
    SpineTestMeasurable (fun (q : ℝ) (P : Spine (Name O)) => famFq D clock ht G pa pb μ T0 e q P) := by
  intro Q
  have h1 := exteriorPhysicalWeight_measurable (E := ℝ) D clock ht G 0 e Q
  have h2 := anchoredExteriorSlope_measurable (siteScalarBeta D) hβ μ (keepPair (.inl pa) (.inl pb))
    (exteriorMarkerMask 0 e) (T0.cut 0) e.isSome Q
  unfold famFq
  exact h1.mul h2

private theorem stm_sub {I : Type} {f g : Spine I → ℝ}
    (hf : SpineTestMeasurable (fun _ : Unit => f)) (hg : SpineTestMeasurable (fun _ : Unit => g)) :
    SpineTestMeasurable (fun _ : Unit => fun Q => f Q - g Q) :=
  fun Q => (hf Q).sub (hg Q)

private theorem famFq_bdd {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (pa pb : O) (μ : Paper.ParisiMeasure)
    (T0 : Spine (Name O)) (e : Option Bool) (q : ℝ) (P : Spine (Name O)) {B₀ : ℝ} {R : ℕ → ℝ}
    (hB : (siteScalarBeta D)^2 ≤ B₀^2) (hR : JetCaps (siteScalarBeta D) R) (hR0 : ∀ j, 0 ≤ R j) :
    ‖famFq D clock ht G pa pb μ T0 e q P‖ ≤ ‖exteriorPhysicalWeight D clock ht G 0 e P‖ *
      (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare) := by
  unfold famFq
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (anchoredExteriorSlope_bdd hB hR hR0 μ _ _ _ _ P q) (norm_nonneg _)

private theorem famFq_lip {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (pa pb : O) (μ : Paper.ParisiMeasure)
    (T0 : Spine (Name O)) (e : Option Bool) (P : Spine (Name O)) {B₀ : ℝ} {R : ℕ → ℝ}
    (hβ : siteScalarBeta D ≠ 0) (hB : (siteScalarBeta D)^2 ≤ B₀^2) (hR : JetCaps (siteScalarBeta D) R)
    (hR0 : ∀ j, 0 ≤ R j) (q u : SKSharp.Heat.ClockLevel) (htq : T0.cut 0 ≤ q) (hqu : q ≤ u) :
    ‖famFq D clock ht G pa pb μ T0 e (u:ℝ) P - famFq D clock ht G pa pb μ T0 e (q:ℝ) P‖ ≤
      ‖exteriorPhysicalWeight D clock ht G 0 e P‖ * (exteriorCovarianceRate B₀ R * ((u:ℝ) - (q:ℝ))) := by
  unfold famFq
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (anchoredExteriorSlope_lip hβ hB hR hR0 μ _ _ _ _ P q u htq hqu) (norm_nonneg _)

private theorem charge_bound (p Δ K d Dr Bp R' : ℝ) (hp : |p| ≤ Bp * R')
    (hΔ : |Δ| ≤ |p| * (K * d)) (hd0 : 0 ≤ d) (hdD : d ≤ Dr) :
    |Δ| ≤ (Bp * |K| * Dr) * R' := by
  have hKD0 : 0 ≤ |K| * Dr := mul_nonneg (abs_nonneg K) (le_trans hd0 hdD)
  have hKD : K * d ≤ |K| * Dr :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) hd0).trans (mul_le_mul_of_nonneg_left hdD (abs_nonneg K))
  calc |Δ| ≤ |p| * (K * d) := hΔ
    _ ≤ |p| * (|K| * Dr) := mul_le_mul_of_nonneg_left hKD (abs_nonneg p)
    _ ≤ (Bp * R') * (|K| * Dr) := mul_le_mul_of_nonneg_right hp hKD0
    _ = (Bp * |K| * Dr) * R' := by ring

private theorem core_outside {O : Type} [Fintype O] (choice : SKSharp.Low.SecantChoiceStatement)
    (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (pa pb : O) (μ : Paper.ParisiMeasure)
    (T0 : Spine (Name O)) (hstrict : SKSharp.Heat.Placement.StrictAt 0 (T0.plug (.leaf 0)))
    (f : SKSharp.Heat.ClockLevel → ℝ) (Dr Bp B₀ Mp : ℝ) (R : ℕ → ℝ)
    (hs : D.s ∈ Icc (0:ℝ) 1)
    (hf : Integrable f (nativeScalarWeights μ D.s).free) (hfn : ∀ z, 0 ≤ f z)
    (hint : ∫ z, f z ∂(nativeScalarWeights μ D.s).free ≤ Dr) (hDr : 0 ≤ Dr) (hBp : 0 ≤ Bp)
    (hcap : SKSharp.Low.SecantCap T0 f Dr)
    (hch : ∀ (e : Option Bool) (T : Spine (Name O)), SKSharp.Low.SecantPlacements T0 T e →
      ∀ R' : ℝ, 0 ≤ R' → SKSharp.Low.SecantCap T f R' →
        |exteriorPhysicalWeight D clock ht G 0 e T| ≤ Bp * R')
    (hMp : ∀ (e : Option Bool) (P : Spine (Name O)), ‖exteriorPhysicalWeight D clock ht G 0 e P‖ ≤ Mp)
    (hMp0 : 0 ≤ Mp) (hR0 : ∀ j, 0 ≤ R j) (hJ : JetCaps (siteScalarBeta D) R)
    (hB : (siteScalarBeta D)^2 ≤ B₀^2) (hβne : siteScalarBeta D ≠ 0)
    (y : SKSharp.Heat.ClockLevel) (hcy : T0.cut 0 ≤ y) (hyD : (y:ℝ) - ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) ≤ Dr) :
    |scalarOffExteriorSlope D clock ht G pa pb 0 μ T0 (y:ℝ)
        - scalarOffExteriorSlope D clock ht G pa pb 0 μ T0 ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ)|
      ≤ (48 * ((T0.size:ℝ)+2)^2 * ((T0.size:ℝ)+4)^2 + 16 * ((T0.size:ℝ)+2)^2)
          * (Bp * |exteriorCovarianceRate B₀ R| * Dr) * Dr := by
  have : IsFiniteMeasure (nativeScalarWeights μ D.s).free :=
    inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  have hw : (nativeScalarWeights μ D.s).Bounded 1 1 := nativeScalarWeights_bounded μ D.s hs
  have hL : Measurable (nativeScalarWeights μ D.s).left := nativeScalarWeights_left_measurable μ D.s
  have hR : Measurable (nativeScalarWeights μ D.s).right := nativeScalarWeights_right_measurable μ D.s
  have hCap0 : 0 ≤ exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare :=
    (norm_nonneg _).trans (anchoredExteriorSlope_bdd hB hJ hR0 μ (keepPair (.inl pa) (.inl pb))
      (exteriorMarkerMask 0 none) (T0.cut 0) false T0 0)
  have hFb : ∀ (e : Option Bool) (q : ℝ) (Q : Spine (Name O)),
      |famFq D clock ht G pa pb μ T0 e q Q| ≤ Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare) := by
    intro e q Q
    rw [← Real.norm_eq_abs]
    exact (famFq_bdd D clock ht G pa pb μ T0 e q Q hB hJ hR0).trans
      (mul_le_mul_of_nonneg_right (hMp e Q) hCap0)
  have hKf0 : 0 ≤ Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare) :=
    mul_nonneg hMp0 hCap0
  have hFm : ∀ (e : Option Bool) (q : ℝ),
      SpineTestMeasurable (fun _ : Unit => famFq D clock ht G pa pb μ T0 e q) :=
    fun e q => (famFq_meas D clock ht G pa pb μ T0 e hβne).specialize q
  have hΔ : ∀ (e : Option Bool) (T : Spine (Name O)),
      ‖famFq D clock ht G pa pb μ T0 e (y:ℝ) T - famFq D clock ht G pa pb μ T0 e ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) T‖ ≤
        ‖exteriorPhysicalWeight D clock ht G 0 e T‖ *
          (exteriorCovarianceRate B₀ R * ((y:ℝ) - ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ))) :=
    fun e T => famFq_lip D clock ht G pa pb μ T0 e T hβne hB hJ hR0 (T0.cut 0) y le_rfl hcy
  have hcyR : (T0.cut 0 : ℝ) ≤ (y:ℝ) := hcy
  have hd0 : 0 ≤ (y:ℝ) - ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) := sub_nonneg.mpr hcyR
  have hΦc_gen : ∀ (e : Option Bool) (T : Spine (Name O)), SKSharp.Low.SecantPlacements T0 T e →
      ∀ R' : ℝ, 0 ≤ R' → SKSharp.Low.SecantCap T f R' →
      |famFq D clock ht G pa pb μ T0 e (y:ℝ) T - famFq D clock ht G pa pb μ T0 e ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) T|
        ≤ (Bp * |exteriorCovarianceRate B₀ R| * Dr) * R' := by
    intro e T hp R' hR' hcapT
    have h1 := hch e T hp R' hR' hcapT
    have h2 := hΔ e T
    simp only [Real.norm_eq_abs] at h2
    exact charge_bound _ _ _ _ Dr Bp R' h1 h2 hd0 hyD
  set w := nativeScalarWeights μ D.s with hwdef
  have hGq : ∀ q : ℝ, scalarOffExteriorSlope D clock ht G pa pb 0 μ T0 q =
      T0.outside w (mark 0 false) 0 (fun P => P.outside w (mark 0 true) 0
        (famFq D clock ht G pa pb μ T0 none q))
      + T0.outside w (mark 0 false) 0 (famFq D clock ht G pa pb μ T0 (some true) q)
      + T0.outside w (mark 0 true) 0 (famFq D clock ht G pa pb μ T0 (some false) q) :=
    fun q => rfl
  have hA := outside_nested_sub w hw hL hR T0 (mark 0 false) (mark 0 true)
    (famFq D clock ht G pa pb μ T0 none (y:ℝ))
    (famFq D clock ht G pa pb μ T0 none ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ))
    (hFm none _) (hFm none _) hKf0 (fun P => hFb none _ P) (fun P => hFb none _ P) hKf0
  have hBt := outside_sub_one w hw hL hR T0 (mark 0 false)
    (famFq D clock ht G pa pb μ T0 (some true) (y:ℝ))
    (famFq D clock ht G pa pb μ T0 (some true) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ))
    (hFm (some true) _) (hFm (some true) _) hKf0 (fun P => hFb (some true) _ P)
    (fun P => hFb (some true) _ P)
  have hCt := outside_sub_one w hw hL hR T0 (mark 0 true)
    (famFq D clock ht G pa pb μ T0 (some false) (y:ℝ))
    (famFq D clock ht G pa pb μ T0 (some false) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ))
    (hFm (some false) _) (hFm (some false) _) hKf0 (fun P => hFb (some false) _ P)
    (fun P => hFb (some false) _ P)
  have hI0 : 0 ≤ ∫ z, f z ∂w.free := integral_nonneg (fun z => hfn z)
  have hU0 : 0 ≤ Bp * |exteriorCovarianceRate B₀ R| * Dr :=
    mul_nonneg (mul_nonneg hBp (abs_nonneg _)) hDr
  have hAb := two_level_bound choice w hw hL hR T0 (mark 0 false) (mark 0 true) hstrict f Dr
    (Bp * |exteriorCovarianceRate B₀ R| * Dr) hf hfn hDr hU0 hcap
    (fun Q => famFq D clock ht G pa pb μ T0 none (y:ℝ) Q
      - famFq D clock ht G pa pb μ T0 none ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q)
    (stm_sub (hFm none _) (hFm none _))
    ⟨Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare) + Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare),
      fun Q => (abs_sub _ _).trans (add_le_add (hFb none _ Q) (hFb none _ Q))⟩
    (fun T hT T' hT' R' hR' hcapT' => hΦc_gen none T' ⟨T, hT, hT'⟩ R' hR' hcapT')
  have hBb1 := one_level_bound choice w hw hL hR T0 (mark 0 false) hstrict f Dr
    (Bp * |exteriorCovarianceRate B₀ R| * Dr) hf hfn hDr hU0 hcap
    (fun Q => famFq D clock ht G pa pb μ T0 (some true) (y:ℝ) Q
      - famFq D clock ht G pa pb μ T0 (some true) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q)
    (stm_sub (hFm (some true) _) (hFm (some true) _))
    ⟨Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare) + Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare),
      fun Q => (abs_sub _ _).trans (add_le_add (hFb (some true) _ Q) (hFb (some true) _ Q))⟩
    (fun T hT R' hR' hcapT => hΦc_gen (some true) T hT R' hR' hcapT)
  have hCb1 := one_level_bound choice w hw hL hR T0 (mark 0 true) hstrict f Dr
    (Bp * |exteriorCovarianceRate B₀ R| * Dr) hf hfn hDr hU0 hcap
    (fun Q => famFq D clock ht G pa pb μ T0 (some false) (y:ℝ) Q
      - famFq D clock ht G pa pb μ T0 (some false) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q)
    (stm_sub (hFm (some false) _) (hFm (some false) _))
    ⟨Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare) + Mp * (exteriorRateCap B₀ R + B₀^2 * jetPrice R hessianSquare),
      fun Q => (abs_sub _ _).trans (add_le_add (hFb (some false) _ Q) (hFb (some false) _ Q))⟩
    (fun T hT R' hR' hcapT => hΦc_gen (some false) T hT R' hR' hcapT)
  have hsplit : scalarOffExteriorSlope D clock ht G pa pb 0 μ T0 (y:ℝ)
      - scalarOffExteriorSlope D clock ht G pa pb 0 μ T0 ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) =
      T0.outside w (mark 0 false) 0 (fun P => P.outside w (mark 0 true) 0 (fun Q =>
          famFq D clock ht G pa pb μ T0 none (y:ℝ) Q
          - famFq D clock ht G pa pb μ T0 none ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q))
      + T0.outside w (mark 0 false) 0 (fun Q =>
          famFq D clock ht G pa pb μ T0 (some true) (y:ℝ) Q
          - famFq D clock ht G pa pb μ T0 (some true) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q)
      + T0.outside w (mark 0 true) 0 (fun Q =>
          famFq D clock ht G pa pb μ T0 (some false) (y:ℝ) Q
          - famFq D clock ht G pa pb μ T0 (some false) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q) := by
    rw [hGq, hGq]
    linarith [hA, hBt, hCt]
  rw [hsplit]
  have hI_le : ∫ z, f z ∂w.free ≤ Dr := hint
  set I := ∫ z, f z ∂w.free with hIdef
  set U := Bp * |exteriorCovarianceRate B₀ R| * Dr with hUdef
  set a := (T0.size : ℝ) with hadef
  have e1 : 4 * (a+4)^2 * U * (Dr + I) + 4 * (a+4)^2 * U * I ≤ 4 * (a+4)^2 * U * (3 * Dr) := by
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * (a+4)^2) hU0) (sub_nonneg.mpr hI_le)]
  have e2 : U * (Dr + I) + 0 ≤ U * (2 * Dr) := by
    nlinarith [mul_nonneg hU0 (sub_nonneg.mpr hI_le)]
  have b1 := hAb
  have b2 := hBb1
  have b3 := hCb1
  have k1 : |T0.outside w (mark 0 false) 0 (fun P => P.outside w (mark 0 true) 0 (fun Q =>
          famFq D clock ht G pa pb μ T0 none (y:ℝ) Q
          - famFq D clock ht G pa pb μ T0 none ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q))|
      ≤ 48 * (a+2)^2 * (a+4)^2 * U * Dr := by
    calc _ ≤ 4 * (a+2)^2 * (4 * (a+4)^2 * U * (Dr + I) + 4 * (a+4)^2 * U * I) := b1
      _ ≤ 4 * (a+2)^2 * (4 * (a+4)^2 * U * (3 * Dr)) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = 48 * (a+2)^2 * (a+4)^2 * U * Dr := by ring
  have k2 : |T0.outside w (mark 0 false) 0 (fun Q =>
          famFq D clock ht G pa pb μ T0 (some true) (y:ℝ) Q
          - famFq D clock ht G pa pb μ T0 (some true) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q)|
      ≤ 8 * (a+2)^2 * U * Dr := by
    calc _ ≤ 4 * (a+2)^2 * (U * (Dr + I) + 0) := b2
      _ ≤ 4 * (a+2)^2 * (U * (2 * Dr)) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 8 * (a+2)^2 * U * Dr := by ring
  have k3 : |T0.outside w (mark 0 true) 0 (fun Q =>
          famFq D clock ht G pa pb μ T0 (some false) (y:ℝ) Q
          - famFq D clock ht G pa pb μ T0 (some false) ((T0.cut 0 : SKSharp.Heat.ClockLevel):ℝ) Q)|
      ≤ 8 * (a+2)^2 * U * Dr := by
    calc _ ≤ 4 * (a+2)^2 * (U * (Dr + I) + 0) := b3
      _ ≤ 4 * (a+2)^2 * (U * (2 * Dr)) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 8 * (a+2)^2 * U * Dr := by ring
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ 48 * (a+2)^2 * (a+4)^2 * U * Dr + 8 * (a+2)^2 * U * Dr + 8 * (a+2)^2 * U * Dr := by
        linarith [k1, k2, k3]
    _ = (48 * (a+2)^2 * (a+4)^2 + 16 * (a+2)^2) * U * Dr := by ring

public theorem SecantOutside : SKSharp.Low.SecantOutsideStatement := by
  intro choice P D B
  have hβ1 : (0:ℝ) < P.β := by linarith [P.hβ]
  obtain ⟨R, hR0, hRJ⟩ := windowJetCaps P.β hβ1
  obtain ⟨C, hC⟩ := const_bound ((P.β^2/2) * |exteriorCovarianceRate P.β R|)
    (mul_nonneg (by positivity) (abs_nonneg _)) B D
  refine ⟨C, fun X s x hd hch => ?_⟩
  intro y hy
  have hsz : (X.secSpine s x).size = 3*(s.length+1) := hd.size
  have ha : (((X.secSpine s x).size : ℕ) : ℝ) = 3*((s.length:ℝ)+1) := by
    rw [hsz]; push_cast; ring
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  have hn2 : (2:ℝ) ≤ (X.D.N:ℝ) := by rw [X.hN]; exact_mod_cast X.hn
  have hNpos : (0:ℝ) < (X.D.N:ℝ) := by linarith
  have hβD : X.D.β = P.β := X.hβ
  have hρ0 : 0 < X.D.ρ := X.ht.1
  have hρ1 : X.D.ρ < 1 := X.ht.2
  have hspeed : scalarSpeed X.D = X.D.β^2 * (1 - (1 - X.D.ρ)/(X.D.N:ℝ)) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime
    field_simp
    ring
  have hq0 : 0 ≤ (1 - X.D.ρ)/(X.D.N:ℝ) := div_nonneg (by linarith) hNpos.le
  have hq1 : (1 - X.D.ρ)/(X.D.N:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hNpos]; linarith
  have hspeed1 : P.β^2/2 ≤ scalarSpeed X.D := by
    rw [hspeed, hβD]; nlinarith [mul_nonneg (sq_nonneg P.β) (sub_nonneg.mpr hq1)]
  have hspeed2 : scalarSpeed X.D ≤ P.β^2 := by
    rw [hspeed, hβD]; nlinarith [mul_nonneg (sq_nonneg P.β) hq0]
  have hPβ2 : 0 < P.β^2 := by positivity
  have hsp_pos : 0 < scalarSpeed X.D := by linarith
  have hβsq : (siteScalarBeta X.D)^2 = scalarSpeed X.D := by
    unfold siteScalarBeta; exact Real.sq_sqrt hsp_pos.le
  have hβpos : 0 < siteScalarBeta X.D := by
    unfold siteScalarBeta; exact Real.sqrt_pos.mpr hsp_pos
  have hwin : (siteScalarBeta X.D)^2 ∈ Icc (P.β^2/2) (P.β^2) := by
    rw [hβsq]; exact ⟨hspeed1, hspeed2⟩
  have hJ := hRJ (siteScalarBeta X.D) hβpos hwin
  have hβne : siteScalarBeta X.D ≠ 0 := hβpos.ne'
  have hB2 : (siteScalarBeta X.D)^2 ≤ P.β^2 := hwin.2
  have hinc0 : 0 ≤ incidentVariance X.D := by
    unfold incidentVariance oldTime
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) hNpos.le
  have hinc1 : incidentVariance X.D ≤ P.β^2 := by
    unfold incidentVariance oldTime
    rw [div_le_iff₀ hNpos, hβD]
    have h2 : 0 ≤ 1 + X.D.ρ * ((X.D.N:ℝ) - 1) := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg P.β) h2]
  have hinc : |incidentVariance X.D / 2| ≤ P.β^2/2 := by
    rw [abs_of_nonneg (div_nonneg hinc0 (by norm_num))]
    linarith
  obtain ⟨Mp, hMp0, hMp⟩ := exteriorPhysicalWeight_bdd X.D X.hc X.ht.1 (X.test (SKSharp.Low.row s) x) 0
  have hs : X.D.s ∈ Icc (0:ℝ) 1 := ⟨X.D.floorRange.1.le, X.D.floorRange.2.trans (by norm_num)⟩
  have hsig : ∀ z, 0 ≤ X.secSigma z := fun z => Real.sqrt_nonneg _
  have hint : ∫ z, X.secSigma z ∂(nativeScalarWeights (imageProfile X.D) X.D.s).free
      ≤ Sides.price s.length D * X.r := by
    have hEq : ∫ z, X.secSigma z ∂(nativeScalarWeights (imageProfile X.D) X.D.s).free
        = ∫ z, |X.secSigma z| ∂(nativeScalarWeights (imageProfile X.D) X.D.s).free :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => (abs_of_nonneg (hsig z)).symm)
    rw [hEq]
    exact hd.fresh.2
  have hDr : 0 ≤ Sides.price s.length D * X.r := mul_nonneg (Sides.price_pos _ _).le hr.le
  have hy0 : (0:ℝ) ≤ y := le_trans ((X.secSpine s x).cut 0).2.1 hy.1.le
  have hy1 : y ≤ 1 := (hy.2.trans hd.top).le
  have key := core_outside choice X.D X.hc X.ht.1 (X.test (SKSharp.Low.row s) x) (none,false) (none,true)
    (imageProfile X.D) (X.secSpine s x) hd.strict X.secSigma (Sides.price s.length D * X.r)
    (Sides.price s.length B) P.β Mp R hs hd.fresh.1 hsig hint hDr (Sides.price_pos _ _).le hd.old
    (fun e T hp R' hR' hcapT => hch.earlier e T hp R' hR' hcapT)
    hMp hMp0 hR0 hJ hB2 hβne (⟨y, hy0, hy1⟩ : SKSharp.Heat.ClockLevel)
    (by
      show (X.secCut s x : ℝ) ≤ (y:ℝ)
      exact hy.1.le)
    (by
      have h1 : (X.secPos s x true : ℝ) - ((X.secSpine s x).cut 0 : ℝ) ≤ Sides.price s.length D * X.r :=
        hd.span
      have h2 : y < (X.secPos s x true : ℝ) := hy.2
      show (y:ℝ) - ((X.secSpine s x).cut 0 : ℝ) ≤ _
      linarith)
  have hsec : X.secOutside s x y - X.secOutside s x ((X.secCut s x : ℝ))
      = incidentVariance X.D / 2 * (scalarOffExteriorSlope X.D X.hc X.ht.1 (X.test (SKSharp.Low.row s) x)
          (none,false) (none,true) 0 (imageProfile X.D) (X.secSpine s x) (y:ℝ)
        - scalarOffExteriorSlope X.D X.hc X.ht.1 (X.test (SKSharp.Low.row s) x) (none,false) (none,true) 0
          (imageProfile X.D) (X.secSpine s x) ((X.secSpine s x).cut 0 : ℝ)) := by
    unfold SKSharp.Low.Sample.secOutside SKSharp.Low.Sample.secCut
    ring
  rw [hsec, abs_mul]
  refine le_trans (mul_le_mul hinc key (abs_nonneg _) (by positivity)) ?_
  rw [ha]
  have hC' := mul_le_mul_of_nonneg_right (hC s.length) (sq_nonneg X.r)
  calc _ = ((P.β^2/2) * |exteriorCovarianceRate P.β R|) * (48 * ((3*((s.length:ℝ)+1)+2) * (3*((s.length:ℝ)+1)+2))
          * ((3*((s.length:ℝ)+1)+4) * (3*((s.length:ℝ)+1)+4))
          + 16 * ((3*((s.length:ℝ)+1)+2) * (3*((s.length:ℝ)+1)+2)))
          * Sides.price s.length B * Sides.price s.length D * Sides.price s.length D * X.r^2 := by ring
    _ ≤ Sides.price s.length C * X.r^2 := hC'

end SKSharp.Lower.Proofs
