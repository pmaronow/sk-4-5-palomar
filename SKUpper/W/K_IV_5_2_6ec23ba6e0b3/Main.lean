module
public import SKUpper.Statements.IV.CurvatureCutsParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

namespace CurvatureLegProof

lemma proj_val (p : ℝ) (h : p ∈ Icc (0:ℝ) 1) :
    ((projIcc (0:ℝ) 1 (by norm_num) p : Level) : ℝ) = p := by
  rw [projIcc_of_mem (by norm_num) h]

lemma proj_mem_Icc (a u : Level) {p : ℝ} (hp : p ∈ Icc (a:ℝ) (u:ℝ)) :
    projIcc (0:ℝ) 1 (by norm_num) p ∈ Icc a u := by
  have h01 : p ∈ Icc (0:ℝ) 1 := ⟨le_trans a.2.1 hp.1, le_trans hp.2 u.2.2⟩
  exact ⟨Subtype.coe_le_coe.mp (by rw [proj_val p h01]; exact hp.1),
    Subtype.coe_le_coe.mp (by rw [proj_val p h01]; exact hp.2)⟩

lemma curv_cont_proj (D : Trial) (S : Set Level) (hκ : ContinuousOn (rightCurvature D) S)
    {x y : ℝ} (hS : ∀ p ∈ uIcc x y, projIcc (0:ℝ) 1 (by norm_num) p ∈ S) :
    ContinuousOn (fun p : ℝ => rightCurvature D (projIcc (0:ℝ) 1 (by norm_num) p)) (uIcc x y) :=
  hκ.comp continuous_projIcc.continuousOn hS

lemma pair_lower (D : Trial) (I cell : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    (hsign : ∀ p ∈ cell, 3*b/4 ≤ rightCurvature D p) {a u : Level}
    (ha : a ∈ cell) (hu : u ∈ cell) (hau : a ≤ u) :
    3*b/4*((u:ℝ)-(a:ℝ)) ≤ imageMultiplier D u - imageMultiplier D a := by
  have hcl : cell ⊆ closure I := hsub.trans subset_closure
  have hau' : (a:ℝ) ≤ (u:ℝ) := Subtype.coe_le_coe.mpr hau
  have hS : ∀ p ∈ uIcc (a:ℝ) (u:ℝ), projIcc (0:ℝ) 1 (by norm_num) p ∈ closure I := by
    intro p hp
    rw [uIcc_of_le hau'] at hp
    exact hcl (hint a ha u hu (proj_mem_Icc a u hp))
  have hcont := curv_cont_proj D (closure I) hNear.2.2.2.1 hS
  have hid := (hNear.2.2.2.2.2.2 a (hcl ha) u (hcl hu) hau).1
  rw [hid]
  have hle : ∫ _p in (a:ℝ)..(u:ℝ), (3*b/4) ≤
      ∫ p in (a:ℝ)..(u:ℝ), rightCurvature D (projIcc (0:ℝ) 1 (by norm_num) p) := by
    apply intervalIntegral.integral_mono_on hau' (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable)
    intro p hp
    exact hsign _ (hint a ha u hu (proj_mem_Icc a u hp))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  nlinarith [hle]

lemma pair_upper (D : Trial) (I cell : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    (hsign : ∀ p ∈ cell, rightCurvature D p ≤ -(3*b/4)) {a u : Level}
    (ha : a ∈ cell) (hu : u ∈ cell) (hau : a ≤ u) :
    imageMultiplier D u - imageMultiplier D a ≤ -(3*b/4)*((u:ℝ)-(a:ℝ)) := by
  have hcl : cell ⊆ closure I := hsub.trans subset_closure
  have hau' : (a:ℝ) ≤ (u:ℝ) := Subtype.coe_le_coe.mpr hau
  have hS : ∀ p ∈ uIcc (a:ℝ) (u:ℝ), projIcc (0:ℝ) 1 (by norm_num) p ∈ closure I := by
    intro p hp
    rw [uIcc_of_le hau'] at hp
    exact hcl (hint a ha u hu (proj_mem_Icc a u hp))
  have hcont := curv_cont_proj D (closure I) hNear.2.2.2.1 hS
  have hid := (hNear.2.2.2.2.2.2 a (hcl ha) u (hcl hu) hau).1
  rw [hid]
  have hle : ∫ p in (a:ℝ)..(u:ℝ), rightCurvature D (projIcc (0:ℝ) 1 (by norm_num) p) ≤
      ∫ _p in (a:ℝ)..(u:ℝ), (-(3*b/4)) := by
    apply intervalIntegral.integral_mono_on hau' (hcont.intervalIntegrable)
      (continuous_const.intervalIntegrable _ _)
    intro p hp
    exact hsign _ (hint a ha u hu (proj_mem_Icc a u hp))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  nlinarith [hle]

lemma m_cont (D : Trial) (I cell : Set Level) (C v : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    {a u : Level} (ha : a ∈ cell) (hu : u ∈ cell) (hau : a ≤ u) :
    ContinuousOn (fun p : ℝ => imageMultiplier D p) (Icc (a:ℝ) (u:ℝ)) := by
  have hcl : cell ⊆ closure I := hsub.trans subset_closure
  have hau' : (a:ℝ) ≤ (u:ℝ) := Subtype.coe_le_coe.mpr hau
  have hS : ∀ p ∈ uIcc (a:ℝ) (u:ℝ), projIcc (0:ℝ) 1 (by norm_num) p ∈ closure I := by
    intro p hp
    rw [uIcc_of_le hau'] at hp
    exact hcl (hint a ha u hu (proj_mem_Icc a u hp))
  have hcont := curv_cont_proj D (closure I) hNear.2.2.2.1 hS
  have hint' : IntegrableOn (fun p : ℝ => rightCurvature D (projIcc (0:ℝ) 1 (by norm_num) p))
      (uIcc (a:ℝ) (u:ℝ)) := hcont.integrableOn_compact isCompact_uIcc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint'
  have hc2 : ContinuousOn (fun p : ℝ => imageMultiplier D (a:ℝ) +
      ∫ t in (a:ℝ)..p, rightCurvature D (projIcc (0:ℝ) 1 (by norm_num) t)) (uIcc (a:ℝ) (u:ℝ)) :=
    continuousOn_const.add hprim
  rw [uIcc_of_le hau'] at hc2
  refine hc2.congr ?_
  intro p hp
  have hp01 : p ∈ Icc (0:ℝ) 1 := ⟨le_trans a.2.1 hp.1, le_trans hp.2 u.2.2⟩
  have hq := proj_mem_Icc a u hp
  have hid := (hNear.2.2.2.2.2.2 a (hcl ha) _ (hcl (hint a ha u hu hq)) hq.1).1
  rw [proj_val p hp01] at hid
  dsimp only
  linarith [hid]

lemma disp_le (D : Trial) (I cell : Set Level) (C v : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    {a u : Level} (ha : a ∈ cell) (hu : u ∈ cell) (hau : a ≤ u)
    (g : ℝ → ℝ) (hgc : ContinuousOn g (uIcc (a:ℝ) (u:ℝ)))
    (hfg : ∀ p ∈ Icc (a:ℝ) (u:ℝ), imageMultiplier D p - 1 ≤ g p) :
    scalarDisplacement D u - scalarDisplacement D a ≤ ∫ p in (a:ℝ)..(u:ℝ), g p := by
  have hcl : cell ⊆ closure I := hsub.trans subset_closure
  have hau' : (a:ℝ) ≤ (u:ℝ) := Subtype.coe_le_coe.mpr hau
  have hid := (hNear.2.2.2.2.2.2 a (hcl ha) u (hcl hu) hau).2
  rw [hid]
  have hfc : ContinuousOn (fun p : ℝ => imageMultiplier D p - 1) (uIcc (a:ℝ) (u:ℝ)) := by
    rw [uIcc_of_le hau']
    exact (m_cont D I cell C v hNear hint hsub ha hu hau).sub continuousOn_const
  exact intervalIntegral.integral_mono_on hau' hfc.intervalIntegrable hgc.intervalIntegrable hfg

lemma disp_ge (D : Trial) (I cell : Set Level) (C v : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    {a u : Level} (ha : a ∈ cell) (hu : u ∈ cell) (hau : a ≤ u)
    (g : ℝ → ℝ) (hgc : ContinuousOn g (uIcc (a:ℝ) (u:ℝ)))
    (hgf : ∀ p ∈ Icc (a:ℝ) (u:ℝ), g p ≤ imageMultiplier D p - 1) :
    ∫ p in (a:ℝ)..(u:ℝ), g p ≤ scalarDisplacement D u - scalarDisplacement D a := by
  have hcl : cell ⊆ closure I := hsub.trans subset_closure
  have hau' : (a:ℝ) ≤ (u:ℝ) := Subtype.coe_le_coe.mpr hau
  have hid := (hNear.2.2.2.2.2.2 a (hcl ha) u (hcl hu) hau).2
  rw [hid]
  have hfc : ContinuousOn (fun p : ℝ => imageMultiplier D p - 1) (uIcc (a:ℝ) (u:ℝ)) := by
    rw [uIcc_of_le hau']
    exact (m_cont D I cell C v hNear hint hsub ha hu hau).sub continuousOn_const
  exact intervalIntegral.integral_mono_on hau' hgc.intervalIntegrable hfc.intervalIntegrable hgf

lemma int_lin_right (a u c : ℝ) :
    ∫ p in a..u, c*(u-p) = c*(u-a)^2/2 := by
  have hi : IntervalIntegrable (fun p : ℝ => p) volume a u := continuous_id.intervalIntegrable a u
  have hj : IntervalIntegrable (fun _ : ℝ => u) volume a u :=
    continuous_const.intervalIntegrable a u
  have h1 : ∫ p in a..u, (u - p) = (u-a)^2/2 := by
    rw [intervalIntegral.integral_sub hj hi, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [intervalIntegral.integral_const_mul, h1]; ring

lemma int_lin_left (a u c : ℝ) :
    ∫ p in a..u, c*(p-a) = c*(u-a)^2/2 := by
  have hi : IntervalIntegrable (fun p : ℝ => p) volume a u := continuous_id.intervalIntegrable a u
  have hj : IntervalIntegrable (fun _ : ℝ => a) volume a u :=
    continuous_const.intervalIntegrable a u
  have h1 : ∫ p in a..u, (p - a) = (u-a)^2/2 := by
    rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [intervalIntegral.integral_const_mul, h1]; ring

lemma interval_measurable (S : Set Level) (h : IsIntervalPart S) : MeasurableSet S := by
  have hT : (Subtype.val '' S : Set ℝ).OrdConnected := by
    refine ⟨fun x hx y hy c hc => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    let r : Level := ⟨c, ⟨le_trans p.2.1 hc.1, le_trans hc.2 q.2.2⟩⟩
    have hr : r ∈ Icc p q := ⟨Subtype.coe_le_coe.mp hc.1, Subtype.coe_le_coe.mp hc.2⟩
    exact ⟨r, h p hp q hq hr, rfl⟩
  have hS : S = Subtype.val ⁻¹' (Subtype.val '' S) :=
    (Subtype.val_injective.preimage_image S).symm
  rw [hS]
  exact measurable_subtype_coe hT.measurableSet

lemma pt_plus (D : Trial) (I cell : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    (hsign : ∀ p ∈ cell, 3*b/4 ≤ rightCurvature D p) {x y : Level}
    (hx : x ∈ cell) (hy : y ∈ cell) (hxy : x ≤ y) {p : ℝ} (hp : p ∈ Icc (x:ℝ) (y:ℝ)) :
    3*b/4*((y:ℝ)-p) ≤ imageMultiplier D (y:ℝ) - imageMultiplier D p ∧
      3*b/4*(p-(x:ℝ)) ≤ imageMultiplier D p - imageMultiplier D (x:ℝ) := by
  have hp01 : p ∈ Icc (0:ℝ) 1 := ⟨le_trans x.2.1 hp.1, le_trans hp.2 y.2.2⟩
  have hq := proj_mem_Icc x y hp
  have hqc := hint x hx y hy hq
  constructor
  · have h := pair_lower D I cell C v b hNear hint hsub hsign hqc hy hq.2
    rw [proj_val p hp01] at h
    exact h
  · have h := pair_lower D I cell C v b hNear hint hsub hsign hx hqc hq.1
    rw [proj_val p hp01] at h
    exact h

lemma pt_minus (D : Trial) (I cell : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    (hsign : ∀ p ∈ cell, rightCurvature D p ≤ -(3*b/4)) {x y : Level}
    (hx : x ∈ cell) (hy : y ∈ cell) (hxy : x ≤ y) {p : ℝ} (hp : p ∈ Icc (x:ℝ) (y:ℝ)) :
    imageMultiplier D (y:ℝ) - imageMultiplier D p ≤ -(3*b/4)*((y:ℝ)-p) ∧
      imageMultiplier D p - imageMultiplier D (x:ℝ) ≤ -(3*b/4)*(p-(x:ℝ)) := by
  have hp01 : p ∈ Icc (0:ℝ) 1 := ⟨le_trans x.2.1 hp.1, le_trans hp.2 y.2.2⟩
  have hq := proj_mem_Icc x y hp
  have hqc := hint x hx y hy hq
  constructor
  · have h := pair_upper D I cell C v b hNear hint hsub hsign hqc hy hq.2
    rw [proj_val p hp01] at h
    exact h
  · have h := pair_upper D I cell C v b hNear hint hsub hsign hx hqc hq.1
    rw [proj_val p hp01] at h
    exact h

lemma leg_of_bounds (D : Trial) (cell : Set Level) (b : ℝ) (hb : 0 < b)
    (hLint : IsIntervalPart (cell ∩ {p | imageMultiplier D (p:ℝ) - 1 < 0}))
    (hRint : IsIntervalPart (cell ∩ {p | 0 ≤ imageMultiplier D (p:ℝ) - 1}))
    (hLb : ∀ x ∈ cell ∩ {p | imageMultiplier D (p:ℝ) - 1 < 0},
      ∀ y ∈ cell ∩ {p | imageMultiplier D (p:ℝ) - 1 < 0}, x ≤ y →
        scalarDisplacement D y - scalarDisplacement D x ≤ -(3*b/8)*((y:ℝ)-(x:ℝ))^2)
    (hRb : ∀ x ∈ cell ∩ {p | 0 ≤ imageMultiplier D (p:ℝ) - 1},
      ∀ y ∈ cell ∩ {p | 0 ≤ imageMultiplier D (p:ℝ) - 1}, x ≤ y →
        3*b/8*((y:ℝ)-(x:ℝ))^2 ≤ scalarDisplacement D y - scalarDisplacement D x) :
    CurvatureLegOn D cell b := by
  have hL : variationLeg D cell false = cell ∩ {p | imageMultiplier D (p:ℝ) - 1 < 0} := by
    ext p; simp [variationLeg]
  have hR : variationLeg D cell true = cell ∩ {p | 0 ≤ imageMultiplier D (p:ℝ) - 1} := by
    ext p; simp [variationLeg]
  dsimp only [CurvatureLegOn]
  rw [hL, hR]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      by_cases h : imageMultiplier D (p:ℝ) - 1 < 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, not_lt.mp h⟩
  · refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have h1 : imageMultiplier D (p:ℝ) - 1 < 0 := hp.2
    have h2 : 0 ≤ imageMultiplier D (p:ℝ) - 1 := hq.2
    linarith
  · intro L' hL'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL'
    rcases hL' with rfl | rfl
    · refine ⟨interval_measurable _ hLint, hLint, ?_⟩
      intro x hx y hy hxy
      have h1 := hLb x hx y hy hxy
      have h2 := neg_le_abs (scalarDisplacement D y - scalarDisplacement D x)
      nlinarith [sq_nonneg ((y:ℝ)-(x:ℝ))]
    · refine ⟨interval_measurable _ hRint, hRint, ?_⟩
      intro x hx y hy hxy
      have h1 := hRb x hx y hy hxy
      have h2 := le_abs_self (scalarDisplacement D y - scalarDisplacement D x)
      nlinarith [sq_nonneg ((y:ℝ)-(x:ℝ))]
  · intro x hx y hy hxy
    have h1 := hLb x hx y hy hxy
    nlinarith [sq_nonneg ((y:ℝ)-(x:ℝ))]
  · intro x hx y hy hxy
    have h1 := hRb x hx y hy hxy
    nlinarith [sq_nonneg ((y:ℝ)-(x:ℝ))]

lemma leg_plus (D : Trial) (I cell : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    (hb : 0 < b) (hsign : ∀ p ∈ cell, 3*b/4 ≤ rightCurvature D p) :
    CurvatureLegOn D cell b := by
  have hLint : IsIntervalPart (cell ∩ {p | imageMultiplier D (p:ℝ) - 1 < 0}) := by
    intro x hx y hy r hr
    have hrc : r ∈ cell := hint x hx.1 y hy.1 hr
    refine ⟨hrc, ?_⟩
    have h := (pt_plus D I cell C v b hNear hint hsub hsign hrc hy.1 hr.2
      (p := (r:ℝ)) ⟨le_refl _, Subtype.coe_le_coe.mpr hr.2⟩).1
    have hyv : imageMultiplier D (y:ℝ) - 1 < 0 := hy.2
    have hnn : 0 ≤ (y:ℝ) - (r:ℝ) := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hr.2)
    show imageMultiplier D (r:ℝ) - 1 < 0
    nlinarith
  have hRint : IsIntervalPart (cell ∩ {p | 0 ≤ imageMultiplier D (p:ℝ) - 1}) := by
    intro x hx y hy r hr
    have hrc : r ∈ cell := hint x hx.1 y hy.1 hr
    refine ⟨hrc, ?_⟩
    have h := (pt_plus D I cell C v b hNear hint hsub hsign hx.1 hrc hr.1
      (p := (r:ℝ)) ⟨Subtype.coe_le_coe.mpr hr.1, le_refl _⟩).2
    have hxv : 0 ≤ imageMultiplier D (x:ℝ) - 1 := hx.2
    have hnn : 0 ≤ (r:ℝ) - (x:ℝ) := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hr.1)
    show 0 ≤ imageMultiplier D (r:ℝ) - 1
    nlinarith
  refine leg_of_bounds D cell b hb hLint hRint ?_ ?_
  · intro x hx y hy hxy
    have hdisp := disp_le D I cell C v hNear hint hsub hx.1 hy.1 hxy
      (fun p => -(3*b/4)*((y:ℝ)-p)) (Continuous.continuousOn (by fun_prop)) ?_
    · rw [int_lin_right (x:ℝ) (y:ℝ) (-(3*b/4))] at hdisp
      have e : -(3*b/4)*((y:ℝ)-(x:ℝ))^2/2 = -(3*b/8)*((y:ℝ)-(x:ℝ))^2 := by ring
      rw [e] at hdisp
      exact hdisp
    · intro p hp
      have h := (pt_plus D I cell C v b hNear hint hsub hsign hx.1 hy.1 hxy hp).1
      have hyv : imageMultiplier D (y:ℝ) - 1 < 0 := hy.2
      show imageMultiplier D p - 1 ≤ -(3*b/4)*((y:ℝ)-p)
      nlinarith
  · intro x hx y hy hxy
    have hdisp := disp_ge D I cell C v hNear hint hsub hx.1 hy.1 hxy
      (fun p => 3*b/4*(p-(x:ℝ))) (Continuous.continuousOn (by fun_prop)) ?_
    · rw [int_lin_left (x:ℝ) (y:ℝ) (3*b/4)] at hdisp
      have e : 3*b/4*((y:ℝ)-(x:ℝ))^2/2 = 3*b/8*((y:ℝ)-(x:ℝ))^2 := by ring
      rw [e] at hdisp
      exact hdisp
    · intro p hp
      have h := (pt_plus D I cell C v b hNear hint hsub hsign hx.1 hy.1 hxy hp).2
      have hxv : 0 ≤ imageMultiplier D (x:ℝ) - 1 := hx.2
      show 3*b/4*(p-(x:ℝ)) ≤ imageMultiplier D p - 1
      nlinarith

lemma leg_minus (D : Trial) (I cell : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hint : IsIntervalPart cell) (hsub : cell ⊆ I)
    (hb : 0 < b) (hsign : ∀ p ∈ cell, rightCurvature D p ≤ -(3*b/4)) :
    CurvatureLegOn D cell b := by
  have hLint : IsIntervalPart (cell ∩ {p | imageMultiplier D (p:ℝ) - 1 < 0}) := by
    intro x hx y hy r hr
    have hrc : r ∈ cell := hint x hx.1 y hy.1 hr
    refine ⟨hrc, ?_⟩
    have h := (pt_minus D I cell C v b hNear hint hsub hsign hx.1 hrc hr.1
      (p := (r:ℝ)) ⟨Subtype.coe_le_coe.mpr hr.1, le_refl _⟩).2
    have hxv : imageMultiplier D (x:ℝ) - 1 < 0 := hx.2
    have hnn : 0 ≤ (r:ℝ) - (x:ℝ) := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hr.1)
    show imageMultiplier D (r:ℝ) - 1 < 0
    nlinarith
  have hRint : IsIntervalPart (cell ∩ {p | 0 ≤ imageMultiplier D (p:ℝ) - 1}) := by
    intro x hx y hy r hr
    have hrc : r ∈ cell := hint x hx.1 y hy.1 hr
    refine ⟨hrc, ?_⟩
    have h := (pt_minus D I cell C v b hNear hint hsub hsign hrc hy.1 hr.2
      (p := (r:ℝ)) ⟨le_refl _, Subtype.coe_le_coe.mpr hr.2⟩).1
    have hyv : 0 ≤ imageMultiplier D (y:ℝ) - 1 := hy.2
    have hnn : 0 ≤ (y:ℝ) - (r:ℝ) := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hr.2)
    show 0 ≤ imageMultiplier D (r:ℝ) - 1
    nlinarith
  refine leg_of_bounds D cell b hb hLint hRint ?_ ?_
  · intro x hx y hy hxy
    have hdisp := disp_le D I cell C v hNear hint hsub hx.1 hy.1 hxy
      (fun p => -(3*b/4)*(p-(x:ℝ))) (Continuous.continuousOn (by fun_prop)) ?_
    · rw [int_lin_left (x:ℝ) (y:ℝ) (-(3*b/4))] at hdisp
      have e : -(3*b/4)*((y:ℝ)-(x:ℝ))^2/2 = -(3*b/8)*((y:ℝ)-(x:ℝ))^2 := by ring
      rw [e] at hdisp
      exact hdisp
    · intro p hp
      have h := (pt_minus D I cell C v b hNear hint hsub hsign hx.1 hy.1 hxy hp).2
      have hxv : imageMultiplier D (x:ℝ) - 1 < 0 := hx.2
      show imageMultiplier D p - 1 ≤ -(3*b/4)*(p-(x:ℝ))
      nlinarith
  · intro x hx y hy hxy
    have hdisp := disp_ge D I cell C v hNear hint hsub hx.1 hy.1 hxy
      (fun p => 3*b/4*((y:ℝ)-p)) (Continuous.continuousOn (by fun_prop)) ?_
    · rw [int_lin_right (x:ℝ) (y:ℝ) (3*b/4)] at hdisp
      have e : 3*b/4*((y:ℝ)-(x:ℝ))^2/2 = 3*b/8*((y:ℝ)-(x:ℝ))^2 := by ring
      rw [e] at hdisp
      exact hdisp
    · intro p hp
      have h := (pt_minus D I cell C v b hNear hint hsub hsign hx.1 hy.1 hxy hp).1
      have hyv : 0 ≤ imageMultiplier D (y:ℝ) - 1 := hy.2
      show 3*b/4*((y:ℝ)-p) ≤ imageMultiplier D p - 1
      nlinarith

lemma cell_var_bound (D : Trial) (I : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (A : VariationMesh)
    (hA : VariationMeshOn D I b A) (j : ℕ) {p y : Level}
    (hp : p ∈ variationCell D I b j) (hy : y ∈ variationCell D I b j) :
    |rightCurvature D p - rightCurvature D y| ≤ b/4 := by
  have hj : j ∈ A.indices := (hA.1 j).mpr ⟨p, hp⟩
  have hsub : variationCell D I b j ⊆ closure I := fun z hz => subset_closure hz.1
  have hfin : eVariationOn (rightCurvature D) (variationCell D I b j) ≠ ⊤ :=
    ne_top_of_le_ne_top hNear.2.2.2.2.1.ne (eVariationOn.mono _ hsub)
  have h1 := eVariationOn.edist_le (rightCurvature D) hp hy
  have h2 := ENNReal.toReal_mono hfin h1
  have h4 : |rightCurvature D p - rightCurvature D y| =
      (edist (rightCurvature D p) (rightCurvature D y)).toReal := by
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
  rw [h4]
  exact h2.trans ((hA.2.1 j hj).2.2)

lemma hit_cell (D : Trial) (I : Set Level) (C v b : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (hb : 0 < b) (j : ℕ)
    (hint : IsIntervalPart (variationCell D I b j))
    (hbound : ∀ p ∈ variationCell D I b j, ∀ y ∈ variationCell D I b j,
      |rightCurvature D p - rightCurvature D y| ≤ b/4)
    (hhit : variationCellHits D I b j) :
    ((∀ p ∈ variationCell D I b j, 3*b/4 ≤ rightCurvature D p) ∨
      (∀ p ∈ variationCell D I b j, rightCurvature D p ≤ -(3*b/4))) ∧
    (∀ p ∈ variationCell D I b j, |rightCurvature D p| ≤ 9*b/4) ∧
    CurvatureLegOn D (variationCell D I b j) b := by
  obtain ⟨p0, hp0, h1, h2⟩ := hhit
  have hsub : variationCell D I b j ⊆ I := fun p hp => hp.1
  have hmag : ∀ p ∈ variationCell D I b j, |rightCurvature D p| ≤ 9*b/4 := by
    intro p hp
    have hd := abs_le.mp (hbound p hp p0 hp0)
    have hm := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith [hd.1, hd.2, hm.1, hm.2], by linarith [hd.1, hd.2, hm.1, hm.2]⟩
  rcases le_abs.mp h1 with h | h
  · have hs : ∀ p ∈ variationCell D I b j, 3*b/4 ≤ rightCurvature D p := by
      intro p hp
      have hd := abs_le.mp (hbound p hp p0 hp0)
      linarith [hd.1, hd.2]
    exact ⟨Or.inl hs, hmag, leg_plus D I _ C v b hNear hint hsub hb hs⟩
  · have hs : ∀ p ∈ variationCell D I b j, rightCurvature D p ≤ -(3*b/4) := by
      intro p hp
      have hd := abs_le.mp (hbound p hp p0 hp0)
      linarith [hd.1, hd.2]
    exact ⟨Or.inr hs, hmag, leg_minus D I _ C v b hNear hint hsub hb hs⟩

lemma tested_eq (D : Trial) (I : Set Level) (b : ℝ) :
    testedVariationUnion D I b =
      ⋃ j : ℕ, if variationCellHits D I b j then variationCell D I b j else ∅ := by
  ext p
  simp only [testedVariationUnion, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hpj, y, hy, h1, h2⟩
    refine ⟨j, ?_⟩
    rw [if_pos ⟨y, hy, h1, h2⟩]
    exact hpj
  · rintro ⟨j, hj⟩
    split_ifs at hj with hh
    · obtain ⟨y, hy, h1, h2⟩ := hh
      exact ⟨j, hj, y, hy, h1, h2⟩
    · simp at hj

lemma tested_meas (D : Trial) (I : Set Level) (b : ℝ) (A : VariationMesh)
    (hA : VariationMeshOn D I b A) : MeasurableSet (testedVariationUnion D I b) := by
  rw [tested_eq]
  refine MeasurableSet.iUnion fun j => ?_
  split_ifs with hh
  · obtain ⟨y, hy, -, -⟩ := hh
    exact (hA.2.1 j ((hA.1 j).mpr ⟨y, hy⟩)).1
  · exact MeasurableSet.empty

lemma sel_eq (D : Trial) (I : Set Level) (H : ℝ) :
    curvatureSelection D I H =
      ⋃ j : ℕ, if (∃ y ∈ variationCell D I H j, 2*H < |rightCurvature D y|)
        then variationCell D I H j else ∅ := by
  ext p
  simp only [curvatureSelection, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hpj, y, hy, h⟩
    refine ⟨j, ?_⟩
    rw [if_pos ⟨y, hy, h⟩]
    exact hpj
  · rintro ⟨j, hj⟩
    split_ifs at hj with hh
    · obtain ⟨y, hy, h⟩ := hh
      exact ⟨j, hj, y, hy, h⟩
    · simp at hj

lemma sel_meas (D : Trial) (I : Set Level) (H : ℝ) (A : VariationMesh)
    (hA : VariationMeshOn D I H A) : MeasurableSet (curvatureSelection D I H) := by
  rw [sel_eq]
  refine MeasurableSet.iUnion fun j => ?_
  split_ifs with hh
  · obtain ⟨y, hy, -⟩ := hh
    exact (hA.2.1 j ((hA.1 j).mpr ⟨y, hy⟩)).1
  · exact MeasurableSet.empty

lemma sel_sub (D : Trial) (I : Set Level) (C v : ℝ)
    (hNear : ScalarNearCurvatureOn D I C v) (H : ℝ) (hH : 0 < H)
    (hcov : ∀ b : ℝ, 0 < b → ∀ p ∈ I, ∃ j, p ∈ variationCell D I b j)
    (hosc : ∀ b : ℝ, 0 < b → ∀ j : ℕ, ∀ p ∈ variationCell D I b j, ∀ y ∈ variationCell D I b j,
      |rightCurvature D p - rightCurvature D y| ≤ b/4) :
    curvatureSelection D I H ⊆ ⋃ j : ℕ, testedVariationUnion D I ((2 : ℝ)^j*H) := by
  intro p hp
  obtain ⟨j0, hpj, y, hy, hlt⟩ := hp
  have hvar := hosc H hH j0 p hpj y hy
  have hpI : p ∈ I := hpj.1
  have hk : H ≤ |rightCurvature D p| := by
    have h3 := abs_sub_abs_le_abs_sub (rightCurvature D y) (rightCurvature D p)
    have h4 : |rightCurvature D y - rightCurvature D p| =
        |rightCurvature D p - rightCurvature D y| := abs_sub_comm _ _
    linarith
  have hx1 : (1:ℝ) ≤ |rightCurvature D p| / H := by
    rw [le_div_iff₀ hH]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1:ℝ) < 2)
  have hlo : (2:ℝ)^n * H ≤ |rightCurvature D p| := (le_div_iff₀ hH).mp hn1
  have hhi : |rightCurvature D p| < (2:ℝ)^(n+1) * H := (div_lt_iff₀ hH).mp hn2
  have hpow : (2:ℝ)^(n+1) * H = 2 * ((2:ℝ)^n * H) := by ring
  obtain ⟨j', hj'⟩ := hcov ((2:ℝ)^n * H) (by positivity) p hpI
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  exact ⟨j', hj', p, hj', hlo, by linarith⟩

lemma sel_compl (D : Trial) (I : Set Level) (H : ℝ) (hH : 0 < H)
    (hcov : ∀ b : ℝ, 0 < b → ∀ p ∈ I, ∃ j, p ∈ variationCell D I b j) :
    ∀ p ∈ I \ curvatureSelection D I H, |rightCurvature D p| ≤ 2*H := by
  intro p hp
  by_contra hlt
  push_neg at hlt
  obtain ⟨j, hj⟩ := hcov H hH p hp.1
  exact hp.2 ⟨j, hj, p, hj, hlt⟩

lemma lower_unique (S : Set Level) {p q : Level} (hp : lowerEnd S p) (hq : lowerEnd S q) :
    p = q := by
  have h1 : p ≤ q := closure_minimal (fun x hx => hp.2.2 x hx) isClosed_Ici hq.2.1
  have h2 : q ≤ p := closure_minimal (fun x hx => hq.2.2 x hx) isClosed_Ici hp.2.1
  exact le_antisymm h1 h2

lemma upper_unique (S : Set Level) {p q : Level} (hp : upperEnd S p) (hq : upperEnd S q) :
    p = q := by
  have h1 : q ≤ p := closure_minimal (fun x hx => hp.2.2 x hx) isClosed_Iic hq.2.1
  have h2 : p ≤ q := closure_minimal (fun x hx => hq.2.2 x hx) isClosed_Iic hp.2.1
  exact le_antisymm h2 h1

lemma endpoints_two (S : Set Level) :
    ∃ a b : Level, ∀ p, (lowerEnd S p ∨ upperEnd S p) → p = a ∨ p = b := by
  have z0 : Level := ⟨(0:ℝ), le_refl _, zero_le_one⟩
  have hA : ∃ a : Level, ∀ p, lowerEnd S p → p = a := by
    by_cases h : ∃ p, lowerEnd S p
    · obtain ⟨p0, hp0⟩ := h
      exact ⟨p0, fun q hq => lower_unique S hq hp0⟩
    · exact ⟨z0, fun q hq => absurd ⟨q, hq⟩ h⟩
  have hB : ∃ b : Level, ∀ p, upperEnd S p → p = b := by
    by_cases h : ∃ p, upperEnd S p
    · obtain ⟨p0, hp0⟩ := h
      exact ⟨p0, fun q hq => upper_unique S hq hp0⟩
    · exact ⟨z0, fun q hq => absurd ⟨q, hq⟩ h⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨a, b, fun p hp => hp.elim (fun h => Or.inl (ha p h)) (fun h => Or.inr (hb p h))⟩

lemma pos_card_le (D : Trial) (I : Set Level) (b : ℝ) (A : VariationMesh)
    (hA : VariationMeshOn D I b A) :
    (A.positions.card : ℝ) ≤ 2 * (A.indices.card : ℝ) := by
  classical
  choose a bb hab using fun j => endpoints_two (variationCell D I b j)
  have hsub : A.positions ⊆ A.indices.biUnion (fun j => ({a j, bb j} : Finset Level)) := by
    intro p hp
    obtain ⟨j, hj, h⟩ := (hA.2.2.2.1 p).mp hp
    rw [Finset.mem_biUnion]
    refine ⟨j, hj, ?_⟩
    rcases hab j p h with h1 | h1 <;> simp [h1]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le_card_mul A.indices
    (fun j => ({a j, bb j} : Finset Level)) 2 (fun j _ => Finset.card_le_two)
  have h3 : A.positions.card ≤ A.indices.card * 2 := h1.trans h2
  have h4 : (A.positions.card : ℝ) ≤ (A.indices.card : ℝ) * 2 := by exact_mod_cast h3
  linarith

lemma act_le (D : Trial) (I : Set Level) (C v : ℝ) (hNear : ScalarNearCurvatureOn D I C v)
    (b : ℝ) (hne : (testedVariationUnion D I b).Nonempty) : b ≤ C*v := by
  obtain ⟨p, hp⟩ := hne
  have hp' := hp
  simp only [testedVariationUnion, Set.mem_setOf_eq] at hp'
  obtain ⟨j, -, y, hy, h1, -⟩ := hp'
  have hk := hNear.2.2.2.2.2.1 y (subset_closure hy.1)
  have hnn : 0 ≤ (eVariationOn (rightCurvature D) (closure I)).toReal := ENNReal.toReal_nonneg
  have habs : |rightCurvature D y| ≤ C*v := by linarith
  linarith

lemma act_le_floor (h : ℕ) (C v H : ℝ) (hb : (2:ℝ)^h*H ≤ C*v) (hH : 0 < H) :
    h ≤ ⌊C*v/H⌋₊ := by
  apply Nat.le_floor
  have h1 : (h:ℝ) ≤ (2:ℝ)^h := by
    exact_mod_cast (Nat.lt_two_pow_self (n := h)).le
  have h2 : (2:ℝ)^h ≤ C*v/H := by
    rw [le_div_iff₀ hH]; linarith
  linarith

noncomputable def mAct (D : Trial) (I : Set Level) (H C v : ℝ) : Finset ℕ :=
  (Finset.range (⌊C*v/H⌋₊ + 1)).filter
    (fun h => (testedVariationUnion D I ((2:ℝ)^h*H)).Nonempty)

lemma mem_mAct (D : Trial) (I : Set Level) (C v H : ℝ) (hNear : ScalarNearCurvatureOn D I C v)
    (hH : 0 < H) (h : ℕ) :
    h ∈ mAct D I H C v ↔ (testedVariationUnion D I ((2:ℝ)^h*H)).Nonempty := by
  unfold mAct
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun hh => hh.2
  · intro hne
    exact ⟨Nat.lt_succ_of_le (act_le_floor h C v H (act_le D I C v hNear _ hne) hH), hne⟩

lemma filt_card_le (act : Finset ℕ) (C v H : ℝ) (hC : 0 ≤ C) (hv : 0 ≤ v) (hH : 0 < H)
    (hact : ∀ h ∈ act, (2:ℝ)^h*H ≤ C*v) :
    ((act.filter (fun h => 1 ≤ h)).card : ℝ) ≤ C*v/H := by
  have hsub : act.filter (fun h => 1 ≤ h) ⊆ Finset.Icc 1 ⌊C*v/H⌋₊ := by
    intro h hh
    rw [Finset.mem_filter] at hh
    rw [Finset.mem_Icc]
    exact ⟨hh.2, act_le_floor h C v H (hact h hh.1) hH⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have hT : 0 ≤ C*v/H := by positivity
  have h2 : (⌊C*v/H⌋₊ : ℝ) ≤ C*v/H := Nat.floor_le hT
  have h3 : (act.filter (fun h => 1 ≤ h)).card ≤ ⌊C*v/H⌋₊ := by simpa using h1
  exact le_trans (by exact_mod_cast h3) h2

lemma sum_geom_bound (F : Finset ℕ) (C v H : ℝ) (hC : 0 ≤ C) (hv : 0 ≤ v) (hH : 0 < H)
    (hF : (F.card : ℝ) ≤ C*v/H) :
    ∑ h ∈ F, 2*(1+4*C*v/((2:ℝ)^h*H)) ≤ 18*(C*v/H) := by
  have hT : 0 ≤ C*v/H := by positivity
  have hterm : ∀ h : ℕ, 2*(1+4*C*v/((2:ℝ)^h*H)) = 2 + 8*(C*v/H)*((1:ℝ)/2)^h := by
    intro h
    rw [one_div_pow]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hgeo : ∑ h ∈ F, ((1:ℝ)/2)^h ≤ 2 := by
    have := Summable.sum_le_tsum F (fun i _ => by positivity) summable_geometric_two
    rw [tsum_geometric_two] at this
    exact this
  nlinarith [mul_le_mul_of_nonneg_left hgeo (by positivity : (0:ℝ) ≤ 8*(C*v/H))]

noncomputable def mHigh (M : ℝ → VariationMesh) (H : ℝ) (act : Finset ℕ) : Finset (ℕ × ℕ) :=
  (act.filter (fun h => 1 ≤ h)).biUnion
    (fun h => ((M ((2:ℝ)^h*H)).indices).image (fun j => (h, j)))

noncomputable def mPos (M : ℝ → VariationMesh) (H : ℝ) (act : Finset ℕ) : Finset Level :=
  (M H).positions ∪ (act.filter (fun h => 1 ≤ h)).biUnion (fun h => (M ((2:ℝ)^h*H)).positions)

lemma mem_mHigh (D : Trial) (I : Set Level) (M : ℝ → VariationMesh) (H : ℝ) (act : Finset ℕ)
    (hidx : ∀ (h j : ℕ), j ∈ (M ((2:ℝ)^h*H)).indices ↔
      (variationCell D I ((2:ℝ)^h*H) j).Nonempty) (ij : ℕ × ℕ) :
    ij ∈ mHigh M H act ↔
      1 ≤ ij.1 ∧ ij.1 ∈ act ∧ (variationCell D I ((2:ℝ)^ij.1*H) ij.2).Nonempty := by
  constructor
  · intro hij
    simp only [mHigh, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hij
    obtain ⟨h, ⟨hha, h1⟩, j, hj, heq⟩ := hij
    subst heq
    exact ⟨h1, hha, (hidx h j).mp hj⟩
  · rintro ⟨h1, hha, hne⟩
    simp only [mHigh, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    exact ⟨ij.1, ⟨hha, h1⟩, ij.2, (hidx ij.1 ij.2).mpr hne, Prod.mk.eta⟩

lemma pos_card_bound (D : Trial) (I : Set Level) (C v H : ℝ) (hNear : ScalarNearCurvatureOn D I C v)
    (hC : 0 < C) (hv : 0 < v) (hH : 0 < H) (M : ℝ → VariationMesh)
    (hM : ∀ b : ℝ, 0 < b → VariationMeshOn D I b (M b) ∧
      ((M b).indices.card : ℝ) ≤ 1 + 4*C*v/b) :
    ((mPos M H (mAct D I H C v)).card : ℝ) ≤ (26*C+2)*(1+v/H) := by
  have hMpos : ∀ h : ℕ, 0 < (2:ℝ)^h*H := fun h => by positivity
  have hcard : (mPos M H (mAct D I H C v)).card ≤
      (M H).positions.card + ∑ h ∈ (mAct D I H C v).filter (fun h => 1 ≤ h),
        (M ((2:ℝ)^h*H)).positions.card := by
    unfold mPos
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcardR : ((mPos M H (mAct D I H C v)).card : ℝ) ≤
      ((M H).positions.card : ℝ) + ∑ h ∈ (mAct D I H C v).filter (fun h => 1 ≤ h),
        (((M ((2:ℝ)^h*H)).positions.card : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at this
    exact this
  have hbase := pos_card_le D I H (M H) (hM H hH).1
  have hbaseC := (hM H hH).2
  have hsumle : ∑ h ∈ (mAct D I H C v).filter (fun h => 1 ≤ h),
      (((M ((2:ℝ)^h*H)).positions.card : ℕ) : ℝ) ≤
      ∑ h ∈ (mAct D I H C v).filter (fun h => 1 ≤ h), 2*(1+4*C*v/((2:ℝ)^h*H)) := by
    apply Finset.sum_le_sum
    intro h _
    have h1 := pos_card_le D I _ (M ((2:ℝ)^h*H)) (hM _ (hMpos h)).1
    have h2 := (hM _ (hMpos h)).2
    linarith
  have hF : (((mAct D I H C v).filter (fun h => 1 ≤ h)).card : ℝ) ≤ C*v/H := by
    apply filt_card_le (mAct D I H C v) C v H hC.le hv.le hH
    intro h hh
    exact act_le D I C v hNear _ ((mem_mAct D I C v H hNear hH h).mp hh)
  have hgeo := sum_geom_bound ((mAct D I H C v).filter (fun h => 1 ≤ h)) C v H hC.le hv.le hH hF
  have e4 : 4*C*v/H = 4*(C*v/H) := by ring
  have e1 : C*v/H = C*(v/H) := by ring
  have hpos : 0 ≤ v/H := by positivity
  have hfin : ((mPos M H (mAct D I H C v)).card : ℝ) ≤ 2 + 26*(C*v/H) := by
    have hb2 : ((M H).positions.card : ℝ) ≤ 2*(1+4*C*v/H) := by
      have := pos_card_le D I H (M H) (hM H hH).1
      linarith
    linarith
  have hexp : (26*C+2)*(1+v/H) = 26*C + 2 + (26*C+2)*(v/H) := by ring
  rw [hexp]
  nlinarith [mul_nonneg hC.le hpos]

lemma mesh_on (D : Trial) (I : Set Level) (C v H : ℝ) (hNear : ScalarNearCurvatureOn D I C v)
    (hC : 0 < C) (hv : 0 < v) (hH : 0 < H) (M : ℝ → VariationMesh)
    (hM : ∀ b : ℝ, 0 < b → VariationMeshOn D I b (M b) ∧
      ((M b).indices.card : ℝ) ≤ 1 + 4*C*v/b) :
    CurvatureMeshOn D I H v (26*C+2)
      ⟨(M H).indices, mAct D I H C v, mHigh M H (mAct D I H C v), mPos M H (mAct D I H C v)⟩ := by
  have hMpos : ∀ h : ℕ, 0 < (2:ℝ)^h*H := fun h => by positivity
  have hV := (hM H hH).1
  have hidx : ∀ (h j : ℕ), j ∈ (M ((2:ℝ)^h*H)).indices ↔
      (variationCell D I ((2:ℝ)^h*H) j).Nonempty :=
    fun h j => (hM _ (hMpos h)).1.1 j
  dsimp only [CurvatureMeshOn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hV.1 j
  · intro j
    exact mem_mAct D I C v H hNear hH j
  · intro ij
    exact mem_mHigh D I M H (mAct D I H C v) hidx ij
  · intro p
    constructor
    · intro hp
      simp only [mPos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hp
      rcases hp with hp | ⟨h, ⟨hha, h1⟩, hp⟩
      · left
        obtain ⟨j, hj, hend⟩ := (hV.2.2.2.1 p).mp hp
        exact ⟨j, hj, hend⟩
      · right
        obtain ⟨j, hj, hend⟩ := ((hM _ (hMpos h)).1.2.2.2.1 p).mp hp
        have hne : (variationCell D I ((2:ℝ)^h*H) j).Nonempty := (hidx h j).mp hj
        exact ⟨(h, j), (mem_mHigh D I M H (mAct D I H C v) hidx (h, j)).mpr ⟨h1, hha, hne⟩,
          hend⟩
    · rintro (⟨j, hj, hend⟩ | ⟨ij, hij, hend⟩)
      · simp only [mPos, Finset.mem_union]
        left
        exact (hV.2.2.2.1 p).mpr ⟨j, hj, hend⟩
      · obtain ⟨h1, hha, hne⟩ := (mem_mHigh D I M H (mAct D I H C v) hidx ij).mp hij
        simp only [mPos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
        right
        refine ⟨ij.1, ⟨hha, h1⟩, ?_⟩
        exact ((hM _ (hMpos ij.1)).1.2.2.2.1 p).mpr ⟨ij.2, (hidx ij.1 ij.2).mpr hne, hend⟩
  · intro p hp
    exact hV.2.2.1 p hp
  · intro h hha h1 p hp
    obtain ⟨j, hj, huniq⟩ := (hM _ (hMpos h)).1.2.2.1 p hp
    refine ⟨j, ⟨(mem_mHigh D I M H (mAct D I H C v) hidx (h, j)).mpr
      ⟨h1, hha, ⟨p, hj.2⟩⟩, hj.2⟩, ?_⟩
    rintro k ⟨hk, hpk⟩
    obtain ⟨-, -, hne⟩ := (mem_mHigh D I M H (mAct D I H C v) hidx (h, k)).mp hk
    exact huniq k ⟨(hidx h k).mpr hne, hpk⟩
  · intro h hh
    have hne := (mem_mAct D I C v H hNear hH h).mp hh
    have := act_le D I C v hNear _ hne
    nlinarith [mul_nonneg hC.le hv.le]
  · exact pos_card_bound D I C v H hNear hC hv hH M hM
  · intro hI
    have hb0 := hV.2.2.2.2.2.1 hI
    have hact : mAct D I H C v = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro h hh
      obtain ⟨p, hp⟩ := (mem_mAct D I C v H hNear hH h).mp hh
      obtain ⟨j, hpj, -⟩ := hp
      have hpI : p ∈ I := hpj.1
      rw [hI] at hpI
      exact hpI
    refine ⟨hb0.1, hact, ?_, ?_⟩
    · simp [mHigh, hact]
    · simp [mPos, hact, hb0.2]
  · intro p hI
    obtain ⟨h0, hp0⟩ := hV.2.2.2.2.2.2 p hI
    refine ⟨h0, ?_⟩
    ext q
    simp only [mPos, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    constructor
    · rintro (hq | ⟨h, -, hq⟩)
      · rw [hp0] at hq
        exact Finset.mem_singleton.mp hq
      · rw [((hM _ (hMpos h)).1.2.2.2.2.2.2 p hI).2] at hq
        exact Finset.mem_singleton.mp hq
    · intro hq
      left
      rw [hp0]
      exact Finset.mem_singleton.mpr hq

end CurvatureLegProof

end SKUpper

open SKUpper SKUpper.CurvatureLegProof in

public theorem SKUpper.curvatureCutsDyadicCurvatureLegs_of_deps : SKUpper.CurvatureCutsVariationThresholdMeshStatement → SKUpper.CurvatureCutsDyadicCurvatureLegsStatement := by
  intro hVar C hC
  refine ⟨26*C + 2, by positivity, ?_⟩
  intro D I H v hH hv hNear
  classical
  have hMf : ∀ b : ℝ, ∃ A : VariationMesh,
      0 < b → (VariationMeshOn D I b A ∧ (A.indices.card : ℝ) ≤ 1 + 4*C*v/b) := by
    intro b
    by_cases hb : 0 < b
    · obtain ⟨A, hA⟩ := (hVar D I C v hC hv hNear).2.2.2 b hb
      exact ⟨A, fun _ => hA⟩
    · exact ⟨⟨∅, ∅⟩, fun h => absurd h hb⟩
  choose M hM using hMf
  have hMon : ∀ b : ℝ, 0 < b → VariationMeshOn D I b (M b) := fun b hb => (hM b hb).1
  have hcov : ∀ b : ℝ, 0 < b → ∀ p ∈ I, ∃ j, p ∈ variationCell D I b j := by
    intro b hb p hp
    obtain ⟨j, hj, -⟩ := (hM b hb).1.2.2.1 p hp
    exact ⟨j, hj.2⟩
  have hosc : ∀ b : ℝ, 0 < b → ∀ j : ℕ, ∀ p ∈ variationCell D I b j,
      ∀ y ∈ variationCell D I b j, |rightCurvature D p - rightCurvature D y| ≤ b/4 :=
    fun b hb j p hp y hy => cell_var_bound D I C v b hNear (M b) (hMon b hb) j hp hy
  refine ⟨⟨(M H).indices, mAct D I H C v, mHigh M H (mAct D I H C v),
      mPos M H (mAct D I H C v)⟩,
    mesh_on D I C v H hNear hC hv hH M hM,
    sel_meas D I H (M H) (hMon H hH),
    sel_sub D I C v hNear H hH hcov hosc,
    sel_compl D I H hH hcov, ?_⟩
  intro b hb
  refine ⟨tested_meas D I b (M b) (hMon b hb), tested_eq D I b, ?_⟩
  intro j hhit
  have hne : (variationCell D I b j).Nonempty := by
    obtain ⟨y, hy, -, -⟩ := hhit
    exact ⟨y, hy⟩
  have hb2 := (hM b hb).1.2.1 j (((hM b hb).1.1 j).mpr hne)
  exact hit_cell D I C v b hNear hb j hb2.2.1
    (fun p hp y' hy' => cell_var_bound D I C v b hNear (M b) (hMon b hb) j hp hy') hhit
