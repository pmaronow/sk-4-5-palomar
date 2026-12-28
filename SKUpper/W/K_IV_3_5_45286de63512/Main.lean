module
public import SKUpper.Statements.IV.ActualCurvatureParts
public import SKUpper.Statements.IV.ActualCurvatureSupport
public import Mathlib.Analysis.Normed.Group.Real

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace SKUpper

private lemma eVariationOn_add_le_real {α : Type*} [LinearOrder α]
    {f g : α → ℝ} {s : Set α} :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  calc
    (∑ i ∈ Finset.range n,
        edist ((f (u (i + 1)) + g (u (i + 1)))) ((f (u i) + g (u i))))
        ≤ ∑ i ∈ Finset.range n,
          (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
            gcongr with i hi
            exact edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
        ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := by rw [Finset.sum_add_distrib]
    _ ≤ eVariationOn f s + eVariationOn g s :=
      add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma eVariationOn_mono_range {α : Type*} [LinearOrder α]
    (f : α → ℝ) (s : Set α) (lo hi : ℝ) (hmono : Monotone f)
    (hlo : ∀ x ∈ s, lo ≤ f x) (hhi : ∀ x ∈ s, f x ≤ hi) :
    eVariationOn f s ≤ ENNReal.ofReal (hi - lo) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  rcases q with ⟨a, b⟩
  have ha : a ∈ s := hq.1
  have hb : b ∈ s := hq.2.1
  have hab : a ≤ b := hq.2.2
  rw [(hmono.monotoneOn s).eVariationOn_eq ha hb]
  apply ENNReal.ofReal_le_ofReal
  linarith [hlo a ha, hhi b hb]

private lemma eVariationOn_const_mul_le {α : Type*} [LinearOrder α]
    (c : ℝ) (f : α → ℝ) (s : Set α) :
    eVariationOn (fun x => c * f x) s ≤ ENNReal.ofReal |c| * eVariationOn f s := by
  have h := eVariation_mul_le
    (f := fun _ : α => c) (g := f) (C := ENNReal.ofReal |c|) (D := ⊤) (s := s)
    (by intro x hx; rw [Real.enorm_eq_ofReal_abs])
    (by intro x hx; exact le_top)
  have hconst : eVariationOn (fun _ : α => c) s = 0 := by
    simp [eVariationOn]
  have hfun : (fun x : α => c * f x) = (fun _ : α => c) * f := by
    funext x
    rfl
  rw [hfun]
  simpa [hconst] using h

private lemma ofReal_add_two_mul_add {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a + 2 * (ENNReal.ofReal b + ENNReal.ofReal c) =
      ENNReal.ofReal (a + 2 * (b + c)) := by
  rw [ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add hb hc]
  norm_num

private lemma ofReal_add_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (a + b) :=
  (ENNReal.ofReal_add ha hb).symm

private lemma rightCurvature_eq_scaledSource
    (htrace : ActualCurvatureRightCurvatureTraceStatement)
    (β d : ℝ) (hβ : 1 < β) (hd : d ∈ Icc (β ^ 2 / 2) (β ^ 2))
    (μ : Paper.ParisiMeasure) {I : Set Paper.Overlap}
    (hcont : 1 ∈ I → ContinuousOn (Paper.parisiCDF μ) (Icc (0 : ℝ) 1))
    {p : Paper.Overlap} (hp : p ∈ I) :
    actualScalarRightCurvature d μ p = d ^ 2 * actualScalarCurvatureSource d μ p := by
  by_cases h : p = 1
  · subst p
    have hc := hcont (by simpa using hp)
    exact ((htrace β hβ d hd μ).2 hc).2.2.1 1
  · have hp1 : (p : ℝ) < 1 := by
      have hple : (p : ℝ) ≤ 1 := p.property.2
      have hneq : (p : ℝ) ≠ 1 := fun heq => h (Subtype.ext heq)
      exact lt_of_le_of_ne hple hneq
    exact ((htrace β hβ d hd μ).1 p hp1).2

end SKUpper

public theorem SKUpper.actualCurvatureNearCurvatureVariation_of_deps :
    SKUpper.ActualCurvatureRightCurvatureTraceStatement →
    SKUpper.ActualCurvatureMomentBoundsStatement →
    SKUpper.ActualCurvatureThirdSquareLipschitzStatement →
    SKUpper.ActualCurvatureHessianCubeLipschitzStatement →
    SKUpper.ActualCurvatureNearCurvatureVariationStatement := by
  intro htrace hmom hA hB β hβ
  obtain ⟨M, hMpos, hM⟩ := hmom β hβ
  obtain ⟨LA, hLA⟩ := hA β hβ
  obtain ⟨LB, hLB⟩ := hB β hβ
  let la : ℝ := LA
  let lb : ℝ := LB
  have hla : 0 ≤ la := by exact_mod_cast LA.property
  have hlb : 0 ≤ lb := by exact_mod_cast LB.property
  have hbeta0 : 0 < β := by linarith
  have hbeta4 : 0 < β ^ 4 := by positivity
  have hbeta4nonneg : 0 ≤ β ^ 4 := le_of_lt hbeta4
  refine ⟨⟨β ^ 4 * (la + 2 * lb + 2), ?_, ?_⟩, ?_⟩
  · positivity
  · intro d hd μ x y hxy hycont
    let coord : Paper.Overlap → ℝ := fun p => p
    let cdf : Paper.Overlap → ℝ := fun p => Paper.parisiCDF μ p
    let a : Paper.Overlap → ℝ := fun p => actualScalarCurvatureA d μ p
    let b : Paper.Overlap → ℝ := fun p => actualScalarCurvatureB d μ p
    let prod : Paper.Overlap → ℝ := fun p => cdf p * b p
    let src : Paper.Overlap → ℝ := fun p => actualScalarCurvatureSource d μ p
    have hd0 : 0 ≤ d := by
      have : 0 < β ^ 2 / 2 := by positivity
      exact le_trans this.le hd.1
    have hK : 0 ≤ d ^ 2 := sq_nonneg d
    have hKle : d ^ 2 ≤ β ^ 4 := by
      have hsum : 0 ≤ β ^ 2 + d := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) hsum]
    have hAon := hLA d hd μ
    have hBon := hLB d hd μ
    have hcoordmono : Monotone coord := by intro p q hpq; exact hpq
    have hcdfmono : Monotone cdf := by
      intro p q hpq
      exact Paper.parisiCDF_monotone μ hpq
    have hmap : MapsTo coord (Icc x y) (Icc (0 : ℝ) 1) := by
      intro p hp
      exact p.property
    have hlen : 0 ≤ (y : ℝ) - x := sub_nonneg.mpr (show (x : ℝ) ≤ y from hxy)
    have hcdfdelta : 0 ≤ Paper.parisiCDF μ y - Paper.parisiCDF μ x :=
      sub_nonneg.mpr (Paper.parisiCDF_monotone μ (show (x : ℝ) ≤ y from hxy))
    have hcoordvar : eVariationOn coord (Icc x y) ≤ ENNReal.ofReal ((y : ℝ) - x) := by
      apply eVariationOn_mono_range coord (Icc x y) (x : ℝ) (y : ℝ) hcoordmono
      · intro p hp
        simpa [coord] using hp.1
      · intro p hp
        simpa [coord] using hp.2
    have hcdfvar : eVariationOn cdf (Icc x y) ≤
        ENNReal.ofReal (Paper.parisiCDF μ y - Paper.parisiCDF μ x) := by
      apply eVariationOn_mono_range cdf (Icc x y) (Paper.parisiCDF μ x)
        (Paper.parisiCDF μ y) hcdfmono
      · intro p hp
        dsimp [cdf]
        exact Paper.parisiCDF_monotone μ (show (x : ℝ) ≤ p from hp.1)
      · intro p hp
        dsimp [cdf]
        exact Paper.parisiCDF_monotone μ (show (p : ℝ) ≤ y from hp.2)
    have hAnorm : ∀ p ∈ Icc x y, 0 ≤ a p ∧ a p ≤ M := by
      intro p hp
      have hbnd := hM d hd μ (p : ℝ) p.property
      exact ⟨hbnd.1, hbnd.2.1.trans (by
        nlinarith [mul_nonneg hMpos.le (sub_nonneg.mpr p.property.2)])⟩
    have hBnorm : ∀ p ∈ Icc x y, 0 ≤ b p ∧ b p ≤ 1 := by
      intro p hp
      have hbnd := hM d hd μ (p : ℝ) p.property
      exact ⟨hbnd.2.2.1, hbnd.2.2.2⟩
    have hFbounds : ∀ p ∈ Icc x y, 0 ≤ cdf p ∧ cdf p ≤ 1 := by
      intro p hp
      exact ⟨Paper.parisiCDF_nonneg μ p, Paper.parisiCDF_le_one μ p⟩
    have hAvar : eVariationOn a (Icc x y) ≤ ENNReal.ofReal (la * ((y : ℝ) - x)) := by
      have hcomp : eVariationOn (fun p : Paper.Overlap => actualScalarCurvatureA d μ (coord p))
          (Icc x y) ≤ (LA : ℝ≥0∞) * eVariationOn coord (Icc x y) :=
        (hAon).comp_eVariationOn_le hmap
      calc
        eVariationOn a (Icc x y) ≤ (LA : ℝ≥0∞) * eVariationOn coord (Icc x y) := by
          simpa [a, coord] using hcomp
        _ ≤ ENNReal.ofReal (la * ((y : ℝ) - x)) := by
          rw [ENNReal.coe_nnreal_eq]
          calc
            ENNReal.ofReal la * eVariationOn coord (Icc x y) ≤
                ENNReal.ofReal la * ENNReal.ofReal ((y : ℝ) - x) := by gcongr
            _ = ENNReal.ofReal (la * ((y : ℝ) - x)) := by
              rw [← ENNReal.ofReal_mul hla]
    have hBvar : eVariationOn b (Icc x y) ≤ ENNReal.ofReal (lb * ((y : ℝ) - x)) := by
      have hcomp : eVariationOn (fun p : Paper.Overlap => actualScalarCurvatureB d μ (coord p))
          (Icc x y) ≤ (LB : ℝ≥0∞) * eVariationOn coord (Icc x y) :=
        (hBon).comp_eVariationOn_le hmap
      calc
        eVariationOn b (Icc x y) ≤ (LB : ℝ≥0∞) * eVariationOn coord (Icc x y) := by
          simpa [b, coord] using hcomp
        _ ≤ ENNReal.ofReal (lb * ((y : ℝ) - x)) := by
          rw [ENNReal.coe_nnreal_eq]
          calc
            ENNReal.ofReal lb * eVariationOn coord (Icc x y) ≤
                ENNReal.ofReal lb * ENNReal.ofReal ((y : ℝ) - x) := by gcongr
            _ = ENNReal.ofReal (lb * ((y : ℝ) - x)) := by
              rw [← ENNReal.ofReal_mul hlb]
    have hFnorm : ∀ p ∈ Icc x y, ‖cdf p‖ₑ ≤ (1 : ℝ≥0∞) := by
      intro p hp
      rw [Real.enorm_eq_ofReal_abs]
      simpa using (ENNReal.ofReal_le_ofReal
        (abs_le.mpr ⟨by linarith [(hFbounds p hp).1], (hFbounds p hp).2⟩))
    have hbnorm : ∀ p ∈ Icc x y, ‖b p‖ₑ ≤ (1 : ℝ≥0∞) := by
      intro p hp
      rw [Real.enorm_eq_ofReal_abs]
      simpa using (ENNReal.ofReal_le_ofReal
        (abs_le.mpr ⟨by linarith [(hBnorm p hp).1], (hBnorm p hp).2⟩))
    have hprodvar : eVariationOn prod (Icc x y) ≤
        eVariationOn b (Icc x y) + eVariationOn cdf (Icc x y) := by
      change eVariationOn (cdf * b) (Icc x y) ≤ _
      simpa only [one_mul] using
        (eVariation_mul_le (C := (1 : ℝ≥0∞)) (D := (1 : ℝ≥0∞)) hFnorm hbnorm)
    have hprodBound : eVariationOn prod (Icc x y) ≤
        ENNReal.ofReal (lb * ((y : ℝ) - x)) +
          ENNReal.ofReal (Paper.parisiCDF μ y - Paper.parisiCDF μ x) := by
      calc
        eVariationOn prod (Icc x y) ≤ eVariationOn b (Icc x y) + eVariationOn cdf (Icc x y) := hprodvar
        _ ≤ ENNReal.ofReal (lb * ((y : ℝ) - x)) +
              ENNReal.ofReal (Paper.parisiCDF μ y - Paper.parisiCDF μ x) :=
            add_le_add hBvar hcdfvar
    have hsrcvar : eVariationOn src (Icc x y) ≤
        ENNReal.ofReal (la * ((y : ℝ) - x) + 2 * (lb * ((y : ℝ) - x) +
          (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) := by
      calc
        eVariationOn src (Icc x y) ≤ eVariationOn a (Icc x y) +
            2 * eVariationOn prod (Icc x y) := by
          have heq : (fun p : Paper.Overlap => src p) =
              fun p => a p + (-2) * prod p := by
            funext p
            dsimp [src, actualScalarCurvatureSource, a, b, cdf, prod]
            ring
          change eVariationOn (fun p : Paper.Overlap => src p) (Icc x y) ≤ _
          rw [heq]
          calc
            eVariationOn (fun p : Paper.Overlap => a p + (-2) * prod p) (Icc x y) ≤
                eVariationOn a (Icc x y) +
                  eVariationOn (fun p : Paper.Overlap => (-2) * prod p) (Icc x y) :=
              eVariationOn_add_le_real
            _ ≤ eVariationOn a (Icc x y) + 2 * eVariationOn prod (Icc x y) := by
              exact add_le_add_right
                (calc
                  eVariationOn (fun p : Paper.Overlap => (-2) * prod p) (Icc x y) ≤
                      ENNReal.ofReal |(-2 : ℝ)| * eVariationOn prod (Icc x y) :=
                    eVariationOn_const_mul_le (-2) prod (Icc x y)
                  _ = 2 * eVariationOn prod (Icc x y) := by norm_num)
                (eVariationOn a (Icc x y))
        _ ≤ ENNReal.ofReal (la * ((y : ℝ) - x)) +
              2 * (ENNReal.ofReal (lb * ((y : ℝ) - x)) +
                ENNReal.ofReal (Paper.parisiCDF μ y - Paper.parisiCDF μ x)) := by
          exact add_le_add hAvar (mul_le_mul_of_nonneg_left hprodBound (by norm_num))
        _ = ENNReal.ofReal (la * ((y : ℝ) - x) +
              2 * (lb * ((y : ℝ) - x) +
                (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) := by
          apply ofReal_add_two_mul_add <;> positivity
    have hsourceNonneg : 0 ≤ la * ((y : ℝ) - x) +
        2 * (lb * ((y : ℝ) - x) +
          (Paper.parisiCDF μ y - Paper.parisiCDF μ x)) := by positivity
    have hscale : eVariationOn (fun p : Paper.Overlap => d ^ 2 * src p) (Icc x y) ≤
        ENNReal.ofReal (d ^ 2) * eVariationOn src (Icc x y) := by
      calc
        eVariationOn (fun p : Paper.Overlap => d ^ 2 * src p) (Icc x y) ≤
            ENNReal.ofReal |d ^ 2| * eVariationOn src (Icc x y) :=
          eVariationOn_const_mul_le (d ^ 2) src (Icc x y)
        _ = ENNReal.ofReal (d ^ 2) * eVariationOn src (Icc x y) := by
          rw [abs_of_nonneg hK]
    have hcontI : (1 : Paper.Overlap) ∈ Icc x y →
        ContinuousOn (Paper.parisiCDF μ) (Icc (0 : ℝ) 1) := by
      intro hone
      exact hycont (le_antisymm y.property.2 hone.2)
    have hrightEq : EqOn (actualScalarRightCurvature d μ)
        (fun p : Paper.Overlap => d ^ 2 * src p) (Icc x y) := by
      intro p hp
      exact rightCurvature_eq_scaledSource htrace β d hβ hd μ hcontI hp
    rw [eVariationOn.congr hrightEq]
    calc
      eVariationOn (fun p : Paper.Overlap => d ^ 2 * src p) (Icc x y) ≤
          ENNReal.ofReal (d ^ 2) * eVariationOn src (Icc x y) := hscale
      _ ≤ ENNReal.ofReal (d ^ 2) * ENNReal.ofReal
            (la * ((y : ℝ) - x) +
              2 * (lb * ((y : ℝ) - x) +
                (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) := by
          gcongr
      _ = ENNReal.ofReal (d ^ 2 * (la * ((y : ℝ) - x) +
            2 * (lb * ((y : ℝ) - x) +
              (Paper.parisiCDF μ y - Paper.parisiCDF μ x)))) := by
          rw [← ENNReal.ofReal_mul hK]
      _ ≤ ENNReal.ofReal ((β ^ 4 * (la + 2 * lb + 2)) *
            ((y : ℝ) - x + (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) := by
          apply ENNReal.ofReal_mono
          have hcoef : 0 ≤ la + 2 * lb + 2 := by positivity
          have hR : 0 ≤ la * ((y : ℝ) - x) +
              2 * (lb * ((y : ℝ) - x) +
                (Paper.parisiCDF μ y - Paper.parisiCDF μ x)) := hsourceNonneg
          have hdom : la * ((y : ℝ) - x) +
              2 * (lb * ((y : ℝ) - x) +
                (Paper.parisiCDF μ y - Paper.parisiCDF μ x)) ≤
              (la + 2 * lb + 2) *
                ((y : ℝ) - x + (Paper.parisiCDF μ y - Paper.parisiCDF μ x)) := by
            nlinarith [mul_nonneg hcoef hlen,
              mul_nonneg (by positivity : 0 ≤ 2 * (lb + 1)) hcdfdelta]
          calc
            d ^ 2 * (la * ((y : ℝ) - x) +
                2 * (lb * ((y : ℝ) - x) +
                  (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) ≤
                β ^ 4 * (la * ((y : ℝ) - x) +
                  2 * (lb * ((y : ℝ) - x) +
                    (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) :=
              mul_le_mul_of_nonneg_right hKle hR
            _ ≤ β ^ 4 * ((la + 2 * lb + 2) *
                  ((y : ℝ) - x + (Paper.parisiCDF μ y - Paper.parisiCDF μ x))) :=
              mul_le_mul_of_nonneg_left hdom hbeta4nonneg
            _ = (β ^ 4 * (la + 2 * lb + 2)) *
                  ((y : ℝ) - x + (Paper.parisiCDF μ y - Paper.parisiCDF μ x)) := by ring
  · intro C₀ hC₀
    let S : ℝ := M * C₀ + 4
    let V : ℝ := la * C₀ + 2 * lb * C₀ + 4
    let C : ℝ := β ^ 4 * (S + V + 1)
    refine ⟨C, ?_, ?_⟩
    · dsimp [C, S, V]
      positivity
    · intro d hd μ v hv I hI hsmall hcont
      let coord : Paper.Overlap → ℝ := fun p => p
      let cdf : Paper.Overlap → ℝ := fun p => Paper.parisiCDF μ p
      let a : Paper.Overlap → ℝ := fun p => actualScalarCurvatureA d μ p
      let b : Paper.Overlap → ℝ := fun p => actualScalarCurvatureB d μ p
      let prod : Paper.Overlap → ℝ := fun p => cdf p * b p
      let src : Paper.Overlap → ℝ := fun p => actualScalarCurvatureSource d μ p
      have hd0 : 0 ≤ d := by
        have : 0 < β ^ 2 / 2 := by positivity
        exact le_trans this.le hd.1
      have hK : 0 ≤ d ^ 2 := sq_nonneg d
      have hKle : d ^ 2 ≤ β ^ 4 := by
        have hsum : 0 ≤ β ^ 2 + d := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) hsum]
      have hAon := hLA d hd μ
      have hBon := hLB d hd μ
      have hcoordmono : Monotone coord := by intro p q hpq; exact hpq
      have hcdfmono : Monotone cdf := by
        intro p q hpq
        exact Paper.parisiCDF_monotone μ hpq
      have hmap : MapsTo coord I (Icc (0 : ℝ) 1) := by
        intro p hp
        exact p.property
      have hcoordvar : eVariationOn coord I ≤ ENNReal.ofReal (C₀ * v) := by
        simpa using eVariationOn_mono_range coord I 0 (C₀ * v) hcoordmono
          (by intro p hp; exact p.property.1)
          (by intro p hp; exact (hsmall p hp).1)
      have hcdfvar : eVariationOn cdf I ≤ ENNReal.ofReal (2 * v) := by
        simpa using eVariationOn_mono_range cdf I 0 (2 * v) hcdfmono
          (by intro p hp; exact Paper.parisiCDF_nonneg μ p)
          (by intro p hp; exact (hsmall p hp).2)
      have hAvar : eVariationOn a I ≤ ENNReal.ofReal (la * C₀ * v) := by
        have hcomp : eVariationOn (fun p : Paper.Overlap => actualScalarCurvatureA d μ (coord p)) I ≤
            (LA : ℝ≥0∞) * eVariationOn coord I := hAon.comp_eVariationOn_le hmap
        calc
          eVariationOn a I ≤ (LA : ℝ≥0∞) * eVariationOn coord I := by
            simpa [a, coord] using hcomp
          _ ≤ ENNReal.ofReal (la * C₀ * v) := by
            rw [ENNReal.coe_nnreal_eq]
            calc
              ENNReal.ofReal la * eVariationOn coord I ≤
                  ENNReal.ofReal la * ENNReal.ofReal (C₀ * v) := by gcongr
              _ = ENNReal.ofReal (la * C₀ * v) := by
                calc
                  ENNReal.ofReal la * ENNReal.ofReal (C₀ * v) =
                      ENNReal.ofReal (la * (C₀ * v)) := (ENNReal.ofReal_mul hla).symm
                  _ = ENNReal.ofReal (la * C₀ * v) := by congr 1; ring
      have hBvar : eVariationOn b I ≤ ENNReal.ofReal (lb * C₀ * v) := by
        have hcomp : eVariationOn (fun p : Paper.Overlap => actualScalarCurvatureB d μ (coord p)) I ≤
            (LB : ℝ≥0∞) * eVariationOn coord I := hBon.comp_eVariationOn_le hmap
        calc
          eVariationOn b I ≤ (LB : ℝ≥0∞) * eVariationOn coord I := by
            simpa [b, coord] using hcomp
          _ ≤ ENNReal.ofReal (lb * C₀ * v) := by
            rw [ENNReal.coe_nnreal_eq]
            calc
              ENNReal.ofReal lb * eVariationOn coord I ≤
                  ENNReal.ofReal lb * ENNReal.ofReal (C₀ * v) := by gcongr
              _ = ENNReal.ofReal (lb * C₀ * v) := by
                calc
                  ENNReal.ofReal lb * ENNReal.ofReal (C₀ * v) =
                      ENNReal.ofReal (lb * (C₀ * v)) := (ENNReal.ofReal_mul hlb).symm
                  _ = ENNReal.ofReal (lb * C₀ * v) := by congr 1; ring
      have hFbounds : ∀ p ∈ I, 0 ≤ cdf p ∧ cdf p ≤ 1 := by
        intro p hp
        exact ⟨Paper.parisiCDF_nonneg μ p, Paper.parisiCDF_le_one μ p⟩
      have hBbounds : ∀ p ∈ I, 0 ≤ b p ∧ b p ≤ 1 := by
        intro p hp
        have hp01 : (p : ℝ) ∈ Icc (0 : ℝ) 1 := p.property
        have hbnd := hM d hd μ (p : ℝ) hp01
        exact ⟨hbnd.2.2.1, hbnd.2.2.2⟩
      have hFnorm : ∀ p ∈ I, ‖cdf p‖ₑ ≤ (1 : ℝ≥0∞) := by
        intro p hp
        rw [Real.enorm_eq_ofReal_abs]
        simpa using (ENNReal.ofReal_le_ofReal
          (abs_le.mpr ⟨by linarith [(hFbounds p hp).1], (hFbounds p hp).2⟩))
      have hbnorm : ∀ p ∈ I, ‖b p‖ₑ ≤ (1 : ℝ≥0∞) := by
        intro p hp
        rw [Real.enorm_eq_ofReal_abs]
        simpa using (ENNReal.ofReal_le_ofReal
          (abs_le.mpr ⟨by linarith [(hBbounds p hp).1], (hBbounds p hp).2⟩))
      have hprodvar : eVariationOn prod I ≤ eVariationOn b I + eVariationOn cdf I := by
        change eVariationOn (cdf * b) I ≤ _
        simpa only [one_mul] using
          (eVariation_mul_le (C := (1 : ℝ≥0∞)) (D := (1 : ℝ≥0∞)) hFnorm hbnorm)
      have hprodBound : eVariationOn prod I ≤
          ENNReal.ofReal (lb * C₀ * v) + ENNReal.ofReal (2 * v) := by
        calc
          eVariationOn prod I ≤ eVariationOn b I + eVariationOn cdf I := hprodvar
          _ ≤ ENNReal.ofReal (lb * C₀ * v) + ENNReal.ofReal (2 * v) :=
            add_le_add hBvar hcdfvar
      have hsrcvar : eVariationOn src I ≤ ENNReal.ofReal (V * v) := by
        calc
          eVariationOn src I ≤ eVariationOn a I + 2 * eVariationOn prod I := by
            have heq : (fun p : Paper.Overlap => src p) =
                fun p => a p + (-2) * prod p := by
              funext p
              dsimp [src, actualScalarCurvatureSource, a, b, cdf, prod]
              ring
            change eVariationOn (fun p : Paper.Overlap => src p) I ≤ _
            rw [heq]
            calc
              eVariationOn (fun p : Paper.Overlap => a p + (-2) * prod p) I ≤
                  eVariationOn a I + eVariationOn (fun p : Paper.Overlap => (-2) * prod p) I :=
                eVariationOn_add_le_real
              _ ≤ eVariationOn a I + 2 * eVariationOn prod I := by
                exact add_le_add_right
                  (calc
                    eVariationOn (fun p : Paper.Overlap => (-2) * prod p) I ≤
                        ENNReal.ofReal |(-2 : ℝ)| * eVariationOn prod I :=
                      eVariationOn_const_mul_le (-2) prod I
                    _ = 2 * eVariationOn prod I := by norm_num)
                  (eVariationOn a I)
          _ ≤ ENNReal.ofReal (la * C₀ * v) +
                2 * (ENNReal.ofReal (lb * C₀ * v) + ENNReal.ofReal (2 * v)) := by
            exact add_le_add hAvar (mul_le_mul_of_nonneg_left hprodBound (by norm_num))
          _ = ENNReal.ofReal (V * v) := by
            rw [ofReal_add_two_mul_add (by positivity) (by positivity) (by positivity)]
            congr 1
            dsimp [V]
            ring
      have hSnonneg : 0 ≤ S := by dsimp [S]; positivity
      have hVnonneg : 0 ≤ V := by dsimp [V]; positivity
      have hsrcPoint : ∀ p ∈ I, |src p| ≤ S * v := by
        intro p hp
        have hpSmall := hsmall p hp
        have hp01 : (p : ℝ) ∈ Icc (0 : ℝ) 1 := p.property
        have hbnd := hM d hd μ (p : ℝ) hp01
        have hAupper : a p ≤ M * C₀ * v := by
          dsimp [a]
          calc
            actualScalarCurvatureA d μ (p : ℝ) ≤ M * (p : ℝ) := hbnd.2.1
            _ ≤ M * (C₀ * v) := mul_le_mul_of_nonneg_left hpSmall.1 hMpos.le
            _ = M * C₀ * v := by ring
        have hFnonneg := (hFbounds p hp).1
        have hBnonneg := (hBbounds p hp).1
        have hFB : 0 ≤ cdf p * b p := mul_nonneg hFnonneg hBnonneg
        have hFBupper : cdf p * b p ≤ 2 * v := by
          calc
            cdf p * b p ≤ cdf p * 1 := mul_le_mul_of_nonneg_left (hBbounds p hp).2 hFnonneg
            _ = cdf p := by ring
            _ ≤ 2 * v := hpSmall.2
        have hEqsource : src p = a p - 2 * (cdf p * b p) := by
          dsimp [src, actualScalarCurvatureSource, a, b, cdf]
          ring
        rw [hEqsource]
        calc
          |a p - 2 * (cdf p * b p)| ≤ a p + 2 * (cdf p * b p) := by
            rw [abs_le]
            constructor <;> nlinarith [hAupper, hFB, hFBupper]
          _ ≤ M * C₀ * v + 4 * v := by nlinarith [hAupper, hFBupper]
          _ = S * v := by dsimp [S]; ring
      have hcurvEq : EqOn (actualScalarRightCurvature d μ)
          (fun p : Paper.Overlap => d ^ 2 * src p) I := by
        intro p hp
        exact rightCurvature_eq_scaledSource htrace β d hβ hd μ hcont hp
      have hvarScale : eVariationOn (fun p : Paper.Overlap => d ^ 2 * src p) I ≤
          ENNReal.ofReal (d ^ 2) * eVariationOn src I :=
        by
          calc
            eVariationOn (fun p : Paper.Overlap => d ^ 2 * src p) I ≤
                ENNReal.ofReal |d ^ 2| * eVariationOn src I :=
              eVariationOn_const_mul_le (d ^ 2) src I
            _ = ENNReal.ofReal (d ^ 2) * eVariationOn src I := by
              rw [abs_of_nonneg hK]
      have hvar : eVariationOn (actualScalarRightCurvature d μ) I ≤
          ENNReal.ofReal (β ^ 4 * V * v) := by
        rw [eVariationOn.congr hcurvEq]
        calc
          eVariationOn (fun p : Paper.Overlap => d ^ 2 * src p) I ≤
              ENNReal.ofReal (d ^ 2) * eVariationOn src I := hvarScale
          _ ≤ ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (V * v) := by gcongr
          _ = ENNReal.ofReal (d ^ 2 * (V * v)) := by rw [← ENNReal.ofReal_mul hK]
          _ ≤ ENNReal.ofReal (β ^ 4 * V * v) := by
            apply ENNReal.ofReal_mono
            calc
              d ^ 2 * (V * v) ≤ β ^ 4 * (V * v) :=
                mul_le_mul_of_nonneg_right hKle (mul_nonneg hVnonneg hv)
              _ = β ^ 4 * V * v := by ring
      have hsup : (⨆ p ∈ I, ENNReal.ofReal |actualScalarRightCurvature d μ p|) ≤
          ENNReal.ofReal (β ^ 4 * S * v) := by
        apply iSup_le
        intro p
        apply iSup_le
        intro hp
        have heq := hcurvEq hp
        rw [heq, abs_mul, abs_of_nonneg hK]
        apply ENNReal.ofReal_le_ofReal
        calc
          d ^ 2 * |src p| ≤ d ^ 2 * (S * v) := mul_le_mul_of_nonneg_left (hsrcPoint p hp) hK
          _ ≤ β ^ 4 * (S * v) := mul_le_mul_of_nonneg_right hKle (mul_nonneg hSnonneg hv)
          _ = β ^ 4 * S * v := by ring
      calc
        (⨆ p ∈ I, ENNReal.ofReal |actualScalarRightCurvature d μ p|) +
            eVariationOn (actualScalarRightCurvature d μ) I ≤
          ENNReal.ofReal (β ^ 4 * S * v) + ENNReal.ofReal (β ^ 4 * V * v) :=
            add_le_add hsup hvar
        _ = ENNReal.ofReal (β ^ 4 * (S + V) * v) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
        _ ≤ ENNReal.ofReal (C * v) := by
          apply ENNReal.ofReal_mono
          dsimp [C]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith : S + V ≤ S + V + 1) hbeta4nonneg) hv

end
