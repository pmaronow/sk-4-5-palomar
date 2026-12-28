module
public import Window
public import Interval

@[expose] public section

open MeasureTheory Set SKUpper SKSharp.Scalar
namespace SKSharp
noncomputable section

variable {l L r δ B M σ : ℝ} {a : ℝ → ℝ}

structure Baseline (a : ℝ → ℝ) (l L B : ℝ) : Prop where
  inside : Icc (l-L) (l+2*L) ⊆ Ioo (0:ℝ) 1
  mono : Monotone a
  lip : ∀ y ∈ Icc (l-L) (l+2*L), ∀ z ∈ Icc (l-L) (l+2*L), |a y-a z| ≤ B*|y-z|

variable (O : Trial) (p m : Profile O.s)

def stencil (a : ℝ → ℝ) (l L δ σ : ℝ) : Prop :=
  ∀ y ∈ Icc (l-L) (l+2*L), Paper.parisiCDF p.val y =
    a y + σ*δ*L*cutShape ((y-l)/L)

def pulled (a : ℝ → ℝ) (l L : ℝ) (x : ℝ) := a (crossing O p l L x)

def readout (a : ℝ → ℝ) (l L : ℝ) := L^2 * projection (pulled O p a l L)

theorem width (h : VarianceMapDomain (atProfile O p))
    (ha : Baseline a l L B) (hs : stencil O p a l L δ σ)
    (hr : 0 < r) (hL : r ≤ L)
    (he : L * windowCost (atProfile O p) l L < r^3/8) :
    Paper.parisiCDF (imageProfile (atProfile O p)) (l+L) -
      Paper.parisiCDF (imageProfile (atProfile O p)) l ≤ 3*B*L := by
  have h₀ := hr.trans_le hL
  have left : l-L ∈ Icc (l-L) (l+2*L) := left_mem_Icc.mpr (by linarith)
  have right : l+2*L ∈ Icc (l-L) (l+2*L) := right_mem_Icc.mpr (by linarith)
  have hh {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :=
    crossingSpec O p h.1 hr hL (ha.inside.trans Ioo_subset_Icc_self) he hx
  obtain ⟨hy,ey,_⟩ := hh (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  obtain ⟨hz,ez,_⟩ := hh (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  simp only [mul_zero,add_zero,mul_one] at ey ez
  have cy := clockCDF O p h (crossing O p l L 0)
  have cz := clockCDF O p h (crossing O p l L 1)
  rw [ey] at cy
  rw [ez] at cz
  rw [cz,cy]
  refine (sub_le_sub (Paper.parisiCDF_monotone p.val hz.2)
    (Paper.parisiCDF_monotone p.val hy.1)).trans ?_
  have hl : cutShape ((l-L-l)/L) = 0 := by
    rw [show (l-L-l)/L = -1 by field_simp; ring]
    norm_num [cutShape,shapeBoundary.1,shapeBoundary.2.1]
  have hu : cutShape ((l+2*L-l)/L) = 0 := by
    rw [show (l+2*L-l)/L = 2 by field_simp; ring]
    norm_num [cutShape,shapeBoundary.1,shapeBoundary.2.1]
  rw [hs _ left,hs _ right,hl,hu,mul_zero,add_zero,add_zero]
  have ht := (le_abs_self _).trans (ha.lip _ right _ left)
  rw [abs_of_nonneg (by linarith : 0 ≤ l+2*L-(l-L))] at ht
  linarith only [ht]

theorem readoutBound (h : VarianceMapDomain (atProfile O p))
    (ha : Baseline a l L B) (hm : ShapeBound M) (hs : stencil O p a l L δ σ)
    (hr : 0 < r) (hL : r ≤ L) (hd : 0 < δ) (hσ : |σ| = 1)
    (he : L * windowCost (atProfile O p) l L < r^3/8) :
    |readout O p a l L + σ*δ*L^3*shapeEnergy| ≤
      L^2*|projection (localCDF (imageProfile (atProfile O p)) l L)| + L^2*M^2*δ*r := by
  let μ := imageProfile (atProfile O p)
  let A := localCDF μ l L
  let Y := pulled O p a l L
  have h₀ := hr.trans_le hL
  have hi : IntervalIntegrable Y volume 0 1 :=
    (ha.mono.comp (crossingMono O p l L)).intervalIntegrable
  have hp := hi.continuousOn_mul shapeCont.continuousOn
  have hi' := (localInt μ l h₀.le).continuousOn_mul shapeCont.continuousOn
  have h2 : IntervalIntegrable (fun x => shape x ^ 2) volume 0 1 :=
    (shapeCont.pow 2).intervalIntegrable _ _
  have htest : |∫ x in (0:ℝ)..1, (shape x*Y x + (σ*δ*L)*(shape x)^2) -
      shape x*A x| ≤ M^2*δ*r := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M^2*δ*r) ?_).trans (by norm_num)
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := Ioc_subset_Icc_self hx
    let y := crossing O p l L x
    obtain ⟨hy,eq,he'⟩ := crossingSpec O p h.1 hr hL (ha.inside.trans Ioo_subset_Icc_self) he hx'
    have hv : A x = a y + σ*δ*L*cutShape ((y-l)/L) := by
      change Paper.parisiCDF (imageProfile (atProfile O p)) (l+L*x) = _
      rw [← eq, clockCDF O p h]
      exact hs y hy
    have hu : |(y-l)/L-x| ≤ r/L := by
      rw [show (y-l)/L-x = (y-(l+L*x))/L by field_simp; ring,abs_div,abs_of_pos h₀]
      exact div_le_div_of_nonneg_right he' h₀.le
    have hk := (hm.lip x hx' ((y-l)/L)).trans (mul_le_mul_of_nonneg_left hu hm.pos.le)
    rw [Real.norm_eq_abs,hv, show Y x = a y by rfl,
      show shape x*a y+σ*δ*L*shape x^2-shape x*(a y+σ*δ*L*cutShape ((y-l)/L)) =
        -(shape x*σ*δ*L)*(cutShape ((y-l)/L)-shape x) by ring,
      abs_mul, abs_neg,abs_mul,abs_mul,abs_mul,hσ,abs_of_pos hd,abs_of_pos h₀,mul_one]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hm.size x hx') hd.le) h₀.le) hk (abs_nonneg _)
      (mul_nonneg (mul_nonneg hm.pos.le hd.le) h₀.le)).trans ?_
    exact le_of_eq (by field_simp)
  rw [intervalIntegral.integral_sub (hp.add (h2.const_mul _)) hi',
      intervalIntegral.integral_add hp (h2.const_mul _),intervalIntegral.integral_const_mul] at htest
  have hh := mul_le_mul_of_nonneg_left htest (sq_nonneg L)
  rw [← abs_of_nonneg (sq_nonneg L),← abs_mul] at hh
  simp only [abs_of_nonneg (sq_nonneg L)] at hh
  have hz := abs_add_le (L^2*projection A)
    (L^2*(projection Y + σ*δ*L*shapeEnergy - projection A))
  rw [abs_mul (L^2) (projection A),abs_of_nonneg (sq_nonneg L)] at hz
  refine (le_of_eq ?_).trans (hz.trans (add_le_add le_rfl (hh.trans_eq (by ring))))
  change |L^2*projection Y + σ*δ*L^3*shapeEnergy| = _
  congr 1
  ring

theorem readoutChange (hρ : 0 < O.ρ) (ha : Baseline a l L B)
    (hB : 0 ≤ B) (hm : ShapeBound M)
    (hr : 0 < r) (hL : r ≤ L)
    (hp : L * windowCost (atProfile O p) l L < r^3/8)
    (hn : L * windowCost (atProfile O m) l L < r^3/8) :
    |readout O p a l L - readout O m a l L| ≤
      L^2*(M*B) * clockChange O p m (window l L) := by
  have hM := hm.pos
  have hc (q : Profile O.s) : IntervalIntegrable (crossing O q l L) volume 0 1 :=
    (crossingMono O q l L).intervalIntegrable
  have hi (q : Profile O.s) : IntervalIntegrable (fun x => shape x * pulled O q a l L x)
      volume 0 1 := (ha.mono.comp (crossingMono O q l L)).intervalIntegrable.continuousOn_mul
        shapeCont.continuousOn
  unfold readout projection
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg L),mul_assoc (L^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← intervalIntegral.integral_sub (hi p) (hi m),← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (crossingArea O p m hρ l (hr.trans_le hL))
    (mul_nonneg hM.le hB))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun x hx => ?_)
    (((hc p).sub (hc m)).abs.const_mul _)
  have hx' := Ioc_subset_Icc_self hx
  have hyp := (crossingSpec O p hρ hr hL (ha.inside.trans Ioo_subset_Icc_self) hp hx').1
  have hym := (crossingSpec O m hρ hr hL (ha.inside.trans Ioo_subset_Icc_self) hn hx').1
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul (hm.size x hx') (ha.lip _ hyp _ hym) (abs_nonneg _) hM.le

end
end SKSharp
