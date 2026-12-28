module
public import Oscillation

@[expose] public section

open MeasureTheory Set SKUpper HexagonPaper
open scoped Classical

namespace SKSharp
noncomputable section

variable {l L r K h P : ℝ} {f d φ E : ℝ → ℝ}

def cellAbs (l L : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in l..l+L, |f x|

theorem cellAbs_nonneg (hL : 0 ≤ L) (f : ℝ → ℝ) : 0 ≤ cellAbs l L f :=
  intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => abs_nonneg _)

structure CellDerivativeBounds (f d φ : ℝ → ℝ) (l L r K P : ℝ) : Prop where
  displacement : ∀ x ∈ Icc l (l+L), |φ x-x| ≤ K*r
  derivative : ∀ x ∈ Icc (l-K*r) (l+L+K*r), HasDerivAt f (d x) x
  lip : ∀ x ∈ Icc (l-K*r) (l+L+K*r), ∀ y ∈ Icc (l-K*r) (l+L+K*r),
    |d y-d x| ≤ P*|y-x|

private theorem meanChord {a b x y : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ z ∈ uIcc x y, f y-f x = d z*(y-x) := by
  have aux {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (h : u < v) :
      ∃ z ∈ Icc u v, f v-f u = d z*(v-u) := by
    have hsub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d h
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
    exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with he|rfl|he
  · rw [uIcc_of_le he.le]
    exact aux hx hy he
  · exact ⟨x,by simp,by simp⟩
  · rw [uIcc_of_ge he.le]
    obtain ⟨z,hz,heq⟩ := aux hy hx he
    exact ⟨z,hz,by linarith only [heq]⟩

private theorem segmentDiff {x y z : ℝ} (hz : z ∈ uIcc x y) :
    |z-x| ≤ |y-x| ∧ |z-y| ≤ |y-x| := by
  rcases le_total x y with hxy|hyx
  · rw [uIcc_of_le hxy] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg (sub_nonneg.mpr hz.1),
      abs_of_nonpos (sub_nonpos.mpr hz.2)]
    exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
  · rw [uIcc_of_ge hyx] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hyx),abs_of_nonpos (sub_nonpos.mpr hz.2),
      abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

private theorem cellTube (hKr : 0 ≤ K*r) :
    Icc l (l+L) ⊆ Icc (l-K*r) (l+L+K*r) :=
  Icc_subset_Icc (by linarith) (by linarith)

namespace CellDerivativeBounds

variable (c : CellDerivativeBounds f d φ l L r K P) (hKr : 0 ≤ K*r) (hP : 0 ≤ P)

include c in
private theorem image {x : ℝ} (hx : x ∈ Icc l (l+L)) :
    φ x ∈ Icc (l-K*r) (l+L+K*r) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (c.displacement x hx)
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

include c hKr in
private theorem continuousResponse : ContinuousOn f (Icc l (l+L)) :=
  fun x hx => (c.derivative x (cellTube hKr hx)).continuousAt.continuousWithinAt

include c hP in
private theorem continuousDerivative (hφ : Continuous φ) :
    ContinuousOn (fun x => d (φ x)) (Icc l (l+L)) := by
  have hl : LipschitzOnWith (Real.toNNReal P) d (Icc (l-K*r) (l+L+K*r)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hP]
    exact c.lip y hy x hx
  exact hl.continuousOn.comp hφ.continuousOn (fun _ hx => c.image hx)

include c hKr hP in
theorem defectAt {x : ℝ} (hx : x ∈ Icc l (l+L))
    (he : |f (φ x)+E x| ≤ K*r^3) :
    |f x+E x| ≤ K*r^3+(K*r)^2*P + K*r*|d (φ x)| := by
  have hx' := cellTube hKr hx
  have hy' := c.image hx
  obtain ⟨z,hz,heq⟩ := meanChord c.derivative hx' hy'
  have hz' : z ∈ Icc (l-K*r) (l+L+K*r) := by
    rcases le_total x (φ x) with hxy|hyx
    · rw [uIcc_of_le hxy] at hz
      exact ⟨hx'.1.trans hz.1,hz.2.trans hy'.2⟩
    · rw [uIcc_of_ge hyx] at hz
      exact ⟨hy'.1.trans hz.1,hz.2.trans hx'.2⟩
  have hnear := c.displacement x hx
  have hder := (c.lip _ hy' _ hz').trans (mul_le_mul_of_nonneg_left
    ((segmentDiff hz).2.trans hnear) hP)
  have hzNorm := (abs_sub_abs_le_abs_sub (d z) (d (φ x))).trans hder
  have hstep : |f (φ x) - f x| ≤ (|d (φ x)|+P*(K*r))*(K*r) := by
    rw [heq,abs_mul]
    exact mul_le_mul (by linarith only [hzNorm]) hnear (abs_nonneg _) (by positivity)
  calc
    _ = |(f (φ x)+E x)-(f (φ x)-f x)| := by ring_nf
    _ ≤ |f (φ x)+E x| + |f (φ x)-f x| := abs_sub _ _
    _ ≤ _ := (add_le_add he hstep).trans_eq (by ring)

include c hKr hP in
private theorem slopeAt {x y : ℝ} (hx : x ∈ Icc l (l+L)) (hy : y ∈ Icc l (l+L))
    (hh : 0 < h) (hxy : |y-x| = h) (a : ℝ) :
    |d (φ x)| ≤ (|f x+a|+|f y+a|)/h + P*(h+K*r) := by
  have hx' := cellTube hKr hx
  have hy' := cellTube hKr hy
  obtain ⟨z,hz,heq⟩ := meanChord c.derivative hx' hy'
  have hz' : z ∈ Icc (l-K*r) (l+L+K*r) := by
    rcases le_total x y with hxy|hyx
    · rw [uIcc_of_le hxy] at hz
      exact ⟨hx'.1.trans hz.1,hz.2.trans hy'.2⟩
    · rw [uIcc_of_ge hyx] at hz
      exact ⟨hy'.1.trans hz.1,hz.2.trans hx'.2⟩
  have hdist : |φ x-z| ≤ h+K*r := calc
    _ = |(φ x-x)-(z-x)| := by ring_nf
    _ ≤ |φ x-x|+|z-x| := abs_sub _ _
    _ ≤ K*r+|y-x| := add_le_add (c.displacement x hx) (segmentDiff hz).1
    _ = h+K*r := by rw [hxy,add_comm]
  have hLip := (c.lip z hz' _ (c.image hx)).trans (mul_le_mul_of_nonneg_left hdist hP)
  have hSlope : |d z| ≤ (|f x+a|+|f y+a|)/h := by
    apply (le_div_iff₀ hh).mpr
    rw [← hxy,← abs_mul,← heq]
    exact (le_of_eq (by rw [add_sub_add_right_eq_sub])).trans
      ((abs_sub (f y+a) (f x+a)).trans_eq (add_comm _ _))
  exact (le_of_eq (by rw [sub_add_cancel])).trans
    ((abs_add_le (d (φ x)-d z) (d z)).trans
      ((add_le_add hLip hSlope).trans_eq (add_comm _ _)))

include c hKr hP in
theorem cellSlope (hφ : Continuous φ) (hh : 0 < h) (hcap : 2*h ≤ L) (a : ℝ) :
    cellAbs l L (d ∘ φ) ≤ 3*cellAbs l L (fun x => f x+a)/h + P*(h+K*r)*L := by
  let m := l+L/2
  let F := fun x => |f x+a|
  let H := fun x => |d (φ x)|
  let Q := P*(h+K*r)
  have hm₁ : l ≤ m := by unfold m; linarith
  have hm₂ : m ≤ l+L := by unfold m; linarith
  have hcF : ContinuousOn F (Icc l (l+L)) :=
    (c.continuousResponse hKr |>.add continuousOn_const).abs
  have hcH : ContinuousOn H (Icc l (l+L)) := (c.continuousDerivative hP hφ).abs
  have hFI := hcF.intervalIntegrable_of_Icc (μ := volume) (hm₁.trans hm₂)
  have hsubs₁ : Icc l m ⊆ Icc l (l+L) := Icc_subset_Icc le_rfl hm₂
  have hsubs₂ : Icc m (l+L) ⊆ Icc l (l+L) := Icc_subset_Icc hm₁ le_rfl
  have hshift₁ (x : ℝ) (hx : x ∈ Icc l m) : x+h ∈ Icc l (l+L) :=
    ⟨by linarith [hx.1],by linarith [hx.2,show m = l+L/2 by rfl]⟩
  have hshift₂ (x : ℝ) (hx : x ∈ Icc m (l+L)) : x-h ∈ Icc l (l+L) :=
    ⟨by linarith [hx.1,show m = l+L/2 by rfl],by linarith [hx.2]⟩
  have hi₁ := (hcF.mono hsubs₁).intervalIntegrable_of_Icc (μ := volume) hm₁
  have hi₂ := (hcF.mono hsubs₂).intervalIntegrable_of_Icc (μ := volume) hm₂
  have hj₁ : IntervalIntegrable (fun x => F (x+h)) volume l m :=
    (hcF.comp (by fun_prop) hshift₁).intervalIntegrable_of_Icc (μ := volume) hm₁
  have hj₂ : IntervalIntegrable (fun x => F (x-h)) volume m (l+L) :=
    (hcF.comp (by fun_prop) hshift₂).intervalIntegrable_of_Icc (μ := volume) hm₂
  have hb₁ := intervalIntegral.integral_mono_on hm₁
    ((hcH.mono hsubs₁).intervalIntegrable_of_Icc (μ := volume) hm₁)
    (((hi₁.add hj₁).div_const h).add intervalIntegrable_const) (f := H)
    (g := fun x => (F x+F (x+h))/h+Q) (fun x hx =>
      c.slopeAt hKr hP (hsubs₁ hx) (hshift₁ _ hx) hh (by rw [add_sub_cancel_left,abs_of_pos hh]) a)
  have hb₂ := intervalIntegral.integral_mono_on hm₂
    ((hcH.mono hsubs₂).intervalIntegrable_of_Icc (μ := volume) hm₂)
    (((hi₂.add hj₂).div_const h).add intervalIntegrable_const) (f := H)
    (g := fun x => (F x+F (x-h))/h+Q) (fun x hx =>
      c.slopeAt hKr hP (hsubs₂ hx) (hshift₂ _ hx) hh
        (by rw [show x-h-x = -h by ring,abs_neg,abs_of_pos hh]) a)
  rw [intervalIntegral.integral_add ((hi₁.add hj₁).div_const _) intervalIntegrable_const,
    intervalIntegral.integral_div,intervalIntegral.integral_add hi₁ hj₁,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_comp_add_right] at hb₁
  rw [intervalIntegral.integral_add ((hi₂.add hj₂).div_const _) intervalIntegrable_const,
    intervalIntegral.integral_div,intervalIntegral.integral_add hi₂ hj₂,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_comp_sub_right] at hb₂
  have hu₁ := intervalIntegral.integral_mono_interval (show l ≤ l+h by linarith)
    (show l+h ≤ m+h by linarith) (show m+h ≤ l+L by unfold m; linarith)
    (.of_forall fun x => show 0 ≤ F x from abs_nonneg _) hFI
  have hu₂ := intervalIntegral.integral_mono_interval (show l ≤ m-h by unfold m; linarith)
    (sub_le_sub_right hm₂ h) (show l+L-h ≤ l+L by linarith)
    (.of_forall fun x => show 0 ≤ F x from abs_nonneg _) hFI
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hsplitH := intervalIntegral.integral_add_adjacent_intervals
    ((hcH.mono hsubs₁).intervalIntegrable_of_Icc (μ := volume) hm₁)
    ((hcH.mono hsubs₂).intervalIntegrable_of_Icc (μ := volume) hm₂)
  change (∫ x in l..l+L, H x) ≤ 3*(∫ x in l..l+L, F x)/h + Q*L
  rw [← hsplitH]
  have hb := add_le_add hb₁ hb₂
  have hu := (div_le_div_of_nonneg_right hu₁ hh.le)
  have hv := (div_le_div_of_nonneg_right hu₂ hh.le)
  simp only [add_div] at hb
  have he : (∫ x in l..m, F x)/h + (∫ x in m..l+L, F x)/h =
      (∫ x in l..l+L, F x)/h := by rw [← add_div, hsplitF]
  rw [mul_div_assoc]
  linarith only [hb,hu,hv,he]

include c hKr hP in
theorem cellResponse (hφ : Continuous φ) (hL : 0 < L) (hE : ContinuousOn E (Icc l (l+L)))
    (he : ∀ x ∈ Icc l (l+L), |f (φ x)+E x| ≤ K*r^3) (a : ℝ) :
    cellAbs l L (fun x => f x+a) ≤ cellAbs l L (fun x => E x-a) +
      (K*r^3+(K*r)^2*P)*L + K*r*cellAbs l L (d ∘ φ) := by
  have hl : l ≤ l+L := by linarith
  have hF : IntervalIntegrable (fun x => |f x+a|) volume l (l+L) :=
    ((c.continuousResponse hKr).add (continuousOn_const (c := a))).abs.intervalIntegrable_of_Icc hl
  have hE' : IntervalIntegrable (fun x => |E x-a|) volume l (l+L) :=
    (hE.sub (continuousOn_const (c := a))).abs.intervalIntegrable_of_Icc hl
  have hD := (c.continuousDerivative hP hφ).abs.intervalIntegrable_of_Icc (μ := volume) hl
  have hConst := intervalIntegrable_const (μ := volume) (a := l) (b := l+L)
    (c := K*r^3+(K*r)^2*P)
  have hc := intervalIntegral.integral_mono_on hl hF
    ((hE'.add hConst).add (hD.const_mul (K*r))) (fun x hx => by
      have hu := abs_sub (f x+E x) (E x-a)
      rw [show f x+E x-(E x-a) = f x+a by ring] at hu
      exact hu.trans ((add_le_add (c.defectAt hKr hP hx (he x hx)) le_rfl).trans_eq (by ring)))
  rw [intervalIntegral.integral_add (hE'.add hConst) (hD.const_mul _),
    intervalIntegral.integral_add hE' hConst,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hc
  exact hc.trans_eq (by
    simp only [cellAbs, Function.comp_apply]
    ring)

end CellDerivativeBounds

theorem closeWholeCells {ι : Type*} (S : Finset ι) (left a : ι → ℝ)
    (hK : 1 ≤ K) (hr : 0 < r) (hL : 24*K^2*r ≤ L) (hcover : (S.card:ℝ)*L ≤ 1)
    (hφ : Continuous φ) (hE : ∀ i ∈ S, ContinuousOn E (Icc (left i) (left i+L)))
    (hc : ∀ i ∈ S, CellDerivativeBounds f d φ (left i) L r K
      (K*(r+cellAbs (left i) L (fun x => f x+a i)/L^3)))
    (hres : ∀ i ∈ S, ∀ x ∈ Icc (left i) (left i+L), |f (φ x)+E x| ≤ K*r^3)
    (hL8 : (∑ i ∈ S, cellAbs (left i) L (fun x => E x-a i)) ≤
      K*r^3 + K*r*(∑ i ∈ S, cellAbs (left i) L (d ∘ φ))) :
    (∑ i ∈ S, cellAbs (left i) L (fun x => f x+a i)) ≤ (8*K+108*K^3)*r^3 := by
  let z (i : ι) := cellAbs (left i) L (fun x => f x+a i)
  let w (i : ι) := cellAbs (left i) L (d ∘ φ)
  let e (i : ι) := cellAbs (left i) L (fun x => E x-a i)
  let p (i : ι) := K*(r+z i/L^3)
  let Z := ∑ i ∈ S, z i
  let W := ∑ i ∈ S, w i
  let Q := ∑ i ∈ S, p i*L
  let h := 12*K*r
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hKr : 0 ≤ K*r := by positivity
  have hL' : 0 < L := (show 0 < 24*K^2*r by positivity).trans_le hL
  have hh : 0 < h := by unfold h; positivity
  have hK2 : K ≤ K^2 := by nlinarith only [mul_nonneg hK'.le (sub_nonneg.mpr hK)]
  have hhL : 2*h ≤ L := by
    unfold h
    calc
      _ = 24*K*r := by ring
      _ ≤ 24*K^2*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK2 (by norm_num)) hr.le
      _ ≤ _ := hL
  have hz (i : ι) : 0 ≤ z i := cellAbs_nonneg hL'.le _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => hz i
  have hp (i : ι) : 0 ≤ p i :=
    mul_nonneg hK'.le (add_nonneg hr.le (div_nonneg (hz i) (by positivity)))
  have hQ : Q ≤ K*r+K*(Z/L^2) := by
    calc
      _ = (S.card:ℝ)*L*(K*r)+K*(Z/L^2) := by
        unfold Q Z
        have heq (i : ι) : p i*L = L*(K*r)+K*(z i/L^2) := by
          unfold p
          field_simp
        simp_rw [heq,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
          ← Finset.sum_div]
        ring
      _ ≤ _ := add_le_add (mul_le_of_le_one_left hKr hcover) le_rfl
  have h1 : Z ≤ 2*K*r^3+(K*r)^2*Q+2*(K*r)*W := by
    calc
      _ ≤ ∑ i ∈ S, (e i + (K*r^3+(K*r)^2*p i)*L+K*r*w i) :=
        Finset.sum_le_sum fun i hi =>
          (hc i hi).cellResponse hKr (hp i) hφ hL' (hE i hi) (hres i hi) _
      _ = (∑ i ∈ S, e i)+(S.card:ℝ)*L*(K*r^3)+(K*r)^2*Q+K*r*W := by
        simp_rw [add_mul,add_assoc (e _) _,mul_assoc ((K*r)^2) _ L,
          Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
        unfold Q W
        ring
      _ ≤ _ := by
        have hc' := mul_le_of_le_one_left (show 0 ≤ K*r^3 by positivity) hcover
        change ∑ i ∈ S, e i ≤ K*r^3 + K*r*W at hL8
        linarith only [hL8,hc']
  have h2 : W ≤ 3*Z/h+(h+K*r)*Q := by
    calc
      _ ≤ ∑ i ∈ S, (3*z i/h+p i*(h+K*r)*L) :=
        Finset.sum_le_sum fun i hi => (hc i hi).cellSlope hKr (hp i) hφ hh hhL _
      _ = _ := by
        simp_rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
          show ∀ i, p i*(h+K*r)*L = (h+K*r)*(p i*L) from fun _ => by ring,
          ← Finset.mul_sum]
        rfl
  have h3 : Z ≤ (2*K+27*K^3)*r^3 + Z/2 + (27*K^3*r^2/L^2)*Z := by
    refine h1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_)
    have hscale : 2*(K*r)*(3*Z/h) = Z/2 := by
      unfold h
      field_simp
      ring
    rw [mul_add,hscale]
    have hcoef : (K*r)^2 + 2*(K*r)*((h+K*r)) = 27*K^2*r^2 := by unfold h; ring
    have heq₁ : 2*K*r^3+(K*r)^2*Q+(Z/2+2*(K*r)*((h+K*r)*Q)) =
        2*K*r^3+Z/2+((K*r)^2+2*(K*r)*(h+K*r))*Q := by ring
    rw [heq₁,hcoef]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ (by positivity))).trans_eq (by ring)
  have h4 : 27*K^3*r^2/L^2 ≤ 1/4 := by
    have heq : (24*K^2*r)^2 = 576*K^4*r^2 := by ring
    have hl := pow_le_pow_left₀ (show 0 ≤ 24*K^2*r by positivity) hL 2
    rw [heq] at hl
    have hk := mul_le_mul_of_nonneg_left hK (show 0 ≤ K^3*r^2 by positivity)
    apply (div_le_iff₀ (sq_pos_of_pos hL')).mpr
    nlinarith only [hl,hk,show 0 ≤ K^3*r^2 by positivity]
  have h5 := mul_le_mul_of_nonneg_right h4 hZ
  change Z ≤ (8*K+108*K^3)*r^3
  linarith only [h3,h5]

theorem cellAbsMajority {n : ℕ} (S : Finset (Fin n)) (left a : Fin n → ℝ)
    (P : Fin n → Prop) {T : ℝ} (hL : 0 < L) (hT : 0 < T) (hS : 7*n < 8*S.card)
    (hsum : 8*(∑ i ∈ S, cellAbs (left i) L (fun x => f x+a i)) ≤ n*L*T)
    (hgood : ∀ i ∈ S, cellAbs (left i) L (fun x => f x+a i) ≤ L*T → P i) :
    3*n < 4*(Finset.univ.filter P).card := by
  let z (i : Fin n) := cellAbs (left i) L (fun x => f x+a i)
  let bad := S.filter (fun i => L*T < z i)
  have hbad : (bad.card:ℝ)*(L*T) ≤ ∑ i ∈ S, z i := by
    calc
      _ = ∑ _i ∈ bad, L*T := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, z i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        cellAbs_nonneg hL.le _
  have hcount : 8*bad.card ≤ n := by
    have hu : (8:ℝ)*bad.card ≤ n := by
      apply le_of_mul_le_mul_right _ (mul_pos hL hT)
      change 8*(∑ i ∈ S, z i) ≤ _ at hsum
      linarith only [hsum,hbad]
    exact_mod_cast hu
  have hsub : S ⊆ Finset.univ.filter P ∪ bad := by
    intro i hi
    rcases le_or_gt (z i) (L*T) with hg|hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgood i hi hg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hb⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end
end SKSharp
