module
public import Risk

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Risk
noncomputable section

variable {Ω ι : Type*} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f Y : Ω → ℝ}

def Separates (P : Measure Ω) (G H : MeasurableSpace Ω) (f : Ω → ℝ) (T : ℝ) :=
  ∀ l h : ℝ, l < h → ∀ᵐ ω ∂P,
    condExp (m₀ := m) G P (affinity (m := m) P H f l h) ω ≤ Real.exp (-T * (h-l)^2 / 8)

structure Tests (P : Measure Ω) (G : MeasurableSpace Ω) (f : Ω → ℝ)
    (F : ι → MeasurableSpace Ω) (T : ι → ℝ) : Prop where
  meas : Measurable[m] f
  bounded : ∀ᵐ ω ∂P, |f ω| ≤ 1
  earlier : ∀ i, G ≤ F i
  ambient : ∀ i, F i ≤ m
  cut : ∀ i, ∃ j, F j ≤ F i ∧ T j = 2*T i/3 ∧ Separates (m := m) P (F j) (F i) f (T i/3)

variable {F : ι → MeasurableSpace Ω} {T : ι → ℝ}

def price (t d : ℝ) := Real.exp (-t*d^2/24)

theorem priceStep {t d : ℝ} (h : price t d ≤ 1/9) :
    price (2*t/3) (3*d/2) ≤ price t d / 3 ∧
    price (2*t/3) (3*d/2) ≤ 1/9 := by
  have hh : Real.exp (-t*d^2/48) ≤ 1/3 := by
    have he : Real.exp (-t*d^2/48)^2 = price t d := by
      rw [sq,← Real.exp_add,price]
      congr 1
      ring
    nlinarith only [he,h]
  have hu : price (2*t/3) (3*d/2) = price t d * Real.exp (-t*d^2/48) := by
    unfold price
    rw [← Real.exp_add]
    congr 1
    ring
  have hn : 0 ≤ price t d := (Real.exp_pos _).le
  have hs := mul_le_mul_of_nonneg_left hh hn
  constructor <;> linarith only [h,hu,hs]

theorem estimate (S : Tests P G f F T) (n : ℕ) {d B : ℝ} (i : ι)
    (hd : 0 < d) (ht : 1 ≤ (3/2:ℝ)^n*d) (hp : price (T i) d ≤ 1/9)
    (h : Dominated P (F i) f Y d B) :
    ∀ᵐ ω ∂P, P[Y|G] ω ≤ B + 2*d*price (T i) d := by
  have hf := Integrable.of_bound S.meas.aestronglyMeasurable 1 S.bounded
  induction n generalizing i B d with
  | zero =>
    simp only [pow_zero,one_mul] at ht
    have h₀ : loss f d 0 =ᵐ[P] 0 := by
      filter_upwards [S.bounded] with ω hw
      simpa only [loss,sub_zero,Pi.zero_apply] using max_eq_right (sub_nonpos.mpr (hw.trans ht))
    have h₁ : P[loss f d 0|F i] =ᵐ[P] 0 := (condExp_congr_ae h₀).trans (Filter.EventuallyEq.of_eq condExp_zero)
    have h₂ : P[Y|F i] ≤ᵐ[P] fun _ => B := by
      filter_upwards [h 0,h₁] with ω hw hx
      simpa only [hx,Pi.zero_apply,zero_add] using hw
    filter_upwards [condExp_mono (m := G) integrable_condExp (integrable_const B) h₂,
      condExp_condExp_of_le (μ := P) (f := Y) (S.earlier i) (S.ambient i)]
      with ω hw hx
    rw [hx,condExp_const ((S.earlier i).trans (S.ambient i))] at hw
    exact hw.trans (le_add_of_nonneg_right (by unfold price; positivity))
  | succ n ih =>
    obtain ⟨j,hj,hT,hj'⟩ := S.cut i
    have ha (c : ℝ) : ∀ᵐ ω ∂P,
        P[affinity P (F i) f (c-d/2) (c+d/2)|F j] ω ≤ price (T i) d := by
      have he : -(T i/3)*((c+d/2)-(c-d/2))^2/8 = -T i*d^2/24 := by ring
      simpa only [he,price] using hj' (c-d/2) (c+d/2) (by linarith)
    have hh := step hf S.meas (S.ambient i) hj hd.le h ha
    have ht' : 1 ≤ (3/2:ℝ)^n*(3*d/2) := by rw [pow_succ] at ht; linarith only [ht]
    have hp' := priceStep hp
    rw [← hT] at hp'
    filter_upwards [ih j (by positivity) ht' hp'.2 hh] with ω hw
    linarith only [hw,mul_le_mul_of_nonneg_left hp'.1 hd.le]

theorem prediction (S : Tests P G f F T) (i : ι) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂P, P[flag {z | x < |f z - P[f|F i] z|}|G] ω ≤
      9 * Real.exp (-T i*x^2/216) := by
  let d := x/3
  have hd : 0 < d := by unfold d; positivity
  have he : 3*d = x := by unfold d; ring
  have hl : price (T i) d = Real.exp (-T i*x^2/216) := by
    unfold price d
    congr 1
    ring
  rw [← hl,← he]
  change ∀ᵐ ω ∂P, P[failure P (F i) f d|G] ω ≤ 9*price (T i) d
  by_cases hp : price (T i) d ≤ 1/9
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/d) (show (1:ℝ)<3/2 by norm_num)
    have ht := (div_lt_iff₀ hd).mp hn
    have hf := Integrable.of_bound S.meas.aestronglyMeasurable 1 S.bounded
    have hh := initial (S.ambient i) hf S.meas hd.le
    filter_upwards [estimate S n i hd ht.le hp hh,condExp_smul (d/2) (failure P (F i) f d) G]
      with ω hw hs
    rw [hs,Pi.smul_apply,smul_eq_mul] at hw
    have ht' : 0 ≤ price (T i) d := (Real.exp_pos _).le
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [hw,mul_nonneg hd.le ht']
  filter_upwards [probBounds (G := G) {z | 3*d < |f z - P[f|F i] z|}] with ω hw
  exact hw.2.trans (by linarith)

end
end SKSharp.Risk
