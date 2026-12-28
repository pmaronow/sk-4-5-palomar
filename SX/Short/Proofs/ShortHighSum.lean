module
public import SX.Short.Statements.Higher

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open UpperFlank BudgetScale Heat Heat.Placement Heat.Sites Heat.MarkedNames
  Heat.Cubic History Cavity

private theorem high_list_abs_add {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f g : T → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    UpperFlank.listAbs μ (fun z => f z + g z) ≤
      UpperFlank.listAbs μ f + UpperFlank.listAbs μ g := by
  unfold UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hf.abs.add hg.abs) (.of_forall fun z => abs_add_le _ _)

private theorem high_list_abs_congr {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f g : T → ℝ} (h : f =ᵐ[μ] g) :
    UpperFlank.listAbs μ f = UpperFlank.listAbs μ g := by
  unfold UpperFlank.listAbs
  exact integral_congr_ae (h.mono fun _ hz => by simp [hz])

private theorem high_list_abs_const_mul {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (c : ℝ) (f : T → ℝ) :
    UpperFlank.listAbs μ (fun z => c * f z) = |c| * UpperFlank.listAbs μ f := by
  unfold UpperFlank.listAbs
  simp only [abs_mul]
  rw [integral_const_mul]

private theorem high_cost_zero {T : Type*} [MeasurableSpace T]
    (μ : Measure T) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun _ : T => (0:ℝ)) μ ∧ UpperFlank.listAbs μ (fun _ => (0:ℝ)) ≤ B := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  unfold UpperFlank.listAbs
  simpa using hB

private theorem high_cost_list {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    (g : ι → T → ℝ) (B : ℝ) (L : List ι)
    (h : ∀ i ∈ L, Integrable (g i) μ ∧ UpperFlank.listAbs μ (g i) ≤ B) :
    Integrable (fun z => (L.map fun i => g i z).sum) μ ∧
      UpperFlank.listAbs μ (fun z => (L.map fun i => g i z).sum) ≤ (L.length:ℝ)*B := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
      exact high_cost_zero μ le_rfl
  | cons i L ih =>
      have hi := h i (by simp)
      have hL := ih (fun j hj => h j (by simp [hj]))
      have heq : (fun z => ((i::L).map fun j => g j z).sum) =
          fun z => g i z + (L.map fun j => g j z).sum := by
        funext z
        simp
      rw [heq]
      refine ⟨hi.1.add hL.1, ?_⟩
      calc
        UpperFlank.listAbs μ (fun z => g i z + (L.map fun j => g j z).sum)
            ≤ UpperFlank.listAbs μ (g i) +
                UpperFlank.listAbs μ (fun z => (L.map fun j => g j z).sum) :=
              high_list_abs_add hi.1 hL.1
        _ ≤ B + (L.length:ℝ)*B := add_le_add hi.2 hL.2
        _ = ((i::L).length:ℝ)*B := by simp; ring

private theorem high_cost_const_mul {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f : T → ℝ} {B c : ℝ}
    (h : Integrable f μ ∧ UpperFlank.listAbs μ f ≤ B) :
    Integrable (fun z => c*f z) μ ∧
      UpperFlank.listAbs μ (fun z => c*f z) ≤ |c| * B := by
  refine ⟨h.1.const_mul c, ?_⟩
  rw [high_list_abs_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg c)

private theorem high_list_sum_sub {α : Type*} (f g : α → ℝ) (L : List α) :
    (L.map f).sum - (L.map g).sum = (L.map fun i => f i-g i).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]

private theorem high_panel_difference {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h)
    (G : JointTest h x.D.N) :
    c.total f t G c.live - c.total f t G (fun R => c.live R ∧ c.allFree R) =
      ((f.Q.alpha/2)^a/(a.factorial:ℝ)) *
        (c.rs.map fun R => if c.mixed R then c.term f R t G else 0).sum := by
  unfold ShortPanel.total
  rw [← mul_sub]
  apply congrArg (fun z : ℝ => ((f.Q.alpha/2)^a/(a.factorial:ℝ))*z)
  rw [high_list_sum_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  by_cases hL : c.live R <;> by_cases hF : c.allFree R <;>
    simp [ShortPanel.mixed, hR, hL, hF]

private theorem short_high_width_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    (f : ShortFrame x) :
    x.W^3 + x.W*(x.star^2+x.r^12) ≤ 3*x.D.β^2*x.A^4/x.M := by
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hr1 : x.r ≤ 1 := radius_le x.D.positiveSize
  have hA : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := zero_lt_one.trans_le hA
  have hβ : 0 < x.D.β := x.D.positiveBeta
  have hM : x.M = x.D.β^2*x.A/x.r^3 := by
    simpa [ShortCase.M, ShortCase.A, ShortCase.r] using
      (UpperFlank.physical_clockMass (D := x.D) x.D.positiveSize
        (rfl : x.D.N = x.D.N))
  have hW : x.W ≤ x.r*x.A := by
    unfold ShortCase.W UpperFlank.width
    apply mul_le_mul_of_nonneg_left _ hr.le
    calc
      x.A^(89/100:ℝ) ≤ x.A^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = x.A := Real.rpow_one _
  have hW0 : 0 ≤ x.W := by
    unfold ShortCase.W UpperFlank.width
    positivity
  have hstar0 : 0 ≤ x.star := by
    unfold ShortCase.star
    positivity
  have hstar : x.star ≤ x.r := by
    unfold ShortCase.star
    have hn : x.A^(-(1/3:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
    calc
      x.r*x.A^(-(1/3:ℝ)) ≤ x.r*1 := mul_le_mul_of_nonneg_left hn hr.le
      _ = x.r := by ring
  have hstar2 : x.star^2 ≤ x.r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hstar) (add_nonneg hr.le hstar0)]
  have hA2r : x.A*x.r^2 ≤ 1 := by
    have hρ : x.D.ρ ≤ 1 := f.ht.2.le
    have hden : SKUpper.hardStart x.D.N = x.r^2 := rfl
    have hAeq : x.A = x.D.ρ/x.r^2 := by
      simp [ShortCase.A, ShortCase.r, hden]
    rw [hAeq]
    calc
      (x.D.ρ/x.r^2)*x.r^2 = x.D.ρ := by
        field_simp [ne_of_gt (sq_pos_of_pos hr)]
      _ ≤ 1 := hρ
  have hA2r0 : 0 ≤ x.A*x.r^2 := mul_nonneg hA0.le (sq_nonneg _)
  have hr6 : x.r^6 ≤ 1 := by
    exact pow_le_one₀ hr.le hr1
  have hsmall : x.r^10*x.A^2 ≤ 1 := by
    have he : x.r^10*x.A^2 = (x.A*x.r^2)^2*x.r^6 := by ring
    have hsq : (x.A*x.r^2)^2 ≤ 1 := by
      nlinarith [mul_nonneg hA2r0 (sub_nonneg.mpr hA2r)]
    rw [he]
    calc
      (x.A*x.r^2)^2*x.r^6 ≤ 1*1 :=
        mul_le_mul hsq hr6 (by positivity) (by norm_num)
      _ = 1 := by ring
  have hT1 : x.W^3 ≤ x.D.β^2*x.A^4/x.M := by
    have hpow : x.W^3 ≤ (x.r*x.A)^3 := pow_le_pow_left₀ hW0 hW 3
    have heq : (x.r*x.A)^3 = x.D.β^2*x.A^4/x.M := by
      rw [hM]
      field_simp [ne_of_gt hβ, ne_of_gt hA0, ne_of_gt hr]
    exact hpow.trans_eq heq
  have hT2 : x.W*x.star^2 ≤ x.D.β^2*x.A^2/x.M := by
    have hprod : x.W*x.star^2 ≤ x.r^3*x.A := by
      calc
        x.W*x.star^2 ≤ (x.r*x.A)*x.r^2 :=
          mul_le_mul hW hstar2 (sq_nonneg _) (mul_nonneg hr.le hA0.le)
        _ = x.r^3*x.A := by ring
    have heq : x.r^3*x.A = x.D.β^2*x.A^2/x.M := by
      rw [hM]
      field_simp [ne_of_gt hβ, ne_of_gt hA0, ne_of_gt hr]
    exact hprod.trans_eq heq
  have hT3 : x.W*x.r^12 ≤ x.D.β^2/x.M := by
    have hprod : x.W*x.r^12 ≤ x.r^13*x.A := by
      calc
        x.W*x.r^12 ≤ (x.r*x.A)*x.r^12 :=
          mul_le_mul_of_nonneg_right hW (pow_nonneg hr.le 12)
        _ = x.r^13*x.A := by ring
    have htarget : x.D.β^2/x.M = x.r^3/x.A := by
      rw [hM]
      field_simp [ne_of_gt hβ, ne_of_gt hA0, ne_of_gt hr]
    rw [htarget]
    have he : x.r^13*x.A*x.A = x.r^3*(x.r^10*x.A^2) := by ring
    apply (le_div_iff₀ hA0).2
    calc
      x.W*x.r^12*x.A ≤ x.r^13*x.A*x.A :=
        mul_le_mul_of_nonneg_right hprod hA0.le
      _ = x.r^3*(x.r^10*x.A^2) := he
      _ ≤ x.r^3*1 := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hr.le 3)
      _ = x.r^3 := by ring
  have hA4 : x.A^2 ≤ x.A^4 := by
    calc
      x.A^2 = x.A^2*1 := by ring
      _ ≤ x.A^2*x.A^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hA) (sq_nonneg _)
      _ = x.A^4 := by ring
  have hM0 : 0 ≤ x.M := by rw [hM]; positivity
  have hβ20 : 0 ≤ x.D.β^2 := sq_nonneg _
  have htarget0 : 0 ≤ x.D.β^2*x.A^4/x.M := by
    rw [hM]
    positivity
  have ht2' : x.W*x.star^2 ≤ x.D.β^2*x.A^4/x.M := by
    calc
      x.W*x.star^2 ≤ x.D.β^2*x.A^2/x.M := hT2
      _ ≤ x.D.β^2*x.A^4/x.M := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA4 hβ20) hM0
  have ht3' : x.W*x.r^12 ≤ x.D.β^2*x.A^4/x.M := by
    calc
      x.W*x.r^12 ≤ x.D.β^2/x.M := hT3
      _ ≤ x.D.β^2*x.A^4/x.M := by
        rw [show x.D.β^2/x.M = (x.D.β^2*1)/x.M by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hA) hβ20) hM0
  rw [mul_add]
  calc
    x.W^3 + (x.W*x.star^2+x.W*x.r^12) ≤
        (x.D.β^2*x.A^4/x.M) +
          ((x.D.β^2*x.A^4/x.M)+(x.D.β^2*x.A^4/x.M)) :=
      add_le_add hT1 (add_le_add ht2' ht3')
    _ = 3*x.D.β^2*x.A^4/x.M := by ring

public theorem ShortHighSum : SKSharp.ShortHighSumStatement := by
  intro hExist hLabels hTrace hCount
  obtain ⟨K, hK⟩ := hCount
  intro Z inst s aOuter
  let Cβ : ℕ := Nat.ceil (3*s.β^10)
  let N : ℕ := aOuter+9*K+Cβ
  have hβ1 : 1 < s.β := s.beta
  have hβpos : 0 < s.β := by linarith
  have hCβ : 3*s.β^10 ≤ (Cβ:ℝ) := Nat.le_ceil _
  have hCβpow : (Cβ:ℝ) ≤ (2:ℝ)^Cβ := BudgetScale.nat_le_two_pow Cβ
  have hCβexp : 3*s.β^10 ≤ (2:ℝ)^Cβ := hCβ.trans hCβpow
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  exact Filter.Eventually.of_forall fun n => by
    intro x hx u hu f w hw hP
    rcases hP with ⟨hLocal, hHigh⟩
    change u.HighPanel f w aOuter at hHigh
    intro a ha b
    have hβeq : x.D.β = s.β := x.time.2.1
    have hβQ : f.Q.beta = s.β := hβeq
    have hα0 : 0 ≤ f.Q.alpha := (Heat.CompactRow.alpha_pos f.Q).le
    have hαβ : f.Q.alpha ≤ s.β^2 := by
      have hh := Heat.Sites.alpha_le f.Q
      rw [hβQ] at hh
      exact hh
    have ha2target : a ∈ Finset.Icc 3 4 := ha
    have ha34 := Finset.mem_Icc.mp ha
    have ha2 : a ∈ Finset.Icc 2 4 := Finset.mem_Icc.mpr ⟨by omega, ha34.2⟩
    let c : ShortPanel (u.len w) a := Classical.choice
      (hExist (u.len w) a ha2)
    have hcount := (hK c ha2).1
    have hlen : u.len w ≤ w.length+2 := by
      simp [ShortRun.len, ShortRun.seed]
      split_ifs <;> omega
    have hlen1 : u.len w+1 ≤ 3*(w.length+1) := by omega
    have hExp : (u.len w+1)^2 ≤ 9*(w.length+1)^2 := by
      calc
        (u.len w+1)^2 ≤ (3*(w.length+1))^2 := Nat.pow_le_pow_left hlen1 2
        _ = 9*(w.length+1)^2 := by ring
    have hroute : (c.rs.length:ℝ) ≤ (2:ℝ)^(9*K*(w.length+1)^2) := by
      have hc' : (c.rs.length:ℝ) ≤ (2:ℝ)^(K*(u.len w+1)^2) := by
        exact_mod_cast hcount
      calc
        (c.rs.length:ℝ) ≤ (2:ℝ)^(K*(u.len w+1)^2) := hc'
        _ ≤ (2:ℝ)^(K*(9*(w.length+1)^2)) := by
          apply pow_le_pow_right₀ (by norm_num)
          exact Nat.mul_le_mul_left K hExp
        _ = (2:ℝ)^(9*K*(w.length+1)^2) := by congr 1; ring
    have hroutePrice : (c.rs.length:ℝ)*Sides.price w.length aOuter ≤
        (2:ℝ)^((aOuter+9*K)*(w.length+1)^2) := by
      have hPrice : Sides.price w.length aOuter =
          (2:ℝ)^(aOuter*(w.length+1)^2) := by rfl
      rw [hPrice]
      calc
        (c.rs.length:ℝ)*(2:ℝ)^(aOuter*(w.length+1)^2) ≤
            (2:ℝ)^(9*K*(w.length+1)^2)*(2:ℝ)^(aOuter*(w.length+1)^2) :=
          mul_le_mul_of_nonneg_right hroute (by positivity)
        _ = (2:ℝ)^((aOuter+9*K)*(w.length+1)^2) := by
          rw [← pow_add]
          congr 1; ring
    have hM : x.M = x.D.β^2*x.A/x.r^3 := by
      simpa [ShortCase.M, ShortCase.A, ShortCase.r] using
        (UpperFlank.physical_clockMass (D := x.D) x.D.positiveSize
          (rfl : x.D.N = x.D.N))
    have hMpos : 0 < x.M := by
      have hNpos : (0:ℝ) < (x.D.N:ℝ) := by exact_mod_cast x.D.positiveSize
      have he : x.M = (x.D.N:ℝ)*(x.D.β^2*x.D.ρ) := rfl
      rw [he]
      exact mul_pos hNpos (mul_pos (sq_pos_of_pos x.D.positiveBeta) f.ht.1)
    have hA : 1 ≤ x.A := x.one
    have hA0 : 0 < x.A := zero_lt_one.trans_le hA
    have hr : 0 < x.r := radius_pos x.D.positiveSize
    have hstar0 : 0 ≤ x.star := by unfold ShortCase.star; positivity
    have hW0 : 0 ≤ x.W := by unfold ShortCase.W UpperFlank.width; positivity
    have hComp0 : 0 ≤ x.W^3+x.W*(x.star^2+x.r^12) := by positivity
    have hWidth := short_high_width_bound x f
    let kap : ℝ := (f.Q.alpha/2)^a/(a.factorial:ℝ)
    have hfac : (1:ℝ) ≤ (a.factorial:ℝ) := by
      exact_mod_cast (Nat.factorial_pos a)
    have hhalf0 : 0 ≤ f.Q.alpha/2 := by linarith
    have hhalfβ : f.Q.alpha/2 ≤ s.β^2 := by linarith
    have hβsq1 : 1 ≤ s.β^2 := one_le_pow₀ hβ1.le
    have hkap0 : 0 ≤ kap := by
      dsimp [kap]
      exact div_nonneg (pow_nonneg hhalf0 _) (Nat.cast_nonneg _)
    have hkap : |kap| ≤ s.β^8 := by
      rw [abs_of_nonneg hkap0]
      dsimp [kap]
      calc
        (f.Q.alpha/2)^a/(a.factorial:ℝ) ≤ (f.Q.alpha/2)^a :=
          div_le_self (pow_nonneg hhalf0 _) hfac
        _ ≤ (s.β^2)^a := pow_le_pow_left₀ hhalf0 hhalfβ _
        _ ≤ (s.β^2)^4 := pow_le_pow_right₀ hβsq1 (Finset.mem_Icc.mp ha).2
        _ = s.β^8 := by ring
    let Bnd : ℝ := Sides.price w.length aOuter *
      (x.W^3+x.W*(x.star^2+x.r^12))
    have hBnd0 : 0 ≤ Bnd := by
      dsimp [Bnd]
      exact mul_nonneg (Sides.price_pos _ _).le hComp0
    have hterm : ∀ R ∈ c.rs,
        Integrable (fun z => if c.mixed R then
          c.term f R (u.upper w b z) (u.centered f w z) else 0) u.χ ∧
        UpperFlank.listAbs u.χ (fun z => if c.mixed R then
          c.term f R (u.upper w b z) (u.centered f w z) else 0) ≤ Bnd := by
      intro R hR
      by_cases hmixed : c.mixed R
      · simpa [ShortRun.Cost, hmixed, Bnd] using hHigh a ha2target c R hmixed b
      · simpa [hmixed] using high_cost_zero u.χ hBnd0
    have hsum := high_cost_list
      (fun R z => if c.mixed R then c.term f R (u.upper w b z)
        (u.centered f w z) else 0) Bnd c.rs hterm
    have hscaled := high_cost_const_mul (c:=kap) hsum
    have hDomain0 : ∀ᵐ z ∂u.χ, ∀ b,
        u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) := by
      rcases hLocal.2.1 with ⟨_,_,hGeom⟩
      filter_upwards [hGeom] with z hz
      rcases hz with ⟨_,_,_,_,_,_,_,hDom⟩
      exact hDom
    have hlenpos : 0 < u.len w := by
      unfold ShortRun.len ShortRun.seed
      split_ifs <;> omega
    have hEq : u.high f w a b =ᵐ[u.χ]
        fun z => kap*(c.rs.map fun R => if c.mixed R then
          c.term f R (u.upper w b z) (u.centered f w z) else 0).sum := by
      filter_upwards [hDomain0] with z hz
      have ht := hz b
      have htTrace := hTrace f hlenpos a ha2target (u.upper w b z) ht
        (u.centered f w z)
      have htLabels := hLabels f c ha2 (u.upper w b z) ht (u.centered f w z)
      calc
        u.high f w a b z =
            c.total f (u.upper w b z) (u.centered f w z) c.live -
              c.total f (u.upper w b z) (u.centered f w z)
                (fun R => c.live R ∧ c.allFree R) := by
          dsimp [ShortRun.high]
          rw [ShortRun.entry, htTrace, htLabels.1]
          rw [ShortRun.fresh, htLabels.2]
        _ = kap*(c.rs.map fun R => if c.mixed R then
              c.term f R (u.upper w b z) (u.centered f w z) else 0).sum :=
          high_panel_difference f c (u.upper w b z) (u.centered f w z)
    have hCoeffComp : |kap| * (x.W^3+x.W*(x.star^2+x.r^12)) ≤
        3*s.β^10*x.A^4/x.M := by
      have hRhs0 : 0 ≤ 3*s.β^2*x.A^4/x.M := by positivity
      calc
        |kap| * (x.W^3+x.W*(x.star^2+x.r^12)) ≤
            s.β^8*(x.W^3+x.W*(x.star^2+x.r^12)) :=
          mul_le_mul_of_nonneg_right hkap hComp0
        _ ≤ s.β^8*(3*x.D.β^2*x.A^4/x.M) :=
          mul_le_mul_of_nonneg_left hWidth (by positivity)
        _ = 3*s.β^10*x.A^4/x.M := by rw [← hβeq]; ring
    have hCoeff0 : 0 ≤ 3*s.β^10*x.A^4/x.M := by positivity
    have hScaledBound : UpperFlank.listAbs u.χ
        (fun z => kap*(c.rs.map fun R => if c.mixed R then
          c.term f R (u.upper w b z) (u.centered f w z) else 0).sum) ≤
        (2:ℝ)^(N*(w.length+1)^2)*(x.A^4/x.M) := by
      calc
        UpperFlank.listAbs u.χ
            (fun z => kap*(c.rs.map fun R => if c.mixed R then
              c.term f R (u.upper w b z) (u.centered f w z) else 0).sum)
            ≤ |kap| * ((c.rs.length:ℝ)*Bnd) := hscaled.2
        _ = ((c.rs.length:ℝ)*Sides.price w.length aOuter) *
              (|kap| * (x.W^3+x.W*(x.star^2+x.r^12))) := by
          dsimp [Bnd]
          ring
        _ ≤ (2:ℝ)^((aOuter+9*K)*(w.length+1)^2)*
              (3*s.β^10*x.A^4/x.M) :=
          mul_le_mul hroutePrice hCoeffComp (by positivity) (by positivity)
        _ ≤ (2:ℝ)^((aOuter+9*K)*(w.length+1)^2)*
              (2:ℝ)^Cβ*(x.A^4/x.M) := by
          have hpow : 3*s.β^10 ≤ (2:ℝ)^Cβ := hCβexp
          have hfac0 : 0 ≤ x.A^4/x.M := by positivity
          calc
            _ = (2:ℝ)^((aOuter+9*K)*(w.length+1)^2)*
                (3*s.β^10)*(x.A^4/x.M) := by ring
            _ ≤ (2:ℝ)^((aOuter+9*K)*(w.length+1)^2)*
                (2:ℝ)^Cβ*(x.A^4/x.M) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity)) hfac0
        _ ≤ (2:ℝ)^((aOuter+9*K+Cβ)*(w.length+1)^2)*
              (x.A^4/x.M) := by
          have hs : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (by omega)
          have hCmul : Cβ*1 ≤ Cβ*(w.length+1)^2 :=
            Nat.mul_le_mul_left Cβ hs
          have he : (aOuter+9*K)*(w.length+1)^2+Cβ ≤
              (aOuter+9*K+Cβ)*(w.length+1)^2 := by
            calc
              _ = (aOuter+9*K)*(w.length+1)^2+Cβ*1 := by simp
              _ ≤ (aOuter+9*K)*(w.length+1)^2+Cβ*(w.length+1)^2 :=
                Nat.add_le_add_left hCmul _
              _ = (aOuter+9*K+Cβ)*(w.length+1)^2 := by ring
          have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
          have hnon : 0 ≤ x.A^4/x.M := by positivity
          calc
            _ = ((2:ℝ)^((aOuter+9*K)*(w.length+1)^2+Cβ))*(x.A^4/x.M) := by
              rw [← pow_add]
            _ ≤ (2:ℝ)^((aOuter+9*K+Cβ)*(w.length+1)^2)*(x.A^4/x.M) :=
              mul_le_mul_of_nonneg_right hp hnon
        _ = (2:ℝ)^(N*(w.length+1)^2)*(x.A^4/x.M) := by
          simp only [N]
    have hPower : (2:ℝ)^(N*(w.length+1)^2) ≤
        (2:ℝ)^(k*(w.length+1)^2) := by
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      exact Nat.mul_le_mul_right _ hk
    have hJ : 1 ≤ ((u.j:ℝ)+1)^120 := by
      apply one_le_pow₀
      have : (0:ℝ) ≤ u.j := Nat.cast_nonneg _
      linarith
    have hA4A10 : x.A^4 ≤ ((u.j:ℝ)+1)^120*x.A^10 := by
      have hpow : x.A^4 ≤ x.A^10 := pow_le_pow_right₀ hA (by norm_num)
      exact hpow.trans (le_mul_of_one_le_left (pow_nonneg hA0.le 10) hJ)
    have hFinal : UpperFlank.listAbs u.χ (u.high f w a b) ≤
        u.rate w k 10 := by
      have hbound : UpperFlank.listAbs u.χ (u.high f w a b) ≤
          (2:ℝ)^(N*(w.length+1)^2)*(x.A^4/x.M) := by
        rw [high_list_abs_congr hEq]
        exact hScaledBound
      calc
        UpperFlank.listAbs u.χ (u.high f w a b) ≤
            (2:ℝ)^(k*(w.length+1)^2)*(x.A^4/x.M) :=
          hbound.trans (mul_le_mul_of_nonneg_right hPower (by positivity))
        _ ≤ (2:ℝ)^(k*(w.length+1)^2)*(((u.j:ℝ)+1)^120*x.A^10/x.M) := by
          have hden := div_le_div_of_nonneg_right hA4A10 hMpos.le
          exact mul_le_mul_of_nonneg_left hden (by positivity)
        _ = u.rate w k 10 := by
          simp [ShortRun.rate]
          ring
    have hIntegrable : Integrable (u.high f w a b) u.χ := by
      exact hscaled.1.congr hEq.symm
    exact ⟨hIntegrable, hFinal⟩

end SKSharp.Short.Proofs
