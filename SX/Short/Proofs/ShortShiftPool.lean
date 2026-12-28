module
public import SX.Short.Statements.Mixed

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem ssp_abs_sub_le (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;>
    rcases abs_cases y with ⟨hy, hy0⟩ | ⟨hy, hy0⟩ <;>
    rcases abs_cases (x - y) with ⟨h, h0⟩ | ⟨h, h0⟩ <;> linarith

private theorem ssp_add {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {a b : ℝ}
    (hF : Integrable F μ ∧ ∫ z, |F z| ∂μ ≤ a) (hG : Integrable G μ ∧ ∫ z, |G z| ∂μ ≤ b) :
    Integrable (fun z => F z + G z) μ ∧ ∫ z, |F z + G z| ∂μ ≤ a + b := by
  refine ⟨hF.1.add hG.1, ?_⟩
  have hmono : ∫ z, |F z + G z| ∂μ ≤ ∫ z, (|F z| + |G z|) ∂μ :=
    integral_mono (hF.1.add hG.1).abs (hF.1.abs.add hG.1.abs) (fun z => abs_add_le _ _)
  rw [integral_add hF.1.abs hG.1.abs] at hmono
  linarith [hF.2, hG.2]

private theorem ssp_sub {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {a b : ℝ}
    (hF : Integrable F μ ∧ ∫ z, |F z| ∂μ ≤ a) (hG : Integrable G μ ∧ ∫ z, |G z| ∂μ ≤ b) :
    Integrable (fun z => F z - G z) μ ∧ ∫ z, |F z - G z| ∂μ ≤ a + b := by
  refine ⟨hF.1.sub hG.1, ?_⟩
  have hmono : ∫ z, |F z - G z| ∂μ ≤ ∫ z, (|F z| + |G z|) ∂μ :=
    integral_mono (hF.1.sub hG.1).abs (hF.1.abs.add hG.1.abs) (fun z => ssp_abs_sub_le _ _)
  rw [integral_add hF.1.abs hG.1.abs] at hmono
  linarith [hF.2, hG.2]

private theorem ssp_smul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} {B : ℝ}
    (c : ℝ) (hF : Integrable F μ ∧ ∫ z, |F z| ∂μ ≤ B) :
    Integrable (fun z => c * F z) μ ∧ ∫ z, |c * F z| ∂μ ≤ |c| * B := by
  refine ⟨hF.1.const_mul c, ?_⟩
  have h : ∀ z, |c * F z| = |c| * |F z| := fun z => abs_mul c (F z)
  simp only [h]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hF.2 (abs_nonneg c)

private theorem ssp_congr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ} {B : ℝ}
    (hFG : F =ᵐ[μ] G) (hF : Integrable F μ ∧ ∫ z, |F z| ∂μ ≤ B) :
    Integrable G μ ∧ ∫ z, |G z| ∂μ ≤ B := by
  refine ⟨hF.1.congr hFG, ?_⟩
  have hae : (fun z => |F z|) =ᵐ[μ] (fun z => |G z|) :=
    hFG.mono fun z hz => by simp only [hz]
  rw [← integral_congr_ae hae]
  exact hF.2

private theorem ssp_sum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} [DecidableEq ι]
    (s : Finset ι) {F : ι → Ω → ℝ} {B : ℝ}
    (h : ∀ i ∈ s, Integrable (F i) μ ∧ ∫ z, |F i z| ∂μ ≤ B) :
    Integrable (fun z => ∑ i ∈ s, F i z) μ ∧ ∫ z, |∑ i ∈ s, F i z| ∂μ ≤ (s.card : ℝ) * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have key := ssp_add (h a (Finset.mem_insert_self a s)) hs
    have hc : (insert a s).card = s.card + 1 := by
      rw [Finset.card_insert_eq_ite]
      simp [ha]
    rw [hc]
    push_cast
    simp only [Finset.sum_insert ha]
    refine ⟨key.1, ?_⟩
    have e : ((s.card : ℝ) + 1) * B = B + (s.card : ℝ) * B := by ring
    rw [e]
    exact key.2

private theorem ssp_four {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : SKSharp.ShortLocation → Ω → ℝ) {R : ℝ}
    (h : ∀ c, Integrable (F c) μ ∧ ∫ z, |F c z| ∂μ ≤ R) :
    Integrable (fun z => SKSharp.shortResidualSum (fun c => F c z)) μ ∧
      ∫ z, |SKSharp.shortResidualSum (fun c => F c z)| ∂μ ≤ 4 * R := by
  have h1 := ssp_add (h .prescribed) (h .freshBefore)
  have h2 := ssp_add h1 (h .added)
  have h3 := ssp_add h2 (h .after)
  refine ⟨h3.1, ?_⟩
  rw [show (4:ℝ) * R = R + R + R + R by ring]
  exact h3.2

private def ssp_pairE {Ω : Type} (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Ω → ℝ)
    (A : Finset ℕ) (z : Ω) : ℝ :=
  let i := SKSharp.Heat.Sites.combMark A
  let j := SKSharp.Heat.Sites.combMark (A.erase i)
  (SKSharp.shortResidualSum (fun c => G i j false c z) -
      SKSharp.shortResidualSum (fun c => G i j true c z)) +
    (SKSharp.shortResidualSum (fun c => G j i false c z) -
      SKSharp.shortResidualSum (fun c => G j i true c z))

private theorem ssp_pair {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Ω → ℝ} {R : ℝ} (i j : ℕ)
    (hij : ∀ (aug : Bool) (c : SKSharp.ShortLocation),
      Integrable (G i j aug c) μ ∧ ∫ z, |G i j aug c z| ∂μ ≤ R)
    (hji : ∀ (aug : Bool) (c : SKSharp.ShortLocation),
      Integrable (G j i aug c) μ ∧ ∫ z, |G j i aug c z| ∂μ ≤ R) :
    Integrable (fun z =>
        (SKSharp.shortResidualSum (fun c => G i j false c z) -
          SKSharp.shortResidualSum (fun c => G i j true c z)) +
        (SKSharp.shortResidualSum (fun c => G j i false c z) -
          SKSharp.shortResidualSum (fun c => G j i true c z))) μ ∧
      ∫ z, |(SKSharp.shortResidualSum (fun c => G i j false c z) -
          SKSharp.shortResidualSum (fun c => G i j true c z)) +
        (SKSharp.shortResidualSum (fun c => G j i false c z) -
          SKSharp.shortResidualSum (fun c => G j i true c z))| ∂μ ≤ 16 * R := by
  have e1 := ssp_sub (ssp_four (fun c => G i j false c) (fun c => hij false c))
    (ssp_four (fun c => G i j true c) (fun c => hij true c))
  have e2 := ssp_sub (ssp_four (fun c => G j i false c) (fun c => hji false c))
    (ssp_four (fun c => G j i true c) (fun c => hji true c))
  have e3 := ssp_add e1 e2
  refine ⟨e3.1, ?_⟩
  rw [show (16:ℝ) * R = (4 * R + 4 * R) + (4 * R + 4 * R) by ring]
  exact e3.2

private theorem ssp_pool {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (α : ℝ) (G : ℕ → ℕ → Bool → SKSharp.ShortLocation → Ω → ℝ) (R : ℝ)
    (hG : ∀ i ∈ SKSharp.shortTiePool, ∀ j ∈ SKSharp.shortTiePool, i ≠ j →
      ∀ (aug : Bool) (c : SKSharp.ShortLocation),
        Integrable (G i j aug c) μ ∧ ∫ z, |G i j aug c z| ∂μ ≤ R) :
    Integrable (fun z => SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z)) μ ∧
      ∫ z, |SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z)| ∂μ ≤ 2 * α ^ 2 * R := by
  have hpair : ∀ A ∈ SKSharp.shortTiePool.powersetCard 2,
      Integrable (ssp_pairE G A) μ ∧ ∫ z, |ssp_pairE G A z| ∂μ ≤ 16 * R := by
    intro A hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hA
    have hne0 : A.Nonempty := Finset.card_pos.1 (by rw [hcard]; norm_num)
    have hiA : SKSharp.Heat.Sites.combMark A ∈ A := SKSharp.Heat.Sites.combMark_mem hne0
    have hcard1 : (A.erase (SKSharp.Heat.Sites.combMark A)).card = 1 := by
      rw [Finset.card_erase_of_mem hiA, hcard]
    have hjA : SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)) ∈
        A.erase (SKSharp.Heat.Sites.combMark A) :=
      SKSharp.Heat.Sites.combMark_mem (Finset.card_pos.1 (by rw [hcard1]; norm_num))
    obtain ⟨hp, -⟩ := SKSharp.Heat.Sites.combMark_pair hcard
    have hi := hsub hiA
    have hj := hsub (Finset.mem_of_mem_erase hjA)
    exact ssp_pair (μ := μ) (SKSharp.Heat.Sites.combMark A)
      (SKSharp.Heat.Sites.combMark (A.erase (SKSharp.Heat.Sites.combMark A)))
      (fun aug c => hG _ hi _ hj hp aug c) (fun aug c => hG _ hj _ hi hp.symm aug c)
  have hsum := ssp_sum (SKSharp.shortTiePool.powersetCard 2) hpair
  have hc := ssp_smul (α ^ 2 / 8 * ((SKSharp.shortTiePool.card.choose 2 : ℕ) : ℝ)⁻¹) hsum
  have hrw : ∀ z, SKSharp.shortPoolResidual α (fun i j aug c => G i j aug c z) =
      (α ^ 2 / 8 * ((SKSharp.shortTiePool.card.choose 2 : ℕ) : ℝ)⁻¹) *
        ∑ A ∈ SKSharp.shortTiePool.powersetCard 2, ssp_pairE G A z := by
    intro z
    simp only [SKSharp.shortPoolResidual, SKSharp.Cavity.poolAverage, ssp_pairE, mul_assoc]
  have hchN : SKSharp.shortTiePool.card.choose 2 = 10 := by decide
  have hcard10 : (SKSharp.shortTiePool.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, hchN]
  simp only [hrw]
  refine ⟨hc.1, le_trans hc.2 (le_of_eq ?_)⟩
  rw [hcard10, hchN, abs_of_nonneg (by positivity)]
  push_cast
  ring

private theorem ssp_aux (α β r A T P D : ℝ) (hβ : 0 < β) (hr : 0 < r) (hA0 : 0 < A)
    (hT : 0 < T) (hα : 0 ≤ α) (hαβ : α ≤ β ^ 2) (hbig : 64 * β ^ 2 ≤ A ^ 1152)
    (hP0 : 0 ≤ P) (hP1 : 1 ≤ P) (hD : 1 ≤ D) :
    2 * α ^ 2 * (T * P ^ 120 * A ^ 850 / (β ^ 2 * A / r ^ 3)) ≤
      T * (A ^ 2000 * P ^ 200) * (r ^ 3 * A * D ^ 2) / 32 := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hPP : P ^ 120 ≤ P ^ 200 := pow_le_pow_right₀ hP1 (by norm_num)
  have key1 : 64 * β ^ 2 * P ^ 120 * A ^ 849 ≤ A ^ 2001 * P ^ 200 * D ^ 2 := by
    calc 64 * β ^ 2 * P ^ 120 * A ^ 849
        ≤ A ^ 1152 * P ^ 120 * A ^ 849 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbig (pow_nonneg hP0 120)) (pow_nonneg hA0.le 849)
      _ = A ^ 2001 * P ^ 120 := by ring
      _ ≤ A ^ 2001 * P ^ 200 := mul_le_mul_of_nonneg_left hPP (pow_nonneg hA0.le 2001)
      _ ≤ A ^ 2001 * P ^ 200 * D ^ 2 :=
          le_mul_of_one_le_right (mul_nonneg (pow_nonneg hA0.le _) (pow_nonneg hP0 _)) hD2
  have hα2 : α * α ≤ β ^ 2 * β ^ 2 := mul_self_le_mul_self hα hαβ
  have hY : 2 * α ^ 2 * (P ^ 120 * A ^ 850) ≤
      (A ^ 2001 * P ^ 200 * D ^ 2 / 32) * (β ^ 2 * A) := by
    have hX : 2 * β ^ 2 * (P ^ 120 * A ^ 849) ≤ A ^ 2001 * P ^ 200 * D ^ 2 / 32 := by
      linarith [key1]
    calc 2 * α ^ 2 * (P ^ 120 * A ^ 850)
        ≤ 2 * (β ^ 2 * β ^ 2) * (P ^ 120 * A ^ 850) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hP0 _) (pow_nonneg hA0.le _))
          have : α ^ 2 = α * α := by ring
          linarith [hα2]
      _ = (β ^ 2 * A) * (2 * β ^ 2 * (P ^ 120 * A ^ 849)) := by ring
      _ ≤ (β ^ 2 * A) * (A ^ 2001 * P ^ 200 * D ^ 2 / 32) :=
          mul_le_mul_of_nonneg_left hX (mul_pos (pow_pos hβ 2) hA0).le
      _ = (A ^ 2001 * P ^ 200 * D ^ 2 / 32) * (β ^ 2 * A) := by ring
  have eqL : 2 * α ^ 2 * (T * P ^ 120 * A ^ 850 / (β ^ 2 * A / r ^ 3)) =
      T * r ^ 3 * (2 * α ^ 2 * (P ^ 120 * A ^ 850)) / (β ^ 2 * A) := by
    rw [div_div_eq_mul_div]
    ring
  have eqR : T * (A ^ 2000 * P ^ 200) * (r ^ 3 * A * D ^ 2) / 32 =
      T * r ^ 3 * (A ^ 2001 * P ^ 200 * D ^ 2 / 32) := by
    ring
  have hTr : 0 ≤ T * r ^ 3 := mul_nonneg hT.le (pow_nonneg hr.le 3)
  rw [eqL, eqR, div_le_iff₀ (mul_pos (pow_pos hβ 2) hA0)]
  calc T * r ^ 3 * (2 * α ^ 2 * (P ^ 120 * A ^ 850))
      ≤ T * r ^ 3 * ((A ^ 2001 * P ^ 200 * D ^ 2 / 32) * (β ^ 2 * A)) :=
        mul_le_mul_of_nonneg_left hY hTr
    _ = T * r ^ 3 * (A ^ 2001 * P ^ 200 * D ^ 2 / 32) * (β ^ 2 * A) := by ring

private theorem ssp_final (α β r A T : ℝ) (j : ℕ) (hβ : 0 < β) (hr : 0 < r) (hA : 1 ≤ A)
    (hT : 0 < T) (hα : 0 ≤ α) (hαβ : α ≤ β ^ 2) (hbig : 64 * β ^ 2 ≤ A ^ 1152) :
    2 * α ^ 2 * (T * ((j : ℝ) + 1) ^ 120 * A ^ 850 / (β ^ 2 * A / r ^ 3)) ≤
      T * (A ^ 2000 * ((j : ℝ) + 1) ^ 200) * (r ^ 3 * A * ((2 : ℝ) ^ j) ^ 2) / 32 :=
  ssp_aux α β r A T ((j : ℝ) + 1) ((2 : ℝ) ^ j) hβ hr (by linarith) hT hα hαβ hbig
    (by positivity) (by
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith) (one_le_pow₀ (by norm_num))

private theorem ssp_mixed_cost {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z]
    (hin : SKSharp.ShortInputs) (hlim : SKSharp.ShortReplacementLimitStatement)
    (hid : SKSharp.ShortReplacementIdentityStatement)
    (hweak : SKSharp.ShortReplacementWeakStatement)
    (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x) (w : History.Word) (k : ℕ) (b : Bool)
    (hLoc : u.Local f w k) (hRall : ∀ c : SKSharp.ShortLocation, u.Residual f w k c)
    (hkx : (k : ℝ) ≤ x.A) (hk : 64 * s.β ^ 2 + 1 ≤ (k : ℝ)) :
    u.Cost (u.mixedError f w b) (u.unscaled k w.length) := by
  have hN : x.D.N = n := x.time.1
  have hβ : x.D.β = s.β := x.time.2.1
  have hpos : 0 < x.D.N := by
    have := x.size
    omega
  have hM : x.M = x.D.β ^ 2 * x.A / x.r ^ 3 :=
    SKSharp.UpperFlank.physical_clockMass (D := x.D) hpos rfl
  have hr : 0 < x.r := SKSharp.radius_pos hpos
  have hA : 1 ≤ x.A := x.one
  have hβpos : 0 < x.D.β := by
    have := s.beta
    rw [hβ]
    linarith
  have hαpos : 0 < f.Q.alpha := f.Q.alpha_pos
  have hαle : f.Q.alpha ≤ x.D.β ^ 2 := SKSharp.Heat.Sites.alpha_le f.Q
  have hbig : 64 * x.D.β ^ 2 ≤ x.A ^ 1152 := by
    have h1 : 64 * x.D.β ^ 2 + 1 ≤ x.A := by
      rw [hβ]
      linarith
    have h2 : x.A ≤ x.A ^ 1152 := by
      calc x.A = x.A ^ 1 := (pow_one x.A).symm
        _ ≤ x.A ^ 1152 := pow_le_pow_right₀ hA (by norm_num)
    linarith

  have hae : (fun z => u.mixedError f w b z) =ᵐ[u.χ]
      (fun z => SKSharp.shortPoolResidual f.Q.alpha
        (fun i j aug c => SKSharp.shortResidual f (u.upper w b z) (u.centered f w z) i j aug c)) := by
    obtain ⟨hMk, hS, hH, -⟩ := hLoc
    obtain ⟨-, -, hSae⟩ := hS
    obtain ⟨-, -, -, -, hMae⟩ := hMk
    unfold SKSharp.ShortRun.HistoryLaw at hH
    filter_upwards [hSae, hMae, hH] with z hSz hMz hHz
    obtain ⟨-, hbp, hpv, -, -, -, -, hdom⟩ := hSz
    obtain ⟨-, -, hpast⟩ := hMz
    have hseed : 1 ≤ u.seed := by
      unfold SKSharp.ShortRun.seed
      split <;> norm_num
    have hpos' : 0 < u.len w := by
      show 0 < w.length + u.seed
      omega
    have hlt : ∀ i, (u.upper w b z).1 i < (u.upper w b z).2 := by
      intro i
      cases b
      · exact lt_of_le_of_lt (hpast i) hbp
      · exact lt_of_le_of_lt (hpast i) (lt_trans hbp hpv)
    exact hweak hlim hid hin.move f (u.len w) hpos' (u.upper w b z) (hdom b) hlt
      (u.centered f w z) (hHz.2 b).1
  have hG : ∀ i ∈ SKSharp.shortTiePool, ∀ j ∈ SKSharp.shortTiePool, i ≠ j →
      ∀ (aug : Bool) (c : SKSharp.ShortLocation),
      Integrable (fun z => SKSharp.shortResidual f (u.upper w b z) (u.centered f w z) i j aug c) u.χ ∧
        ∫ z, |SKSharp.shortResidual f (u.upper w b z) (u.centered f w z) i j aug c| ∂u.χ ≤
          u.rate w k 850 :=
    fun i hi j hj hne aug c => hRall c b i hi j hj hne aug
  have hP := ssp_pool (μ := u.χ) f.Q.alpha
    (fun i j aug c z => SKSharp.shortResidual f (u.upper w b z) (u.centered f w z) i j aug c)
    (u.rate w k 850) hG
  have hmixed := ssp_congr hae.symm hP
  unfold SKSharp.ShortRun.Cost
  refine ⟨hmixed.1, le_trans hmixed.2 ?_⟩
  have hT : (0 : ℝ) < (2 : ℝ) ^ (k * (w.length + 1) ^ 2) := by positivity
  have hf := ssp_final f.Q.alpha x.D.β x.r x.A ((2 : ℝ) ^ (k * (w.length + 1) ^ 2)) u.j
    hβpos hr hA hT hαpos.le hαle hbig
  unfold SKSharp.ShortRun.rate SKSharp.ShortRun.unscaled SKSharp.ShortRun.Dm SKSharp.ShortRun.E
  unfold SKSharp.UpperFlank.shortEnvelope SKSharp.UpperFlank.shortPolynomial
    SKSharp.UpperFlank.shortDyadic
  rw [hM]
  exact hf

public theorem ShortShiftPool : SKSharp.ShortShiftPoolStatement := by
  unfold SKSharp.ShortShiftPoolStatement
  intro hlim hid hweak hin hloc hres
  unfold SKSharp.ShortAlong
  intro Z _ s
  have hK : ∀ᶠ k : ℕ in atTop, (64 * s.β ^ 2 + 1 : ℝ) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hL := hloc Z s
  have hR1 := hres SKSharp.ShortLocation.prescribed Z s
  have hR2 := hres SKSharp.ShortLocation.freshBefore Z s
  have hR3 := hres SKSharp.ShortLocation.added Z s
  have hR4 := hres SKSharp.ShortLocation.after Z s
  filter_upwards [hK, hL, hR1, hR2, hR3, hR4] with k hk hl h1 h2 h3 h4
  filter_upwards [hl, h1, h2, h3, h4] with n hl' h1' h2' h3' h4'
  intro x hkx u hu f w hw b
  have hRall : ∀ c : SKSharp.ShortLocation, u.Residual f w k c := by
    intro c
    cases c
    · exact h1' x hkx u hu f w hw
    · exact h2' x hkx u hu f w hw
    · exact h3' x hkx u hu f w hw
    · exact h4' x hkx u hu f w hw
  exact ssp_mixed_cost hin hlim hid hweak u f w k b (hl' x hkx u hu f w hw) hRall hkx hk

end SKSharp.Short.Proofs
