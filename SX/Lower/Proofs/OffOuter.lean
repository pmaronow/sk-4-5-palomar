module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs
open SKSharp SKSharp.Low
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank
open MeasureTheory Set Filter SKSharp.Moving
open scoped Classical ENNReal

private theorem maj_comb {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    {c1 c2 K1 K2 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) {F1 F2 G : Z → ℝ}
    (m1 : Majorant χ F1 K1) (m2 : Majorant χ F2 K2)
    (hG : ∀ z, G z = 0 ∨ |G z| ≤ c1 * F1 z + c2 * F2 z) :
    Majorant χ (fun z => |G z|) (c1 * K1 + c2 * K2) := by
  obtain ⟨g1, hg1, hI1, hm1⟩ := m1
  obtain ⟨g2, hg2, hI2, hm2⟩ := m2
  refine ⟨fun z => c1 * g1 z + c2 * g2 z, (hg1.const_mul c1).add (hg2.const_mul c2), ?_, ?_⟩
  · rw [integral_add (hg1.const_mul c1) (hg2.const_mul c2), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hI1 h1) (mul_le_mul_of_nonneg_left hI2 h2)
  · filter_upwards [hm1, hm2] with z hz1 hz2
    have hnn : 0 ≤ c1 * g1 z + c2 * g2 z := add_nonneg (mul_nonneg h1 hz1.1) (mul_nonneg h2 hz2.1)
    refine ⟨hnn, ?_⟩
    rcases hG z with h | h
    · rw [h, abs_zero]; exact hnn
    · exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hz1.2 h1)
        (mul_le_mul_of_nonneg_left hz2.2 h2))

private theorem int_affine2 {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1) {J : α → ℝ} (hJ : Integrable J ν)
    {K A B : ℝ} (hI : ∫ w, J w ∂ν ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ w, (A + B * J w) ∂ν ≤ A + B * K := by
  rw [integral_add (integrable_const A) (hJ.const_mul B), integral_const, integral_const_mul,
    smul_eq_mul]
  have h1 : ν.real univ * A ≤ A := mul_le_of_le_one_left hA hν
  have h2 : B * ∫ w, J w ∂ν ≤ B * K := mul_le_mul_of_nonneg_left hI hB
  linarith

private theorem two_slot {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {ν : Measure SKSharp.Heat.ClockLevel} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {F : Z × Times → ℝ} {C : ℝ} (hF : Measurable F) (hC : 0 ≤ C)
    (hB : ∀ z, ‖F z‖ ≤ C) (p q : SKSharp.Heat.ClockLevel) (τ : Times)
    {Jp Jq : SKSharp.Heat.ClockLevel → ℝ} (hJp : Integrable Jp ν) (hJq : Integrable Jq ν)
    (hJp0 : ∀ r, 0 ≤ Jp r) (hJq0 : ∀ w, 0 ≤ Jq w)
    (h : ∀ r w, Majorant χ (fun z => |F (z, Function.update (Function.update τ p r) q w)|)
      (Jp r + Jq w)) :
    Majorant χ (fun z => |integrateSlots ν (fun γ => F (z, γ)) [p, q] τ|)
      ((∫ r, Jp r ∂ν) + ∫ w, Jq w ∂ν) := by
  have hin : ∀ r, Majorant χ
      (fun z => |integrateSlots ν (fun γ => F (z, γ)) [q] (Function.update τ p r)|)
      (∫ w, (Jp r + Jq w) ∂ν) := fun r =>
    SKSharp.Heat.Spine.inner_single_price hF hC hB [] q (Function.update τ p r)
      (fun w => Jp r + Jq w) ((integrable_const _).add hJq) (fun w => h r w)
  have hin' : ∀ r, Majorant χ
      (fun z => |integrateSlots ν (fun γ => F (z, γ)) [q] (Function.update τ p r)|)
      (Jp r + ∫ w, Jq w ∂ν) := fun r =>
    (hin r).enlarge (by
      have h := int_affine2 hν hJq (le_refl (∫ w, Jq w ∂ν)) (hJp0 r) zero_le_one
      simpa only [one_mul] using h)
  have hout := SKSharp.Heat.Spine.inner_single_price hF hC hB [q] p τ
    (fun r => Jp r + ∫ w, Jq w ∂ν) (hJp.add (integrable_const _)) hin'
  refine hout.enlarge ?_
  rw [integral_add hJp (integrable_const _), integral_const, smul_eq_mul]
  have : ν.real univ * ∫ w, Jq w ∂ν ≤ ∫ w, Jq w ∂ν :=
    mul_le_of_le_one_left (integral_nonneg hJq0) hν
  linarith

private noncomputable def rho (free : List SKSharp.Heat.ClockLevel) (γ τ : Times) : Times :=
  fun l => if l ∈ free then τ l else γ l

private theorem rho_update (free : List SKSharp.Heat.ClockLevel) (γ σ : Times)
    {u : SKSharp.Heat.ClockLevel} (hu : u ∈ free) (r : SKSharp.Heat.ClockLevel) :
    rho free γ (Function.update σ u r) = Function.update (rho free γ σ) u r := by
  funext l
  by_cases hl : l = u
  · subst hl; simp [rho, hu]
  · simp only [rho, Function.update_of_ne hl]

private theorem integrateSlots_rho {ν : Measure SKSharp.Heat.ClockLevel}
    (free : List SKSharp.Heat.ClockLevel) (γ : Times) (G : Times → ℝ) :
    ∀ (s : List SKSharp.Heat.ClockLevel), (∀ u ∈ s, u ∈ free) → ∀ σ : Times,
      integrateSlots ν (fun τ => G (rho free γ τ)) s σ = integrateSlots ν G s (rho free γ σ)
  | [], _, σ => rfl
  | u :: us, hs, σ => by
    simp only [integrateSlots]
    congr 1
    funext r
    rw [integrateSlots_rho free γ G us (fun v hv => hs v (List.mem_cons_of_mem _ hv)),
      rho_update free γ σ (hs u (List.mem_cons_self)) r]

private theorem integrateSlots_congr_off {ν : Measure SKSharp.Heat.ClockLevel} (G : Times → ℝ) :
    ∀ (s : List SKSharp.Heat.ClockLevel) (σ σ' : Times),
      (∀ l, l ∉ s → σ l = σ' l) → integrateSlots ν G s σ = integrateSlots ν G s σ'
  | [], σ, σ', h => by
    have : σ = σ' := funext fun l => h l (List.not_mem_nil)
    subst this
    rfl
  | u :: us, σ, σ', h => by
    simp only [integrateSlots]
    congr 1
    funext r
    apply integrateSlots_congr_off G us
    intro l hl
    by_cases hlu : l = u
    · subst hlu; simp
    · simp only [Function.update_of_ne hlu]
      exact h l (by simp [hl, hlu])

private theorem pow_bound_aux (n : ℕ) (hn : 1 ≤ n) : (24 * n) ^ 4 ≤ 2 ^ (23 * n ^ 2) := by
  have h1 : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  have h2 : n ^ 4 ≤ 2 ^ (4 * n) := by
    calc n ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (4 * n) := by rw [← pow_mul, mul_comm]
  calc (24 * n) ^ 4 = 24 ^ 4 * n ^ 4 := by ring
    _ ≤ 2 ^ 19 * 2 ^ (4 * n) := Nat.mul_le_mul (by norm_num) h2
    _ = 2 ^ (19 + 4 * n) := by rw [pow_add]
    _ ≤ 2 ^ (23 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem panel_cap {O : Type} (D : SKUpper.Trial) {m : ℕ} (Q : CompactRow m)
    (a₀ b₀ : O) (A : Labels) (hA : A.card = 2) {a : ClockLevel} {T : CompactTree (Name O)}
    {L₀ : List (Name O × ClockLevel)} {R : Route (Name O)} (hR : R ∈ routes a L₀ T)
    (n : ℕ) (hn : 1 ≤ n) (hL : L₀.length = 4) (hT : T.size ≤ 3 * n + 3) (γ : Times) :
    |panelCoefficient D Q a₀ b₀ A R γ| ≤ (2:ℝ) ^ (32 * n ^ 2) := by
  have hcap := panelCoefficient_cap D Q a₀ b₀ A hR γ
  dsimp only at hcap
  rw [hL] at hcap
  have hs := D.floorRange
  have hmass : (SKUpper.freeMeasure D).real univ = 1 - D.s := SKUpper.freeMeasure_real_univ_reserve D
  have hs0 : ‖D.s‖ ≤ 1 / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hm0 : 0 ≤ (SKUpper.freeMeasure D).real univ := by
    rw [hmass]; linarith [hs.2]
  have hm1 : (SKUpper.freeMeasure D).real univ ≤ 1 := by
    rw [hmass]; linarith [hs.1]
  have hsm : ‖D.s‖ + (SKUpper.freeMeasure D).real univ ≤ 3 / 2 := by linarith
  have hsm0 : 0 ≤ ‖D.s‖ + (SKUpper.freeMeasure D).real univ := by positivity
  have hu : ((T.size + 2 * 4 : ℕ) : ℝ) ≤ 3 * (n : ℝ) + 11 := by
    exact_mod_cast (show T.size + 2 * 4 ≤ 3 * n + 11 by omega)
  have hu0 : (0 : ℝ) ≤ ((T.size + 2 * 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod : (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) * (‖D.s‖ + (SKUpper.freeMeasure D).real univ)
      ≤ (3 * (n : ℝ) + 12) * (3 / 2) :=
    mul_le_mul (by linarith) hsm (by positivity) (by positivity)
  have hbase0 : (0 : ℝ) ≤ 1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
      (‖D.s‖ + (SKUpper.freeMeasure D).real univ) := by positivity
  have hbase : 1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
      (‖D.s‖ + (SKUpper.freeMeasure D).real univ) ≤ 24 * (n : ℝ) := by
    nlinarith
  have hW : (1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
      (‖D.s‖ + (SKUpper.freeMeasure D).real univ)) ^ 4 ≤ (24 * (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hbase0 hbase 4
  have hpow : (24 * (n : ℝ)) ^ 4 ≤ (2:ℝ) ^ (23 * n ^ 2) := by
    exact_mod_cast pow_bound_aux n hn
  have hcum : cumulantBound A = 2 ^ 9 := by
    unfold cumulantBound; rw [hA]; norm_num
  calc |panelCoefficient D Q a₀ b₀ A R γ|
      ≤ (1 + (1 + ((T.size + 2 * 4 : ℕ) : ℝ)) *
          (‖D.s‖ + (SKUpper.freeMeasure D).real univ)) ^ 4 * cumulantBound A := hcap
    _ ≤ (2:ℝ) ^ (23 * n ^ 2) * 2 ^ 9 := by
        rw [hcum]
        exact mul_le_mul (hW.trans hpow) le_rfl (by positivity) (by positivity)
    _ = (2:ℝ) ^ (23 * n ^ 2 + 9) := by rw [pow_add]
    _ ≤ (2:ℝ) ^ (32 * n ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith

private theorem price_le_of_le (d k k' : ℕ) (h : k ≤ k') :
    Sides.price d k ≤ Sides.price d k' := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem price_mul (d k k' : ℕ) :
    Sides.price d k * Sides.price d k' = Sides.price d (k + k') := by
  unfold Sides.price
  rw [← pow_add]
  congr 1
  ring

private theorem two_le_price (d : ℕ) : (2:ℝ) ≤ Sides.price d 1 := by
  unfold Sides.price
  have : 1 ≤ (1 * (d + 1) ^ 2) := by rw [one_mul]; exact Nat.one_le_pow _ _ (Nat.succ_pos d)
  calc (2:ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (1 * (d + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) this

public theorem OffOuter : SKSharp.Low.OffOuterStatement := by
  intro hS P g t f a b
  refine ⟨33 + max a b + max t f, Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ X _ _ => ?_⟩
  intro hG hCh hReg hRead hPr hFr hDi hRe s hs i j hij B R hR S u v hd
  have : IsFiniteMeasure X.χ := hG.finite
  have hνfin : IsFiniteMeasure (SKUpper.freeMeasure X.D) :=
    ⟨SKUpper.freeMeasure_univ_lt_top X.D⟩
  have hνmass : (SKUpper.freeMeasure X.D).real univ ≤ 1 := by
    rw [SKUpper.freeMeasure_real_univ_reserve]; linarith [X.D.floorRange.1]
  have hr0 : 0 ≤ X.r := by
    unfold Sample.r SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr3 : 0 ≤ X.r ^ 3 := pow_nonneg hr0 3
  obtain ⟨-, hR'⟩ := hReg s hs i j hij B
  obtain ⟨-, hMint, hMeas⟩ := hR' R hR
  obtain ⟨hMmeas, L, hL⟩ := hMeas (B.move R) (Set.mem_insert _ _)
  obtain ⟨hav_u, hav_v, hRd⟩ := (hRead s hs i j hij B R hR).2.2.2 S u v hd
  obtain ⟨hPmaj, hPpt⟩ := hPr s hs
  obtain ⟨Jf, hJf, hJf0, hJfI, hJfm⟩ := hFr s hs
  obtain ⟨l1, hl1⟩ : ∃ l : SKUpper.Level, l = exteriorDeparture 0 S u := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l : SKUpper.Level, l = exteriorDeparture 0 S v := ⟨_, rfl⟩
  have hav1 : l1 ∈ Set.range B.oldTime ∨ l1 ∈ R.freeSlots := by
    rw [hl1]; exact hav_u
  have hav2 : l2 ∈ Set.range B.oldTime ∨ l2 ∈ R.freeSlots := by
    rw [hl2]; exact hav_v
  have hDi' : (l1 = l2 → l1 ∉ Set.range B.oldTime) → ∀ x ∈ X.region, ∀ σ, B.common R x σ →
      |X.offTwo s x (B.hits R) (S.retimeClocks σ) u v| ≤
        Sides.price s.length a * (B.fee x σ l1 + B.fee x σ l2) := by
    subst hl1; subst hl2
    exact hDi s hs i j hij B R hR S u v hd
  have hRe' : l1 = l2 → l1 ∈ Set.range B.oldTime → ∀ x ∈ X.region, ∀ σ, B.common R x σ →
      |X.offTwo s x (B.hits R) (S.retimeClocks σ) u v| ≤
        Sides.price s.length b * X.offPrescribed s x := by
    subst hl1; subst hl2
    exact hRe s hs i j hij B R hR S u v hd
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SKUpper.Level → ℝ → SKUpper.Level → ℝ, ∀ l x w,
      Φ l x w = if l ∈ Set.range B.oldTime then X.offPrescribed s x else X.offFresh s w x :=
    ⟨fun l x w => if l ∈ Set.range B.oldTime then X.offPrescribed s x else X.offFresh s w x,
      fun _ _ _ => rfl⟩
  have hfee : ∀ (x : ℝ) (σ : SKSharp.Heat.Placement.Times) (l : SKUpper.Level),
      B.fee x σ l = Φ l x (σ l) := by
    intro x σ l; rw [hΦ]; rfl
  obtain ⟨Fr, hFrdef⟩ : ∃ Fr : ℝ × SKSharp.Heat.Placement.Times → ℝ, ∀ x σ,
      Fr (x, σ) = X.region.indicator (B.move R) x (rho R.freeSlots (B.γ x) σ) :=
    ⟨fun z => X.region.indicator (B.move R) z.1 (rho R.freeSlots (B.γ z.1) z.2),
      fun _ _ => rfl⟩
  have hFm : Measurable Fr := by
    have hr : ∀ l, Measurable (fun z : ℝ × SKSharp.Heat.Placement.Times =>
        rho R.freeSlots (B.γ z.1) z.2 l) := by
      intro l
      by_cases hl : l ∈ R.freeSlots
      · simp only [rho, hl, ↓reduceIte]
        exact (measurable_pi_apply l).comp measurable_snd
      · simp only [rho, hl, ↓reduceIte]
        exact (measurable_pi_apply l).comp (B.meas.comp measurable_fst)
    have hcomp : Measurable (fun z : ℝ × SKSharp.Heat.Placement.Times =>
        (z.1, rho R.freeSlots (B.γ z.1) z.2)) :=
      measurable_fst.prodMk (Measurable.of_eval hr)
    have heq : Fr = (Function.uncurry fun x => X.region.indicator (B.move R) x) ∘
        (fun z : ℝ × SKSharp.Heat.Placement.Times => (z.1, rho R.freeSlots (B.γ z.1) z.2)) := by
      funext ⟨x, σ⟩
      exact hFrdef x σ
    rw [heq]
    exact hMmeas.comp hcomp
  have hC0 : (0:ℝ) ≤ |L| := abs_nonneg L
  have hCb : ∀ z, ‖Fr z‖ ≤ |L| := by
    rintro ⟨x, σ⟩
    rw [hFrdef, Real.norm_eq_abs]
    by_cases hx : x ∈ X.region
    · rw [Set.indicator_of_mem hx]
      exact (hL x hx _).trans (le_abs_self L)
    · rw [Set.indicator_of_notMem hx]
      simp
  have hU : SKSharp.Heat.Placement.Unused B.q B.base B.names := B.comb.fresh
  have hRR : R ∈ SKSharp.Heat.Placement.routes B.q B.names B.base := (List.mem_filter.mp hR).1
  have hdisj : ∀ w ∈ insert B.q B.base.forkNodes, w ∉ R.freeSlots :=
    fun w hw hwR => (SKSharp.Heat.Placement.freeSlots_disjoint hU hRR hwR) hw
  have hali : ∀ (z : ℝ) (σ : SKSharp.Heat.Placement.Times),
      B.aligned z (rho R.freeSlots (B.γ z) σ) := by
    intro z σ
    unfold OffPanel.aligned
    intro w hw
    simp [rho, hdisj w hw]
  have hLen : B.names.length = 4 := by
    have h1 := congrArg List.length B.comb.tags_eq
    have h2 := tags_len (X := Name (JointName (row s).length)) (pair := marks) (fun _ => rfl)
      ({i, j} : Labels)
    rw [List.length_map, h2, Finset.card_pair hij] at h1
    omega
  have hTs : B.base.size = 3 * (s.length + 1) + 3 := by
    have hJ : (jointPast B.oldTime).length = s.length + 1 := by
      rw [jointPast, List.length_ofFn]
      simp [row]
    show (combTree _ _ _ (jointPast B.oldTime)).size = _
    rw [comb_size, hJ]
  have hρΦ : ∀ (l : SKUpper.Level), (l ∈ Set.range B.oldTime ∨ l ∈ R.freeSlots) →
      ∀ (z : ℝ) (σ : SKSharp.Heat.Placement.Times),
        Φ l z (rho R.freeSlots (B.γ z) σ l) = Φ l z (σ l) := by
    intro l hl z σ
    by_cases h : l ∈ Set.range B.oldTime
    · simp [hΦ, h]
    · have hf : l ∈ R.freeSlots := hl.resolve_left h
      simp [hΦ, h, rho, hf]
  have hpt : ∀ (z : ℝ) (σ : SKSharp.Heat.Placement.Times), Fr (z, σ) = 0 ∨ (z ∈ X.region ∧
      B.common R z (rho R.freeSlots (B.γ z) σ) ∧
      |Fr (z, σ)| ≤ Sides.price s.length 32 *
        |X.offTwo s z (B.hits R) (S.retimeClocks (rho R.freeSlots (B.γ z) σ)) u v|) := by
    intro z σ
    by_cases hz : z ∈ X.region
    · by_cases hord : B.ordered R false z (rho R.freeSlots (B.γ z) σ) ∧
          B.ordered R true z (rho R.freeSlots (B.γ z) σ)
      · right
        have hcom : B.common R z (rho R.freeSlots (B.γ z) σ) := ⟨hali z σ, hord.1, hord.2⟩
        refine ⟨hz, hcom, ?_⟩
        rw [hFrdef, Set.indicator_of_mem hz]
        unfold OffPanel.move
        simp only [hord.1, hord.2, and_self, ↓reduceIte]
        rw [abs_mul, hRd z hz _ hcom]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact panel_cap X.D X.Q (offL s) (offR s) ({i, j} : Labels) (Finset.card_pair hij) hRR
          (s.length + 1) (by omega) hLen (le_of_eq hTs) (B.atEnd true z (rho R.freeSlots (B.γ z) σ))
      · left
        rw [hFrdef, Set.indicator_of_mem hz]
        unfold OffPanel.move
        simp only [hord, ↓reduceIte]
    · left
      rw [hFrdef, Set.indicator_of_notMem hz]
      rfl
  have hκ0 : (0:ℝ) ≤ Sides.price s.length 32 := by unfold Sides.price; positivity
  have hpos : ∀ k : ℕ, (0:ℝ) ≤ Sides.price s.length k := fun k => by
    unfold Sides.price; positivity
  have hpa : Sides.price s.length a ≤ Sides.price s.length (max a b) :=
    price_le_of_le _ _ _ (le_max_left _ _)
  have hpb : Sides.price s.length b ≤ Sides.price s.length (max a b) :=
    price_le_of_le _ _ _ (le_max_right _ _)
  have hCc0 : (0:ℝ) ≤ Sides.price s.length 32 * Sides.price s.length (max a b) :=
    mul_nonneg (hpos 32) (hpos _)
  have hpt2 : ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ c1 ≤ Sides.price s.length 32 * Sides.price s.length (max a b) ∧
      0 ≤ c2 ∧ c2 ≤ Sides.price s.length 32 * Sides.price s.length (max a b) ∧
      ∀ (z : ℝ) (σ : SKSharp.Heat.Placement.Times),
        Fr (z, σ) = 0 ∨ |Fr (z, σ)| ≤ c1 * Φ l1 z (σ l1) + c2 * Φ l2 z (σ l2) := by
    by_cases hrep : l1 = l2 ∧ l1 ∈ Set.range B.oldTime
    · refine ⟨Sides.price s.length 32 * Sides.price s.length b, 0,
        mul_nonneg (hpos 32) (hpos _), mul_le_mul_of_nonneg_left hpb (hpos 32), le_rfl, hCc0, ?_⟩
      intro z σ
      rcases hpt z σ with h | ⟨hz, hcom, hb⟩
      · exact Or.inl h
      · refine Or.inr ?_
        have hoff := hRe' hrep.1 hrep.2 z hz (rho R.freeSlots (B.γ z) σ) hcom
        have hΦP : Φ l1 z (σ l1) = X.offPrescribed s z := by
          rw [hΦ]; simp [hrep.2]
        rw [hΦP]
        calc |Fr (z, σ)| ≤ Sides.price s.length 32 *
              |X.offTwo s z (B.hits R) (S.retimeClocks (rho R.freeSlots (B.γ z) σ)) u v| := hb
          _ ≤ Sides.price s.length 32 * (Sides.price s.length b * X.offPrescribed s z) :=
              mul_le_mul_of_nonneg_left hoff (hpos 32)
          _ = Sides.price s.length 32 * Sides.price s.length b * X.offPrescribed s z +
                0 * Φ l2 z (σ l2) := by ring
    · refine ⟨Sides.price s.length 32 * Sides.price s.length a,
        Sides.price s.length 32 * Sides.price s.length a,
        mul_nonneg (hpos 32) (hpos _), mul_le_mul_of_nonneg_left hpa (hpos 32),
        mul_nonneg (hpos 32) (hpos _), mul_le_mul_of_nonneg_left hpa (hpos 32), ?_⟩
      intro z σ
      rcases hpt z σ with h | ⟨hz, hcom, hb⟩
      · exact Or.inl h
      · refine Or.inr ?_
        have hdist := hDi' (fun heq hmem => hrep ⟨heq, hmem⟩) z hz
          (rho R.freeSlots (B.γ z) σ) hcom
        rw [hfee z _ l1, hfee z _ l2, hρΦ l1 hav1 z σ, hρΦ l2 hav2 z σ] at hdist
        calc |Fr (z, σ)| ≤ Sides.price s.length 32 *
              |X.offTwo s z (B.hits R) (S.retimeClocks (rho R.freeSlots (B.γ z) σ)) u v| := hb
          _ ≤ Sides.price s.length 32 *
              (Sides.price s.length a * (Φ l1 z (σ l1) + Φ l2 z (σ l2))) :=
              mul_le_mul_of_nonneg_left hdist (hpos 32)
          _ = Sides.price s.length 32 * Sides.price s.length a * Φ l1 z (σ l1) +
                Sides.price s.length 32 * Sides.price s.length a * Φ l2 z (σ l2) := by ring
  obtain ⟨c1, c2, hc1, hc1C, hc2, hc2C, hpt3⟩ := hpt2
  have hOldMaj : ∀ l : SKUpper.Level, l ∈ Set.range B.oldTime → ∀ w : SKUpper.Level,
      Majorant X.χ (fun z => Φ l z w) (Sides.price s.length t * X.r ^ 3) := by
    intro l hl w
    have e : (fun z => Φ l z w) = X.offPrescribed s := by
      funext z; rw [hΦ]; simp [hl]
    rw [e]; exact hPmaj
  have hFreeMaj : ∀ l : SKUpper.Level, l ∉ Set.range B.oldTime → ∀ w : SKUpper.Level,
      Majorant X.χ (fun z => Φ l z w) (Jf w) := by
    intro l hl w
    have e : (fun z => Φ l z w) = X.offFresh s w := by
      funext z; rw [hΦ]; simp [hl]
    rw [e]; exact hJfm w
  obtain ⟨Kt, hKt⟩ : ∃ K : ℝ, K = Sides.price s.length t * X.r ^ 3 := ⟨_, rfl⟩
  obtain ⟨Kf, hKf⟩ : ∃ K : ℝ, K = Sides.price s.length (max t f) * X.r ^ 3 := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ K : ℝ, K = Sides.price s.length 32 * Sides.price s.length (max a b) :=
    ⟨_, rfl⟩
  rw [← hKt] at hOldMaj
  rw [← hCc] at hc1C hc2C hCc0
  have hKt0 : 0 ≤ Kt := by rw [hKt]; exact mul_nonneg (hpos t) hr3
  have hKf0 : 0 ≤ Kf := by rw [hKf]; exact mul_nonneg (hpos _) hr3
  have hCc0' : 0 ≤ Cc := by rw [hCc]; exact mul_nonneg (hpos 32) (hpos _)
  have hKtKf : Kt ≤ Kf := by
    rw [hKt, hKf]
    exact mul_le_mul_of_nonneg_right (price_le_of_le _ _ _ (le_max_left _ _)) hr3
  have hJfKf : ∫ w, Jf w ∂(SKUpper.freeMeasure X.D) ≤ Kf := by
    rw [hKf]
    exact hJfI.trans (mul_le_mul_of_nonneg_right (price_le_of_le _ _ _ (le_max_right _ _)) hr3)
  have hmain : ∃ (T : List SKSharp.Heat.ClockLevel) (K : ℝ), T.Nodup ∧ T ⊆ R.freeSlots ∧
      K ≤ 2 * Cc * Kf ∧ ∀ τ : SKSharp.Heat.Placement.Times,
        Majorant X.χ (fun x => |integrateSlots (SKUpper.freeMeasure X.D)
          (fun γ => Fr (x, γ)) T τ|) K := by
    by_cases hl1r : l1 ∈ Set.range B.oldTime <;> by_cases hl2r : l2 ∈ Set.range B.oldTime
    ·
      refine ⟨[], c1 * Kt + c2 * Kt, List.nodup_nil, List.nil_subset _, ?_, ?_⟩
      · have e1 : c1 * Kt ≤ Cc * Kf :=
          (mul_le_mul_of_nonneg_right hc1C hKt0).trans (mul_le_mul_of_nonneg_left hKtKf hCc0')
        have e2 : c2 * Kt ≤ Cc * Kf :=
          (mul_le_mul_of_nonneg_right hc2C hKt0).trans (mul_le_mul_of_nonneg_left hKtKf hCc0')
        have e3 : 2 * Cc * Kf = Cc * Kf + Cc * Kf := by ring
        linarith
      · intro τ
        exact maj_comb hc1 hc2 (hOldMaj l1 hl1r (τ l1)) (hOldMaj l2 hl2r (τ l2)) (fun z => hpt3 z τ)
    ·
      have hl2f : l2 ∈ R.freeSlots := hav2.resolve_left hl2r
      have hne : l1 ≠ l2 := fun h => hl2r (h ▸ hl1r)
      refine ⟨[l2], c1 * Kt + c2 * Kf, by simp, ?_, ?_, ?_⟩
      · intro w hw
        rw [List.mem_singleton.mp hw]; exact hl2f
      · have e1 : c1 * Kt ≤ Cc * Kf :=
          (mul_le_mul_of_nonneg_right hc1C hKt0).trans (mul_le_mul_of_nonneg_left hKtKf hCc0')
        have e2 : c2 * Kf ≤ Cc * Kf := mul_le_mul_of_nonneg_right hc2C hKf0
        have e3 : 2 * Cc * Kf = Cc * Kf + Cc * Kf := by ring
        linarith
      · intro τ
        have hper : ∀ r, Majorant X.χ (fun z => |Fr (z, Function.update τ l2 r)|)
            (c1 * Kt + c2 * Jf r) := by
          intro r
          have hG : ∀ z, Fr (z, Function.update τ l2 r) = 0 ∨
              |Fr (z, Function.update τ l2 r)| ≤ c1 * Φ l1 z (τ l1) + c2 * Φ l2 z r := by
            intro z
            have h := hpt3 z (Function.update τ l2 r)
            rwa [Function.update_of_ne hne, Function.update_self] at h
          exact maj_comb hc1 hc2 (hOldMaj l1 hl1r (τ l1)) (hFreeMaj l2 hl2r r) hG
        have hint := SKSharp.Heat.Spine.inner_single_price hFm hC0 hCb [] l2 τ
          (fun r => c1 * Kt + c2 * Jf r) ((integrable_const _).add (hJf.const_mul c2)) hper
        exact hint.enlarge (int_affine2 hνmass hJf hJfKf (mul_nonneg hc1 hKt0) hc2)
    ·
      have hl1f : l1 ∈ R.freeSlots := hav1.resolve_left hl1r
      have hne : l2 ≠ l1 := fun h => hl1r (h ▸ hl2r)
      refine ⟨[l1], c2 * Kt + c1 * Kf, by simp, ?_, ?_, ?_⟩
      · intro w hw
        rw [List.mem_singleton.mp hw]; exact hl1f
      · have e1 : c2 * Kt ≤ Cc * Kf :=
          (mul_le_mul_of_nonneg_right hc2C hKt0).trans (mul_le_mul_of_nonneg_left hKtKf hCc0')
        have e2 : c1 * Kf ≤ Cc * Kf := mul_le_mul_of_nonneg_right hc1C hKf0
        have e3 : 2 * Cc * Kf = Cc * Kf + Cc * Kf := by ring
        linarith
      · intro τ
        have hper : ∀ r, Majorant X.χ (fun z => |Fr (z, Function.update τ l1 r)|)
            (c2 * Kt + c1 * Jf r) := by
          intro r
          have hG : ∀ z, Fr (z, Function.update τ l1 r) = 0 ∨
              |Fr (z, Function.update τ l1 r)| ≤ c1 * Φ l1 z r + c2 * Φ l2 z (τ l2) := by
            intro z
            have h := hpt3 z (Function.update τ l1 r)
            rwa [Function.update_of_ne hne, Function.update_self] at h
          exact (maj_comb hc1 hc2 (hFreeMaj l1 hl1r r) (hOldMaj l2 hl2r (τ l2)) hG).enlarge
            (le_of_eq (by ring))
        have hint := SKSharp.Heat.Spine.inner_single_price hFm hC0 hCb [] l1 τ
          (fun r => c2 * Kt + c1 * Jf r) ((integrable_const _).add (hJf.const_mul c1)) hper
        exact hint.enlarge (int_affine2 hνmass hJf hJfKf (mul_nonneg hc2 hKt0) hc1)
    ·
      have hl1f : l1 ∈ R.freeSlots := hav1.resolve_left hl1r
      have hl2f : l2 ∈ R.freeSlots := hav2.resolve_left hl2r
      by_cases hl12 : l1 = l2
      ·
        refine ⟨[l1], (c1 + c2) * Kf, by simp, ?_, ?_, ?_⟩
        · intro w hw
          rw [List.mem_singleton.mp hw]; exact hl1f
        · have h := mul_le_mul_of_nonneg_right (add_le_add hc1C hc2C) hKf0
          have e : 2 * Cc * Kf = (Cc + Cc) * Kf := by ring
          linarith
        · intro τ
          have hper : ∀ r, Majorant X.χ (fun z => |Fr (z, Function.update τ l1 r)|)
              ((c1 + c2) * Jf r) := by
            intro r
            have hG : ∀ z, Fr (z, Function.update τ l1 r) = 0 ∨
                |Fr (z, Function.update τ l1 r)| ≤ c1 * Φ l1 z r + c2 * Φ l1 z r := by
              intro z
              have h := hpt3 z (Function.update τ l1 r)
              rw [← hl12, Function.update_self] at h
              exact h
            exact (maj_comb hc1 hc2 (hFreeMaj l1 hl1r r) (hFreeMaj l1 hl1r r) hG).enlarge
              (le_of_eq (by ring))
          have hint := SKSharp.Heat.Spine.inner_single_price hFm hC0 hCb [] l1 τ
            (fun r => (c1 + c2) * Jf r) (hJf.const_mul (c1 + c2)) hper
          refine hint.enlarge ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hJfKf (add_nonneg hc1 hc2)
      ·
        refine ⟨[l1, l2], (∫ r, c1 * Jf r ∂(SKUpper.freeMeasure X.D)) +
          ∫ w, c2 * Jf w ∂(SKUpper.freeMeasure X.D), ?_, ?_, ?_, ?_⟩
        · simp [hl12]
        · intro w hw
          rcases List.mem_cons.mp hw with h | h
          · rw [h]; exact hl1f
          · rw [List.mem_singleton.mp h]; exact hl2f
        · have e1 : ∫ r, c1 * Jf r ∂(SKUpper.freeMeasure X.D) ≤ c1 * Kf := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJfKf hc1
          have e2 : ∫ w, c2 * Jf w ∂(SKUpper.freeMeasure X.D) ≤ c2 * Kf := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJfKf hc2
          have e3 : c1 * Kf ≤ Cc * Kf := mul_le_mul_of_nonneg_right hc1C hKf0
          have e4 : c2 * Kf ≤ Cc * Kf := mul_le_mul_of_nonneg_right hc2C hKf0
          have e5 : 2 * Cc * Kf = Cc * Kf + Cc * Kf := by ring
          linarith
        · intro τ
          have hper2 : ∀ r w, Majorant X.χ
              (fun z => |Fr (z, Function.update (Function.update τ l1 r) l2 w)|)
              (c1 * Jf r + c2 * Jf w) := by
            intro r w
            have hG : ∀ z, Fr (z, Function.update (Function.update τ l1 r) l2 w) = 0 ∨
                |Fr (z, Function.update (Function.update τ l1 r) l2 w)| ≤
                  c1 * Φ l1 z r + c2 * Φ l2 z w := by
              intro z
              have h := hpt3 z (Function.update (Function.update τ l1 r) l2 w)
              rwa [Function.update_of_ne hl12, Function.update_self, Function.update_self] at h
            exact maj_comb hc1 hc2 (hFreeMaj l1 hl1r r) (hFreeMaj l2 hl2r w) hG
          exact two_slot hνmass hFm hC0 hCb l1 l2 τ (hJf.const_mul c1) (hJf.const_mul c2)
            (fun r => mul_nonneg hc1 (hJf0 r)) (fun w => mul_nonneg hc2 (hJf0 w)) hper2
  obtain ⟨T, K, hTnd, hTsub, hK, hP⟩ := hmain
  have hsnd : R.freeSlots.Nodup := SKSharp.Heat.Placement.freeSlots_unique hU hRR
  have hbd := SKSharp.Heat.Placement.integrateSlots_inner_price hνmass hFm hC0 hCb hsnd hTnd
    hTsub (B.γ 0) hP
  have hregm : MeasurableSet X.region := LowerFork.retainedRegion_measurable _ _ _ _ _ _
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregm
  have hconv : ∫ x, |B.moving R x| ∂X.χ =
      ∫ x, |integrateSlots (SKUpper.freeMeasure X.D) (fun γ => Fr (x, γ)) R.freeSlots (B.γ 0)| ∂X.χ := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    have e1 : (fun γ => Fr (x, γ)) = fun γ => B.move R x (rho R.freeSlots (B.γ x) γ) := by
      funext γ; rw [hFrdef, Set.indicator_of_mem hx]
    have e2 := integrateSlots_rho (ν := SKUpper.freeMeasure X.D) R.freeSlots (B.γ x)
      (B.move R x) R.freeSlots (fun u hu => hu) (B.γ 0)
    have e3 := integrateSlots_congr_off (ν := SKUpper.freeMeasure X.D) (B.move R x) R.freeSlots
      (rho R.freeSlots (B.γ x) (B.γ 0)) (B.γ x) (fun l hl => by simp [rho, hl])
    rw [e1, e2, e3]
    rfl
  have hfin : 2 * Cc * Kf ≤ Sides.price s.length (33 + max a b + max t f) * X.r ^ 3 := by
    rw [hCc, hKf]
    have hA : 0 ≤ Sides.price s.length 32 * Sides.price s.length (max a b) :=
      mul_nonneg (hpos 32) (hpos _)
    have hBv : 0 ≤ Sides.price s.length (max t f) := hpos _
    have hAB : 0 ≤ Sides.price s.length 32 * Sides.price s.length (max a b) *
        Sides.price s.length (max t f) := mul_nonneg hA hBv
    have h2 : 2 * (Sides.price s.length 32 * Sides.price s.length (max a b)) *
        Sides.price s.length (max t f) ≤ Sides.price s.length 1 *
          (Sides.price s.length 32 * Sides.price s.length (max a b)) *
          Sides.price s.length (max t f) := by
      calc 2 * (Sides.price s.length 32 * Sides.price s.length (max a b)) *
            Sides.price s.length (max t f)
          = 2 * (Sides.price s.length 32 * Sides.price s.length (max a b) *
            Sides.price s.length (max t f)) := by ring
        _ ≤ Sides.price s.length 1 * (Sides.price s.length 32 * Sides.price s.length (max a b) *
            Sides.price s.length (max t f)) := mul_le_mul_of_nonneg_right (two_le_price _) hAB
        _ = _ := by ring
    have e : Sides.price s.length 1 * (Sides.price s.length 32 * Sides.price s.length (max a b)) *
        Sides.price s.length (max t f) = Sides.price s.length (33 + max a b + max t f) := by
      rw [← mul_assoc, price_mul, price_mul, price_mul]
    calc 2 * (Sides.price s.length 32 * Sides.price s.length (max a b)) *
          (Sides.price s.length (max t f) * X.r ^ 3)
        = (2 * (Sides.price s.length 32 * Sides.price s.length (max a b)) *
          Sides.price s.length (max t f)) * X.r ^ 3 := by ring
      _ ≤ (Sides.price s.length 1 * (Sides.price s.length 32 * Sides.price s.length (max a b)) *
          Sides.price s.length (max t f)) * X.r ^ 3 := mul_le_mul_of_nonneg_right h2 hr3
      _ = Sides.price s.length (33 + max a b + max t f) * X.r ^ 3 := by rw [e]
  unfold OffPanel.paid Bill
  refine ⟨hMint, ?_⟩
  rw [hconv]
  exact hbd.trans (hK.trans hfin)

end SKSharp.Lower.Proofs
