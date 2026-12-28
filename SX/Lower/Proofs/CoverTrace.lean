module
public import SX.Lower.Statements.Prescribed
public import LowerTranslatedBudget
public import HeatFarEnvelope
public import LowerMarkList
public import LowerDepthScale
public import LowerBudgetEnvelope
public import ExactOrder
public import Separation
public import SidesGrowth

namespace SKSharp.Lower.Proofs

open MeasureTheory

private theorem maj_const {T : Type*} [MeasurableSpace T] (χ : Measure T) [IsFiniteMeasure χ]
    (c : ℝ) (hc : 0 ≤ c) (hm : χ.real Set.univ ≤ 1) :
    SKSharp.Moving.Majorant χ (fun _ => c) c := by
  refine ⟨fun _ => c, integrable_const c, ?_, Filter.Eventually.of_forall fun _ => ⟨hc, le_rfl⟩⟩
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left hc hm

private theorem maj_sum {T ι : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
    (s : Finset ι) (f : ι → T → ℝ) (C : ι → ℝ)
    (h : ∀ i ∈ s, SKSharp.Moving.Majorant χ (f i) (C i)) :
    SKSharp.Moving.Majorant χ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, integrable_const (0:ℝ), by simp,
      Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem offset_data {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hr : 0 ≤ X.r) (s : SKSharp.History.Word) (e : Bool) :
    ∃ m, m ≤ s.length ∧ 0 ≤ X.offset s e ∧ X.offset s e ≤ 2 * SKSharp.LowerFork.shift X.r m ∧
      (X.width s = SKSharp.LowerFork.width X.r m ∨ (X.offset s e = 0 ∧ X.width s = X.r)) := by
  cases s with
  | nil =>
    refine ⟨0, Nat.zero_le _, le_rfl, ?_, Or.inr ⟨rfl, rfl⟩⟩
    exact mul_nonneg zero_le_two (SKSharp.LowerFork.shift_nonneg hr 0)
  | cons h t =>
    have hO : X.offset (h :: t) e =
        if e then 2 * SKSharp.LowerFork.shift X.r t.length
        else SKSharp.LowerFork.shift X.r t.length := rfl
    have hW : X.width (h :: t) = SKSharp.LowerFork.width X.r t.length := rfl
    have hs0 := SKSharp.LowerFork.shift_nonneg hr t.length
    refine ⟨t.length, Nat.le_succ _, ?_, ?_, Or.inl hW⟩
    · rw [hO]; split_ifs <;> linarith
    · rw [hO]; split_ifs <;> linarith

private theorem pos_data {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hr : 0 ≤ X.r) (s : SKSharp.History.Word) (i : Fin s.length) :
    ∃ m, m ≤ s.length ∧ 0 ≤ X.offsets s i ∧ X.offsets s i ≤ 2 * SKSharp.LowerFork.shift X.r m ∧
      (X.widths s i = SKSharp.LowerFork.width X.r m ∨
        (X.offsets s i = 0 ∧ X.widths s i = X.r)) := by
  induction s with
  | nil => exact i.elim0
  | cons h t ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · obtain ⟨m, hm, h1, h2, h3⟩ := ih j
      have hO : X.offsets (h :: t) j.castSucc = X.offsets t j := by
        simp [SKSharp.Low.Sample.offsets]
      have hW : X.widths (h :: t) j.castSucc = X.widths t j := by
        simp [SKSharp.Low.Sample.widths]
      rw [hO, hW]
      exact ⟨m, Nat.le_succ_of_le hm, h1, h2, h3⟩
    · obtain ⟨m, hm, h1, h2, h3⟩ := offset_data X hr t h
      have hO : X.offsets (h :: t) (Fin.last t.length) = X.offset t h := by
        simp [SKSharp.Low.Sample.offsets]
      have hW : X.widths (h :: t) (Fin.last t.length) = X.width t := by
        simp [SKSharp.Low.Sample.widths]
      rw [hO, hW]
      exact ⟨m, Nat.le_succ_of_le hm, h1, h2, h3⟩

private theorem index_data {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hr : 0 ≤ X.r) (s : SKSharp.History.Word) (e : Bool) (k : SKSharp.Low.Index s) :
    ∃ m, m ≤ s.length ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 2 * SKSharp.LowerFork.shift X.r m ∧
      (∀ x, X.oldLevel s e x k = SKSharp.LowerFork.translatedMark u x) ∧
      (X.oldWidth s k = SKSharp.LowerFork.width X.r m ∨
        (u = 0 ∧ X.oldWidth s k = X.r)) := by
  cases k with
  | none =>
    obtain ⟨m, hm, h1, h2, h3⟩ := offset_data X hr s e
    exact ⟨m, hm, X.offset s e, h1, h2, fun x => rfl, h3⟩
  | some i =>
    obtain ⟨m, hm, h1, h2, h3⟩ := pos_data X hr s i
    exact ⟨m, hm, X.offsets s i, h1, h2, fun x => rfl, h3⟩

private theorem farEnv_congr {D : SKUpper.Trial} (hρ : 0 < D.ρ) {w w' : ℝ} {m m' j : ℕ}
    (hw : w = w') (hm : m = m') (t p q s : SKUpper.Level) :
    SKSharp.Heat.Spine.farEnvelope D hρ w m j t p q s =
      SKSharp.Heat.Spine.farEnvelope D hρ w' m' j t p q s := by
  subst hw; subst hm; rfl

private theorem key_nat : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private theorem final_ineq (Pn len : ℕ) (M2 R4 : ℝ) (hM : 0 ≤ M2) (hR : 0 ≤ R4) :
    M2 + ((len:ℝ) + 1) * (((len:ℝ) + 1) * (5 * ((2:ℝ) ^ (Pn * (len + 1) ^ 2) * M2 + 4 * R4))) ≤
      (2:ℝ) ^ ((4 * Pn + 16) * (len - 1 + 1) ^ 2) * (M2 + R4) := by
  obtain ⟨t, ht⟩ : ∃ t, t = (len - 1 + 1) ^ 2 := ⟨_, rfl⟩
  rw [← ht]
  have hTt : (len + 1) ^ 2 ≤ 4 * t := by
    rcases len with _ | k
    · simp [ht]
    · have hk : k + 1 - 1 + 1 = k + 1 := by omega
      rw [ht, hk]
      nlinarith
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTR : ((len:ℝ) + 1) * ((len:ℝ) + 1) ≤ 4 * (t:ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hTt
    push_cast at h
    nlinarith [h]
  have ht1R : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht1
  have hY1 : (1:ℝ) ≤ (2:ℝ) ^ (4 * Pn * t) := one_le_pow₀ (by norm_num)
  have hXY : (2:ℝ) ^ (Pn * (len + 1) ^ 2) ≤ (2:ℝ) ^ (4 * Pn * t) := by
    apply pow_le_pow_right₀ (by norm_num)
    have h := Nat.mul_le_mul_left Pn hTt
    rw [show 4 * Pn * t = Pn * (4 * t) by ring]
    exact h
  have hW4 : (4 * (t:ℝ) + 1) ≤ (2:ℝ) ^ (4 * t) := by
    have h := key_nat (4 * t)
    have h' : ((4 * t + 1 : ℕ) : ℝ) ≤ ((2 ^ (4 * t) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hZeq : (2:ℝ) ^ (16 * t) = ((2:ℝ) ^ (4 * t)) ^ 4 := by
    rw [← pow_mul]; congr 1; ring
  have h80 : 80 * (t:ℝ) ≤ (4 * (t:ℝ) + 1) ^ 4 := by
    nlinarith [ht1R, sq_nonneg (t:ℝ)]
  have h4 : (4 * (t:ℝ) + 1) ^ 4 ≤ ((2:ℝ) ^ (4 * t)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hW4 4
  have hZ80 : 80 * (t:ℝ) ≤ (2:ℝ) ^ (16 * t) := by
    rw [hZeq]; linarith
  have hZ1 : 1 + 20 * (t:ℝ) ≤ (2:ℝ) ^ (16 * t) := by
    rw [hZeq]; linarith
  have hprice : (2:ℝ) ^ ((4 * Pn + 16) * t) = (2:ℝ) ^ (4 * Pn * t) * (2:ℝ) ^ (16 * t) := by
    rw [← pow_add]; congr 1; ring
  rw [hprice]
  set Y := (2:ℝ) ^ (4 * Pn * t) with hYdef
  set Z := (2:ℝ) ^ (16 * t) with hZdef
  set X := (2:ℝ) ^ (Pn * (len + 1) ^ 2) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hT0 : 0 ≤ ((len:ℝ) + 1) * ((len:ℝ) + 1) := by positivity
  have h5 : ((len:ℝ) + 1) * ((len:ℝ) + 1) * X ≤ 4 * (t:ℝ) * Y :=
    mul_le_mul hTR hXY hX0 (by positivity)
  have claim1 : 1 + 5 * (((len:ℝ) + 1) * ((len:ℝ) + 1)) * X ≤ Y * Z := by
    nlinarith [mul_le_mul_of_nonneg_left hZ1 hY0]
  have claim2 : 20 * (((len:ℝ) + 1) * ((len:ℝ) + 1)) ≤ Y * Z := by
    have hZY : Z ≤ Y * Z := le_mul_of_one_le_left (by positivity) hY1
    nlinarith
  have hexp : M2 + ((len:ℝ) + 1) * (((len:ℝ) + 1) * (5 * (X * M2 + 4 * R4))) =
      M2 * (1 + 5 * (((len:ℝ) + 1) * ((len:ℝ) + 1)) * X) +
        20 * (((len:ℝ) + 1) * ((len:ℝ) + 1)) * R4 := by ring
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_right claim1 hM, mul_le_mul_of_nonneg_right claim2 hR]

public theorem CoverTrace : SKSharp.Low.CoverTraceStatement := by
  unfold SKSharp.Low.CoverTraceStatement
  intro hIn
  unfold SKSharp.Low.Uniform
  intro P
  obtain ⟨C₀, hGeo⟩ := hIn.geo P
  have hη : 0 < P.η := by
    unfold SKSharp.Low.Parameters.η
    exact div_pos (by linarith [P.J.width]) (by norm_num)
  have hbuf : 2 * P.η ≤ P.J.c - P.J.a := by
    unfold SKSharp.Low.Parameters.η
    linarith [P.J.width]
  obtain ⟨Pn, H, hH, hEv⟩ :=
    SKSharp.LowerFork.retained_translated_budget (A := 4) P.hβ P.J hη hbuf 4
  refine ⟨4 * Pn + 16, ?_⟩
  unfold SKSharp.Low.Along at hGeo ⊢
  filter_upwards [hGeo] with b hb
  filter_upwards [hb, hEv] with n hnb hnEv
  intro X hXb hXn
  have hG : X.Geo C₀ := hnb X hXb hXn
  subst hXn
  have : IsFiniteMeasure X.χ := hG.finite
  obtain ⟨B₀, M₀, hDes⟩ := hG.design
  have hmass : X.χ.real Set.univ ≤ 1 := hG.mass_le
  have hn2 : 0 < X.n := by have := X.hn; omega
  have hrnn : 0 ≤ X.r := (SKSharp.radius_pos hn2).le
  have hrpos : 0 < X.r := SKSharp.radius_pos hn2
  have hr1 : X.r ≤ 1 := SKSharp.radius_le hn2
  have hVol : X.χ ≤ volume := Measure.restrict_le_self
  have hS : ∀ᵐ x ∂X.χ, x ∈ X.region :=
    ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  have hfit : 2 * SKSharp.LowerFork.shift X.r X.d ≤ P.η := X.fit
  have hθ : 0 < SKSharp.BudgetScale.threshold X.n := by
    unfold SKSharp.BudgetScale.threshold
    exact Real.rpow_pos_of_pos hrpos _
  have hwindow : ∀ u : ℝ, 0 ≤ u → u ≤ P.η → ∀ x ∈ X.region, 0 ≤ x + u ∧ x + u ≤ 1 := by
    intro u hu0 huη x hx
    have hb := SKSharp.LowerFork.retainedRegion_buffer (D := X.D) (J := P.J) (l := X.t)
      (L := X.L) (r := X.r) (η := P.η) hx
    have hq1 := P.J.top.2
    have hqc := P.J.interior
    have ha := P.J.start
    constructor <;> linarith [hb.1, hb.2]
  intro s hs e q z
  have hgc := hnEv (2 * s.length + 1) s.length (by omega) ⟨s.length + 1, by omega⟩
    (fun i hi => X.least i (lt_of_lt_of_le hi hs)) X.b X.hb hDes X.formula X.hN X.hρ X.hs hVol hS
  obtain ⟨hwin, hG0, hGi⟩ := hgc
  have h4 : X.r ^ (4:ℝ) = X.r ^ 4 := by
    rw [← Real.rpow_natCast]; norm_num
  have hconv : X.r ^ ((4:ℝ) * ((s.length:ℝ) + 1)) ≤ X.r ^ 4 := by
    rw [← h4]
    exact Real.rpow_le_rpow_of_exponent_ge hrpos hr1
      (by have : (0:ℝ) ≤ s.length := Nat.cast_nonneg _; linarith)
  have hbud : ∀ (m : ℕ) (u W : ℝ), m ≤ s.length → 0 ≤ u →
      u ≤ 2 * SKSharp.LowerFork.shift X.r m →
      (W = SKSharp.LowerFork.width X.r m ∨ (u = 0 ∧ W = X.r)) →
      ∃ a : SKSharp.Path.Budget, a.Valid X.D X.χ (SKSharp.LowerFork.translatedMark u) ∧
        a.h = Real.sqrt X.r ∧ a.w = W ∧ a.j = 2 * s.length + 1 ∧
        SKSharp.Moving.primary a (SKSharp.BudgetScale.threshold X.n) ≤
          (2:ℝ) ^ (Pn * (s.length + 1) ^ 2) ∧
        SKSharp.Moving.secondary a (SKSharp.BudgetScale.threshold X.n) ≤ X.r ^ 4 := by
    intro m u W hm hu0 hu1 hW
    rcases hW with rfl | ⟨rfl, rfl⟩
    · obtain ⟨a, hV, hh, hw, hj, hR, hp, hsc⟩ := hGi m hm u ⟨hu0, hu1⟩
      exact ⟨a, hV, hh, hw, hj, hp, le_trans hsc hconv⟩
    · obtain ⟨a, hV, hh, hw, hj, hR, hp, hsc⟩ := hG0
      exact ⟨a, hV, hh, hw, hj, hp, le_trans hsc hconv⟩
  have hIdx : ∀ k : SKSharp.Low.Index s, ∃ a : SKSharp.Path.Budget, ∃ u : ℝ,
      (∀ x, X.oldLevel s e x k = SKSharp.LowerFork.translatedMark u x) ∧
      a.Valid X.D X.χ (SKSharp.LowerFork.translatedMark u) ∧ a.h = Real.sqrt X.r ∧
      a.w = X.oldWidth s k ∧ a.j = 2 * s.length + 1 ∧
      SKSharp.Moving.primary a (SKSharp.BudgetScale.threshold X.n) ≤
        (2:ℝ) ^ (Pn * (s.length + 1) ^ 2) ∧
      SKSharp.Moving.secondary a (SKSharp.BudgetScale.threshold X.n) ≤ X.r ^ 4 ∧
      0 ≤ u ∧ u ≤ Real.sqrt X.r ∧ u ≤ P.η := by
    intro k
    obtain ⟨m, hm, u, hu0, hu1, hEq, hW⟩ := index_data X hrnn s e k
    obtain ⟨a, hV, hh, hw, hj, hp, hsc⟩ := hbud m u _ hm hu0 hu1 hW
    have hsm := SKSharp.LowerFork.shift_mono_public hrnn hm
    have hsd := SKSharp.LowerFork.shift_mono_public hrnn hs
    have hwin' : 2 * SKSharp.LowerFork.shift X.r s.length ≤ Real.sqrt X.r := hwin
    refine ⟨a, u, hEq, hV, hh, hw, hj, hp, hsc, hu0, ?_, ?_⟩
    · linarith
    · linarith
  have hM2nn : 0 ≤ SKSharp.Path.replicaMoment X.D q 1 2 := by
    unfold SKSharp.Path.replicaMoment
    exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hM2 : (∫ y, |SKUpper.centeredOverlap X.D q y| ^ 2 ∂SKUpper.replicaLaw X.D q) =
      SKSharp.Path.replicaMoment X.D q 1 2 := by
    unfold SKSharp.Path.replicaMoment
    simp only [SKUpper.centeredOverlap, div_one]
  have h32 : (2:ℝ) ^ 2 = 4 := by norm_num
  have hpair : ∀ i k : SKSharp.Low.Index s, SKSharp.Moving.Majorant X.χ
      (fun x => SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i) (2 * (s.length + 1)) 2
        (X.oldLevel s e x i) (X.oldLevel s e x k) q z)
      (5 * ((2:ℝ) ^ (Pn * (s.length + 1) ^ 2) * SKSharp.Path.replicaMoment X.D q 1 2 +
        4 * X.r ^ 4)) := by
    intro i k
    obtain ⟨a, u, hEi, hV, hh, hw, hj, hp, hsc, hu0, hu1, huη⟩ := hIdx i
    obtain ⟨-, v, hEk, -, -, -, -, -, -, hv0, hv1, -⟩ := hIdx k
    have hm2 : a.j + 1 = 2 * (s.length + 1) := by omega
    have hp' : ∀ᵐ x ∂X.χ, SKSharp.Moving.eligible a (SKSharp.LowerFork.translatedMark u x) 0
        (SKSharp.LowerFork.translatedMark v x) := by
      filter_upwards [hS] with x hx
      have hw' := hwindow u hu0 huη x hx
      exact SKSharp.LowerFork.translatedMark_eligible hu0 hv0 (by rw [hh]; exact hu1)
        (by rw [hh]; exact hv1) ⟨hw'.1, hw'.2⟩
    have hmaj := SKSharp.Heat.Spine.farEnvelope_majorant X.D hV hθ
      (by rw [hh]; exact Real.sqrt_nonneg _) q z 2 (fun x => SKSharp.LowerFork.translatedMark v x) hp'
    have h1 : SKSharp.Moving.primary a (SKSharp.BudgetScale.threshold X.n) *
        SKSharp.Path.replicaMoment X.D q 1 2 ≤
        (2:ℝ) ^ (Pn * (s.length + 1) ^ 2) * SKSharp.Path.replicaMoment X.D q 1 2 :=
      mul_le_mul_of_nonneg_right hp hM2nn
    have h2 : SKSharp.Moving.secondary a (SKSharp.BudgetScale.threshold X.n) * 4 ≤ X.r ^ 4 * 4 :=
      mul_le_mul_of_nonneg_right hsc (by norm_num)
    refine (hmaj.mono ?_).enlarge ?_
    · refine Filter.Eventually.of_forall fun x => le_of_eq ?_
      simp only [hEi x, hEk x]
      exact farEnv_congr X.ht.1 hw.symm hm2.symm _ _ _ _
    · rw [hM2, h32]
      nlinarith [h1, h2]
  have htot := maj_sum (ι := SKSharp.Low.Index s) Finset.univ
    (fun i x => ∑ k : SKSharp.Low.Index s, SKSharp.Heat.Spine.farEnvelope X.D X.ht.1
      (X.oldWidth s i) (2 * (s.length + 1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k) q z)
    (fun _ => ∑ _k : SKSharp.Low.Index s, 5 * ((2:ℝ) ^ (Pn * (s.length + 1) ^ 2) *
        SKSharp.Path.replicaMoment X.D q 1 2 + 4 * X.r ^ 4))
    (fun i _ => maj_sum (ι := SKSharp.Low.Index s) Finset.univ
      (fun k x => SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i) (2 * (s.length + 1))
        2 (X.oldLevel s e x i) (X.oldLevel s e x k) q z)
      (fun _ => 5 * ((2:ℝ) ^ (Pn * (s.length + 1) ^ 2) *
        SKSharp.Path.replicaMoment X.D q 1 2 + 4 * X.r ^ 4))
      (fun k _ => hpair i k))
  have hconst := maj_const X.χ (SKSharp.Path.replicaMoment X.D q 1 2) hM2nn hmass
  have hcard : (∑ _i : SKSharp.Low.Index s, ∑ _k : SKSharp.Low.Index s,
      5 * ((2:ℝ) ^ (Pn * (s.length + 1) ^ 2) * SKSharp.Path.replicaMoment X.D q 1 2 + 4 * X.r ^ 4)) =
      ((s.length:ℝ) + 1) * (((s.length:ℝ) + 1) *
        (5 * ((2:ℝ) ^ (Pn * (s.length + 1) ^ 2) * SKSharp.Path.replicaMoment X.D q 1 2 +
          4 * X.r ^ 4))) := by
    simp [Finset.sum_const, Finset.card_univ]
  have hK : SKSharp.Path.replicaMoment X.D q 1 2 + ∑ _i : SKSharp.Low.Index s, ∑ _k : SKSharp.Low.Index s,
      5 * ((2:ℝ) ^ (Pn * (s.length + 1) ^ 2) * SKSharp.Path.replicaMoment X.D q 1 2 + 4 * X.r ^ 4) ≤
      (2:ℝ) ^ ((4 * Pn + 16) * (s.length - 1 + 1) ^ 2) *
        (SKSharp.Path.replicaMoment X.D q 1 2 + X.r ^ 4) := by
    rw [hcard]
    exact final_ineq Pn s.length _ _ hM2nn (by positivity)
  unfold SKSharp.Low.Sample.cover
  unfold SKSharp.Sides.price SKSharp.Low.depth
  exact (hconst.add htot).enlarge hK

end SKSharp.Lower.Proofs
