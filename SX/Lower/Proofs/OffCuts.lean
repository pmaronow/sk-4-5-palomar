module
public import SX.Lower.Statements.Off
import HeatFarUniform
import LowerTranslatedBudget
import LowerReplicaMoments
import PlacementMultiplicity
import HeatTwoRetime
import HeatTrimSelected
import HeatCubicAssignment
import HeatFarCover
import UPhysicalRoot
import LowerMarkList
import LowerDepthScale
import LowerBudgetEnvelope
import ExactOrder
import RowTransfer
import HeatCombPanel
import PlacementCombFrame

namespace SKSharp.Lower.Proofs

open MeasureTheory Set SKSharp SKSharp.Low

private theorem offset_row {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool) :
    X.offset (row s) e =
      if e then 2 * LowerFork.shift X.r s.length else LowerFork.shift X.r s.length := by
  cases s with
  | nil => rfl
  | cons c t =>
    show X.offset (c :: (t ++ [false])) e = _
    simp only [Sample.offset, List.length_append, List.length_cons, List.length_nil]

private theorem depth_row (s : History.Word) : depth (row s) = s.length := by
  simp [depth, row]

private theorem rm_eq (D : SKUpper.Trial) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    Path.replicaMoment D q 1 2 = replicaVariance D q := by
  rw [← replica_centered_second D hρ q]
  unfold Path.replicaMoment
  congr 1
  funext z
  simp only [SKUpper.centeredOverlap, div_one, sq_abs]

private theorem fc_eq (D : SKUpper.Trial) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    (∫ z, |SKUpper.centeredOverlap D q z| ^ 2 ∂SKUpper.replicaLaw D q) = replicaVariance D q := by
  rw [← replica_centered_second D hρ q]
  congr 1
  funext z
  exact sq_abs _

private theorem two_pow_ge (k : ℕ) : (k:ℝ) + 1 ≤ 2 ^ k := by
  have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  exact_mod_cast h

private theorem num_bounds (Pn N sl : ℕ) (A : ℝ) (_hA : 0 < A) (hAN : A ≤ N) :
    (1:ℝ) + 40 * ((sl:ℝ) + 1) ≤ (2:ℝ) ^ ((Pn + N + 12) * (sl + 1) ^ 2) ∧
    (1 + 10 * ((sl:ℝ) + 1) * (2:ℝ) ^ (Pn * (sl + 1) ^ 2)) * A ≤
      (2:ℝ) ^ ((Pn + N + 12) * (sl + 1) ^ 2) := by
  set t := (sl + 1) ^ 2 with ht
  have hst : sl + 1 ≤ t := by rw [ht]; nlinarith
  have ht1 : 1 ≤ t := by omega
  have hsT : (sl:ℝ) + 1 ≤ (t:ℝ) := by exact_mod_cast hst
  have hZ : (t:ℝ) + 1 ≤ (2:ℝ) ^ t := two_pow_ge t
  have hZ2 : (2:ℝ) ≤ (2:ℝ) ^ t := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht1
  have h12 : (2:ℝ) ^ (12 * t) = ((2:ℝ) ^ t) ^ 12 := by rw [← pow_mul]; ring_nf
  have h11 : (2:ℝ) ^ 11 ≤ ((2:ℝ) ^ t) ^ 11 := pow_le_pow_left₀ (by norm_num) hZ2 11
  have hW : (2:ℝ) ^ 11 * (2:ℝ) ^ t ≤ (2:ℝ) ^ (12 * t) := by
    rw [h12, pow_succ]
    exact mul_le_mul_of_nonneg_right h11 (by positivity)
  have hW' : 2048 * ((sl:ℝ) + 1) ≤ (2:ℝ) ^ (12 * t) := by
    have : (2:ℝ) ^ 11 = 2048 := by norm_num
    nlinarith
  have hN : (N:ℝ) ≤ (2:ℝ) ^ (N * t) := by
    have h1 := two_pow_ge N
    have h2 : (2:ℝ) ^ N ≤ (2:ℝ) ^ (N * t) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right N ht1)
    linarith
  have hY1 : (1:ℝ) ≤ (2:ℝ) ^ (Pn * t) := one_le_pow₀ (by norm_num)
  have hN1 : (1:ℝ) ≤ (2:ℝ) ^ (N * t) := one_le_pow₀ (by norm_num)
  have hsplit : (2:ℝ) ^ ((Pn + N + 12) * t) =
      (2:ℝ) ^ (Pn * t) * ((2:ℝ) ^ (N * t) * (2:ℝ) ^ (12 * t)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hsplit]
  set Y := (2:ℝ) ^ (Pn * t)
  set M := (2:ℝ) ^ (N * t)
  set Z := (2:ℝ) ^ (12 * t)
  have hs0 : (0:ℝ) ≤ (sl:ℝ) := Nat.cast_nonneg _
  have hZ0 : 0 ≤ Z := by positivity
  have hMZ : Z ≤ M * Z := le_mul_of_one_le_left hZ0 hN1
  constructor
  · have hMZ0 : 0 ≤ M * Z := by positivity
    have : Z ≤ Y * (M * Z) := hMZ.trans (le_mul_of_one_le_left hMZ0 hY1)
    nlinarith
  · have hl : 1 + 10 * ((sl:ℝ) + 1) * Y ≤ 11 * ((sl:ℝ) + 1) * Y := by nlinarith
    have hA' : (1 + 10 * ((sl:ℝ) + 1) * Y) * A ≤ 11 * ((sl:ℝ) + 1) * Y * N := by
      have h0 : 0 ≤ 1 + 10 * ((sl:ℝ) + 1) * Y := by positivity
      calc (1 + 10 * ((sl:ℝ) + 1) * Y) * A ≤ (1 + 10 * ((sl:ℝ) + 1) * Y) * N :=
            mul_le_mul_of_nonneg_left hAN h0
        _ ≤ 11 * ((sl:ℝ) + 1) * Y * N :=
            mul_le_mul_of_nonneg_right hl (by positivity)
    have h11' : 11 * ((sl:ℝ) + 1) ≤ Z := by nlinarith
    have : 11 * ((sl:ℝ) + 1) * Y * N ≤ Y * (M * Z) := by
      have hY0 : 0 ≤ Y := by positivity
      have hNM : (N:ℝ) * (11 * ((sl:ℝ) + 1)) ≤ M * Z :=
        mul_le_mul hN h11' (by positivity) (by positivity)
      nlinarith
    linarith

public theorem OffCuts : SKSharp.Low.OffCutsStatement := by
  intro P g0
  have hη : 0 < P.η := by
    unfold Parameters.η
    exact div_pos (by linarith [P.J.width]) (by norm_num)
  have hbuf : 2 * P.η ≤ P.J.c - P.J.a := by
    unfold Parameters.η
    linarith [P.J.width]
  obtain ⟨Pn, H, hH, hEv⟩ :=
    SKSharp.LowerFork.retained_translated_budget (A := 2) P.hβ P.J hη hbuf 4
  refine ⟨Pn + ⌈P.A⌉₊ + 12, ?_⟩
  unfold Along
  refine Filter.Eventually.of_forall fun b => ?_
  filter_upwards [hEv] with n hnEv
  intro X hXb hXn hG hCh
  subst hXn
  have : IsFiniteMeasure X.χ := hG.finite
  obtain ⟨B₀, M₀, hDes⟩ := hG.design
  have hmass : X.χ.real Set.univ ≤ 1 := hG.mass_le
  have hn2 : 0 < X.n := by have := X.hn; omega
  have hrpos : 0 < X.r := SKSharp.radius_pos hn2
  have hr1 : X.r ≤ 1 := SKSharp.radius_le hn2
  have hρ0 : 0 < X.D.ρ := X.ht.1
  have hVol : X.χ ≤ volume := Measure.restrict_le_self
  have hS : ∀ᵐ x ∂X.χ, x ∈ X.region :=
    ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  have hθ : 0 < SKSharp.BudgetScale.threshold X.n := by
    unfold SKSharp.BudgetScale.threshold
    exact Real.rpow_pos_of_pos hrpos _
  have hwindow : ∀ u : ℝ, 0 ≤ u → u ≤ P.η → ∀ x ∈ X.region, x + u ∈ Icc (0:ℝ) 1 := by
    intro u hu0 huη x hx
    have hb := SKSharp.LowerFork.retainedRegion_buffer (D := X.D) (J := P.J) (l := X.t)
      (L := X.L) (r := X.r) (η := P.η) hx
    have hq1 := P.J.top.2
    have hqc := P.J.interior
    have ha := P.J.start
    constructor <;> linarith [hb.1, hb.2]
  intro s hs i j hij B R hR e m hm o ho
  set sl := s.length with hsl
  obtain ⟨hwin, hG0, hGi⟩ := hnEv (4 * sl + 3) sl (by omega) ⟨2 * sl + 2, by omega⟩
    (fun i hi => X.least i (lt_trans hi hs)) X.b X.hb hDes X.formula X.hN X.hρ X.hs hVol hS
  have hdepd : depth (row s) ≤ X.d := by rw [depth_row]; omega
  have hstA := (hCh.stages (row s) hdepd).1
  have hgap := (hCh.gap (row s) hdepd).2
  have hsh0 := SKSharp.LowerFork.shift_nonneg hrpos.le sl
  have hshd : 2 * SKSharp.LowerFork.shift X.r sl ≤ P.η :=
    (mul_le_mul_of_nonneg_left (SKSharp.LowerFork.shift_mono_public hrpos.le hs.le)
      (by norm_num)).trans X.fit
  have hwin' : 2 * SKSharp.LowerFork.shift X.r sl ≤ Real.sqrt X.r := hwin
  have h2r : X.r ^ (2:ℝ) = X.r ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  have hconv : X.r ^ ((2:ℝ) * ((sl:ℝ) + 1)) ≤ X.r ^ 2 := by
    rw [← h2r]
    exact Real.rpow_le_rpow_of_exponent_ge hrpos hr1
      (by have : (0:ℝ) ≤ sl := Nat.cast_nonneg _; linarith)

  have hIdx : ∀ a : OffIndex s, 0 ≤ X.offsets (row s) a ∧
      X.offsets (row s) a ≤ 2 * SKSharp.LowerFork.shift X.r sl ∧
      ∃ bud : SKSharp.Path.Budget,
        bud.Valid X.D X.χ (SKSharp.LowerFork.translatedMark (X.offsets (row s) a)) ∧
        bud.h = Real.sqrt X.r ∧ bud.w = X.widths (row s) a ∧ bud.j = 4 * sl + 3 ∧
        SKSharp.Moving.primary bud (SKSharp.BudgetScale.threshold X.n) ≤
          (2:ℝ) ^ (Pn * (sl + 1) ^ 2) ∧
        SKSharp.Moving.secondary bud (SKSharp.BudgetScale.threshold X.n) ≤ X.r ^ 2 := by
    intro a
    have hst := hstA a
    rw [depth_row] at hst
    rcases hst with ⟨h0, hw⟩ | ⟨i', hi', hu, hw⟩
    · obtain ⟨bud, hV, hh, hww, hj, -, hp, hsc⟩ := hG0
      refine ⟨h0.ge,by rw [h0]; linarith, bud, by rw [h0]; exact hV, hh, by rw [hww, hw]; rfl,
        hj, hp, hsc.trans hconv⟩
    · obtain ⟨bud, hV, hh, hww, hj, -, hp, hsc⟩ := hGi i' hi' _ hu
      have hmono := SKSharp.LowerFork.shift_mono_public hrpos.le hi'
      refine ⟨hu.1, by linarith [hu.2], bud, hV, hh, by rw [hww, hw]; rfl, hj, hp, hsc.trans hconv⟩

  let W : ℝ → Set SKUpper.Level := fun x =>
    Icc (SKSharp.LowerFork.translatedMark 0 x) (X.offEnd s true x)
  have hoffF := offset_row X s false
  have hoffT := offset_row X s true
  simp only [Bool.false_eq_true, ↓reduceIte] at hoffF hoffT
  have hw1 : ∀ x, ∀ e', X.offEnd s e' x ∈ W x := by
    intro x e'
    have he := offset_row X s e'
    refine ⟨SKSharp.Path.level_mono ?_, SKSharp.Path.level_mono ?_⟩
    · show x + 0 ≤ x + X.offset (row s) e'
      rw [he]; split_ifs <;> linarith
    · show x + X.offset (row s) e' ≤ x + X.offset (row s) true
      rw [he, hoffT]; split_ifs <;> linarith
  have hw2 : ∀ x, ∀ a : OffIndex s, X.offOld s x a ∈ W x := by
    intro x a
    obtain ⟨ha0, ha1, -⟩ := hIdx a
    refine ⟨SKSharp.Path.level_mono ?_, SKSharp.Path.level_mono ?_⟩
    · show x + 0 ≤ x + X.offsets (row s) a
      linarith
    · show x + X.offsets (row s) a ≤ x + X.offset (row s) true
      rw [hoffT]; linarith
  have hw3 : ∀ x, ∀ y ∈ Icc (X.offEnd s false x) (X.offEnd s true x), y ∈ W x := by
    intro x y hy
    exact ⟨(hw1 x false).1.trans hy.1, hy.2⟩
  have hel : ∀ x ∈ X.region, ∀ a : OffIndex s, ∀ bud : SKSharp.Path.Budget,
      bud.h = Real.sqrt X.r → ∀ y ∈ W x, SKSharp.Moving.eligible bud (X.offOld s x a) 0 y := by
    intro x hx a bud hh y hy
    obtain ⟨ha0, ha1, -⟩ := hIdx a
    right
    have hval : ((X.offOld s x a : SKUpper.Level) : ℝ) = x + X.offsets (row s) a :=
      SKSharp.LowerFork.translatedMark_val (hwindow _ ha0 (by linarith) x hx)
    rw [hval, hh]
    refine ⟨le_trans (SKSharp.Path.level_mono ?_) hy.1, le_trans hy.2 (SKSharp.Path.level_mono ?_)⟩
    · show x + X.offsets (row s) a - Real.sqrt X.r ≤ x + 0
      linarith
    · show x + X.offset (row s) true ≤ x + X.offsets (row s) a + Real.sqrt X.r
      rw [hoffT]; linarith

  have hRm := List.mem_filter.mp hR
  have hR1 : R ∈ Heat.Placement.routes B.q B.names
      (Heat.Sites.historyTree (offL s) (offR s) B.p (jointPast B.oldTime)) := hRm.1
  have hOP : Heat.Sites.OffPair R.tree B.p {i,j} := by simpa using hRm.2
  have hlab := B.comb.route_labels hR1
  have hL : Heat.MarkedNames.mark m false ∈ R.tree.labels := by
    rw [hlab]; exact Finset.mem_val.mpr ((Heat.MarkedNames.active_mark _ m false).mpr hm)
  have hR' : Heat.MarkedNames.mark m true ∈ R.tree.labels := by
    rw [hlab]; exact Finset.mem_val.mpr ((Heat.MarkedNames.active_mark _ m true).mpr hm)
  have hsh := (hOP m hm).1
  set k := offSplit R.tree m with hkdef
  have hk : k ∈ R.tree.forkNodes :=
    Heat.CompactTree.sharedLevel_mem (by rw [hlab]; exact (Heat.MarkedNames.active _).nodup)
      hL hR' hsh
  have hretime : ∀ σ' : Heat.Placement.Times,
      offSplit (R.tree.retimeClocks σ') m = σ' k := fun σ' =>
    Heat.Cubic.retime_split σ' _ _ R.tree hL hR' hsh

  have hV1 : ∀ x ∈ X.region, ∀ (τ : Heat.Placement.Times) (z : SKUpper.Level),
      Heat.Spine.maskHit o (X.offEnd s false x) (X.offEnd s true x)
        (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)) →
      ∀ w ∈ R.tree.forkNodes,
        B.atEnd e x (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)) w ∈ W x ∨
        (w ∈ R.freeSlots ∧ w ∉ o ∧
          B.atEnd e x (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)) w =
            τ w) := by
    intro x hx τ z hmask w hw
    set σ := Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z) with hσ
    by_cases hwp : w = B.p
    · left
      subst hwp
      simp only [OffPanel.atEnd, Function.update_self]
      exact hw1 x e
    have hσ' : B.atEnd e x σ w = σ w := Function.update_of_ne hwp _ _
    rw [hσ']
    by_cases hwb : w ∈ B.base.forkNodes
    · left
      have h1 : σ w = B.γ x w := Heat.Placement.panelAt_of_mem _ _ _ hwb
      rcases (Heat.Placement.comb_forks w).mp hwb with h | h
      · obtain ⟨a', ha'⟩ : ∃ a', B.oldTime a' = w := by
          simpa [jointPast, List.mem_ofFn] using h
        rw [h1, ← ha', B.past x hx a']
        exact hw2 x a'
      · exact absurd h hwp
    · have hfree : w ∈ R.freeSlots :=
        ((Heat.Placement.route_has_slot hR1 w).mp hw).resolve_right hwb
      have hw1' : w ≠ 1 := fun h => B.comb.route_top hR1 (h ▸ hfree)
      have hwq : w ≠ B.q := fun h =>
        Heat.Placement.freeSlots_disjoint B.comb.fresh hR1 hfree (h ▸ Finset.mem_insert_self _ _)
      have h2 : σ w = Heat.Spine.maskTimes o τ z w := by
        rw [hσ, Heat.Placement.rootPanelAt, Heat.Placement.panelAt_at_free _ _ _ hwb hw1',
          Function.update_of_ne hwq]
      by_cases hwo : w ∈ o
      · left
        exact hw3 x _ (hmask w hwo)
      · right
        refine ⟨hfree, hwo, ?_⟩
        rw [h2]
        cases o with
        | none => rfl
        | some v =>
          refine Function.update_of_ne (fun h => hwo ?_) _ _
          subst h
          exact Option.mem_some_self _

  set Y : ℝ := (2:ℝ) ^ (Pn * (sl + 1) ^ 2) with hY
  set K : ℝ := 1 + 10 * ((sl:ℝ) + 1) * Y with hK
  have hK0 : 0 ≤ K := by rw [hK, hY]; positivity
  have hA0 : 0 < P.A := P.hA
  obtain ⟨hnum1, hnum2⟩ := num_bounds Pn ⌈P.A⌉₊ sl P.A hA0 (Nat.le_ceil _)
  have hprice : Sides.price s.length (Pn + ⌈P.A⌉₊ + 12) =
      (2:ℝ) ^ ((Pn + ⌈P.A⌉₊ + 12) * (sl + 1) ^ 2) := rfl
  have hb3 : X.r / X.b ^ 3 ≤ X.r := div_le_self hrpos.le (one_le_pow₀ X.hb)
  have hdef : SKUpper.defect X.D ≤ P.A * X.r ^ 2 := by
    refine X.small.trans (mul_le_mul_of_nonneg_left ?_ hA0.le)
    exact pow_le_pow_left₀ (div_nonneg hrpos.le (pow_nonneg (zero_le_one.trans X.hb) 3)) hb3 2
  refine ⟨fun z => K * replicaVariance X.D z,
    (replicaVariance_integrable X.D hρ0).const_mul K,
    fun z => mul_nonneg hK0 (replicaVariance_nonneg _ _), ?_, ?_⟩
  · rw [integral_const_mul, hprice]
    calc K * ∫ z, replicaVariance X.D z ∂SKUpper.freeMeasure X.D
        ≤ K * (P.A * X.r ^ 2) :=
          mul_le_mul_of_nonneg_left ((replicaVariance_integral_le_defect X.D hρ0).trans hdef) hK0
      _ = (K * P.A) * X.r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnum2 (sq_nonneg _)
  intro τ
  have hsplit : ∀ x ∈ X.region, ∀ z : SKUpper.Level,
      Heat.Spine.maskHit o (X.offEnd s false x) (X.offEnd s true x)
        (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)) →
      offSplit (R.tree.retimeClocks (B.atEnd e x
        (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)))) m ∈ W x ∨
      ((k ∈ R.freeSlots ∧ k ∉ o) ∧
        offSplit (R.tree.retimeClocks (B.atEnd e x
          (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)))) m = τ k) := by
    intro x hx z hmask
    rw [hretime]
    rcases hV1 x hx τ z hmask k hk with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  set Sτ : Finset SKUpper.Level := (R.freeSlots.map τ).toFinset with hSτ
  have hforks : ∀ x ∈ X.region, ∀ z : SKUpper.Level,
      Heat.Spine.maskHit o (X.offEnd s false x) (X.offEnd s true x)
        (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)) →
      ∀ y ∈ (R.tree.retimeClocks (B.atEnd e x
        (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)))).forkNodes,
        y ∈ Sτ ∨ y ∈ W x := by
    intro x hx z hmask y hy
    rw [Heat.Spine.fork_image] at hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rcases hV1 x hx τ z hmask w hw with h | ⟨h1, -, h3⟩
    · exact Or.inr h
    · left
      rw [h3, hSτ, List.mem_toFinset]
      exact List.mem_map_of_mem h1
  by_cases hc : k ∈ R.freeSlots ∧ k ∉ o
  swap
  · refine ⟨fun _ => X.r ^ 2, integrable_const _, ?_, ?_⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), add_zero, integral_const, smul_eq_mul]
      have h1 : (1:ℝ) ≤ Sides.price s.length (Pn + ⌈P.A⌉₊ + 12) := by
        rw [hprice]; exact one_le_pow₀ (by norm_num)
      have h2 : X.χ.real univ * X.r ^ 2 ≤ X.r ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hmass
      nlinarith [sq_nonneg X.r]
    · filter_upwards [hS] with x hx
      refine ⟨sq_nonneg _, fun z hmask _ => ⟨le_rfl, fun hout => ?_⟩⟩
      rcases hsplit x hx z hmask with h | ⟨h, -⟩
      · exact absurd h hout
      · exact absurd h hc

  set M2 : ℝ := replicaVariance X.D (τ k) with hM2
  have hM2nn : 0 ≤ M2 := replicaVariance_nonneg _ _
  have hcard : ((insert 0 Sτ).card : ℝ) ≤ 5 := by
    have h1 : (insert 0 Sτ).card ≤ Sτ.card + 1 := Finset.card_insert_le _ _
    have h2 : Sτ.card ≤ R.freeSlots.length := by
      rw [hSτ]
      exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    have h3 : R.freeSlots.length ≤ B.names.length :=
      (Heat.Placement.freeSlots_sub hR1).length_le.trans (le_of_eq (List.length_map _))
    have h4 : B.names.length ≤ 4 := by
      have ht := congrArg List.length B.comb.tags_eq
      rw [List.length_map] at ht
      rw [ht, SKSharp.Cavity.tags_len (fun _ => rfl)]
      have := Finset.card_le_two (a := i) (b := j)
      omega
    exact_mod_cast (by omega : (insert 0 Sτ).card ≤ 5)
  have hga : ∀ a : OffIndex s, ∃ ga : ℝ → ℝ, Integrable ga X.χ ∧
      (∫ x, ga x ∂X.χ) ≤ 10 * (Y * M2 + 4 * X.r ^ 2) ∧
      ∀ᵐ x ∂X.χ, 0 ≤ ga x ∧ ∀ v : Option SKUpper.Level, (∀ y ∈ v, y ∈ Sτ ∨ y ∈ W x) →
        Heat.Spine.optionalMoment X.D X.ht.1 (X.widths (row s) a) (offOrder s) 2
          (X.offOld s x a) (τ k) v ≤ ga x := by
    intro a
    obtain ⟨ha0, ha1, bud, hV, hh, hw, hj, hp, hsc⟩ := hIdx a
    obtain ⟨ga, hgi, hgint, hgae⟩ := Heat.Spine.slots_uniform hV hθ Sτ (τ k) 2
    refine ⟨ga, hgi, ?_, ?_⟩
    · have hfc := Heat.Spine.farCost_nonneg hV hθ (τ k) 2
      have hfar : Heat.Spine.farCost X.D bud (SKSharp.BudgetScale.threshold X.n) 2 (τ k) ≤
          Y * M2 + 4 * X.r ^ 2 := by
        unfold Heat.Spine.farCost
        rw [fc_eq X.D hρ0]
        have h1 := mul_le_mul_of_nonneg_right hp hM2nn
        have h2 := mul_le_mul_of_nonneg_right hsc (by norm_num : (0:ℝ) ≤ 2 ^ 2)
        norm_num at h2 ⊢
        linarith
      calc (∫ x, ga x ∂X.χ) ≤ _ := hgint
        _ ≤ 5 * (2 * (Y * M2 + 4 * X.r ^ 2)) :=
          mul_le_mul hcard (by linarith) (by positivity) (by norm_num)
        _ = 10 * (Y * M2 + 4 * X.r ^ 2) := by ring
    · filter_upwards [hgae, hS] with x hx hxr
      refine ⟨hx.1, fun v hv => ?_⟩
      have h := hx.2 v (fun y hy => (hv y hy).imp id (fun hyW => hel x hxr a bud hh y hyW))
      have hj' : bud.j + 1 = offOrder s := by unfold offOrder; omega
      have key : ∀ (w' : ℝ) (m' : ℕ), w' = bud.w → m' = bud.j + 1 →
          Heat.Spine.optionalMoment X.D X.ht.1 w' m' 2 (X.offOld s x a) (τ k) v =
            Heat.Spine.optionalMoment X.D hV.localEstimates.ht bud.w (bud.j + 1) 2
              (X.offOld s x a) (τ k) v := by
        rintro _ _ rfl rfl; rfl
      rw [key _ _ hw.symm hj'.symm]
      exact h
  choose ga hgi hgint hgae using hga
  refine ⟨fun x => (X.r ^ 2 + M2) + ∑ a, ga a x,
    (integrable_const _).add (integrable_finsetSum _ fun a _ => hgi a), ?_, ?_⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), integral_add (integrable_const _) (integrable_finsetSum _ fun a _ => hgi a),
      integral_const, smul_eq_mul, integral_finsetSum _ fun a _ => hgi a, hprice]
    have h1 : X.χ.real univ * (X.r ^ 2 + M2) ≤ X.r ^ 2 + M2 :=
      mul_le_of_le_one_left (by positivity) hmass
    have h2 : (∑ a, ∫ x, ga a x ∂X.χ) ≤ ∑ _a : OffIndex s, 10 * (Y * M2 + 4 * X.r ^ 2) :=
      Finset.sum_le_sum fun a _ => hgint a
    have h3 : (∑ _a : OffIndex s, 10 * (Y * M2 + 4 * X.r ^ 2)) =
        ((sl:ℝ) + 1) * (10 * (Y * M2 + 4 * X.r ^ 2)) := by
      simp [Finset.sum_const, Finset.card_univ, row, hsl]
    have h4 := mul_le_mul_of_nonneg_right hnum1 (sq_nonneg X.r)
    show _ ≤ _ + K * M2
    rw [hK]
    nlinarith
  · have hall := Filter.eventually_all.mpr hgae
    filter_upwards [hS, hall] with x hxr hx
    have hsum0 : 0 ≤ ∑ a, ga a x := Finset.sum_nonneg fun a _ => (hx a).1
    have hbase : X.r ^ 2 + M2 ≤ (X.r ^ 2 + M2) + ∑ a, ga a x := le_add_of_nonneg_right hsum0
    refine ⟨add_nonneg (add_nonneg (sq_nonneg _) hM2nn) hsum0, fun z hmask _ => ⟨by linarith [sq_nonneg X.r], fun hout => ?_⟩⟩
    have hval : offSplit (R.tree.retimeClocks (B.atEnd e x
        (Heat.Placement.rootPanelAt B.q B.base (B.γ x) (Heat.Spine.maskTimes o τ z)))) m = τ k := by
      rcases hsplit x hxr z hmask with h | ⟨-, h⟩
      · exact absurd h hout
      · exact h
    refine ⟨?_, fun a u hu => ?_⟩
    · rw [hval, rm_eq X.D hρ0, ← hM2]
      linarith [sq_nonneg X.r, hsum0]
    · rw [hval]
      have h1 := (hx a).2 u (fun y hy => hforks x hxr z hmask y (hu y hy))
      have h2 : ga a x ≤ ∑ a, ga a x :=
        Finset.single_le_sum (fun a _ => (hx a).1) (Finset.mem_univ a)
      have h3 : 0 ≤ X.r ^ 2 + M2 := add_nonneg (sq_nonneg _) hM2nn
      linarith

end SKSharp.Lower.Proofs
