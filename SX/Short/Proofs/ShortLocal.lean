module
public import SX.Short.Statements.Local
import UShortProductMoments
import EnergyThermalSpineSlot
import EnergyThermalSideInput
import EnergyPairProjection

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity
open History
open scoped Classical ENNReal Topology

private theorem slotMarginal (hS : SpineReadoutStatement) (hJ : JointSlotsStatement)
    (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N) (hWeak : WeakClock D)
    (hVMT : VarianceClockMassTransport D) {h : ℕ} (x : JointTimes h)
    (hx : x ∈ jointDomain D h (· ≤ ·)) (i : Fin h) (W : ℝ) (a : ℕ) :
    jointExpect D ht.1 (jointTree x) (fun t =>
      |(overlap D.N (t (some i,false)) (t (some i,true)) - expectedSelfOverlap D (x.1 i)) / W|^a) =
      Path.replicaMoment D (x.1 i) W a := by
  have hρ : 0 < D.ρ := ht.1
  obtain ⟨G, hG⟩ : ∃ G : JointTest h D.N, ∀ t, G t =
      |(overlap D.N (t (some i,false)) (t (some i,true)) - expectedSelfOverlap D (x.1 i)) / W|^a :=
    ⟨_, fun t => rfl⟩
  have hfun : (fun t => |(overlap D.N (t (some i,false)) (t (some i,true)) -
      expectedSelfOverlap D (x.1 i)) / W|^a) = G := funext fun t => (hG t).symm
  have hIgn : IgnoresMovingPair (D := D) G (none, false) (none, true) := by
    intro t t' hh
    rw [hG, hG, hh (some i, false) (by simp) (by simp), hh (some i, true) (by simp) (by simp)]
  have hsp := hS D ht hN hWeak hVMT h x hx G hIgn
  dsimp only at hsp
  obtain ⟨-, hY, -⟩ := hsp
  have hJ' := hJ D h x hx
  dsimp only at hJ'
  obtain ⟨-, hc⟩ := hJ'
  obtain ⟨c, -, -, hch⟩ := hc i
  have hH : (fun ω => jointSideAverage D x G ω) =ᵐ[Path.law D]
      pairProjection D x.2 (x.1 i) W a := by
    filter_upwards [c.charge_marginal D hN hρ W a] with ω hω
    refine Eq.trans ?_ hω
    dsimp only [jointSideAverage]
    apply integral_congr_ae
    filter_upwards with y
    rw [hG]
    simp only [hch]
  rw [hfun]
  refine hY.trans ?_
  exact (integral_congr_ae hH).trans
    ((integral_congr_ae (Energy.pairProjection_eq_cut D hN hρ x.2 (x.1 i) W a)).trans
      ((integral_condExp (Path.pastLe hN hρ _)).trans
        (Energy.sidePair_integral_eq_replicaMoment D hN hρ (x.1 i) W a)))

private theorem jointRepr (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (φ : Ω → (O → Configuration D.N)),
      ∀ G, jointExpect D ht T G = ∫ ω, G (φ ω) ∂P := by
  let shape := (CompactShape.shapeOf T).1
  let _ := CompactShape.outcomeSingleton (S := Configuration D.N) shape
  let P := CompactShape.spinLaw (Thermal.trialCompleted D ht) D.profile.val D.s shape
    (CompactShape.shapeOf T).2
  have hP : IsProbabilityMeasure P :=
    CompactShape.spinLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s shape
      (CompactShape.shapeOf T).2
  refine ⟨_, inferInstance, inferInstance, inferInstance, P, hP,
    fun ω => old (CompactShape.readName shape ω), fun G => rfl⟩

private theorem jointDiv (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (f : (O → Configuration D.N) → ℝ) (c : ℝ) :
    jointExpect D ht T (fun t => f t / c) = jointExpect D ht T f / c := by
  obtain ⟨Ω, _, _, _, P, _, φ, hφ⟩ := jointRepr D ht T
  rw [hφ, hφ, integral_div]

private theorem jointSubConst (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (f : (O → Configuration D.N) → ℝ) (c : ℝ) :
    jointExpect D ht T (fun t => f t - c) = jointExpect D ht T f - c := by
  obtain ⟨Ω, _, _, _, P, _, φ, hφ⟩ := jointRepr D ht T
  rw [hφ, hφ, integral_sub Integrable.of_finite (integrable_const c)]
  simp

private theorem jointNonneg (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (f : (O → Configuration D.N) → ℝ) (hf : ∀ t, 0 ≤ f t) :
    0 ≤ jointExpect D ht T f := by
  obtain ⟨Ω, _, _, _, P, _, φ, hφ⟩ := jointRepr D ht T
  rw [hφ]
  exact integral_nonneg fun ω => hf (φ ω)

private theorem centerAbs (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (F X : (O → Configuration D.N) → ℝ) {K : ℝ} (hF : ∀ y, |F y| ≤ K * |X y|)
    (y : O → Configuration D.N) :
    |F y - jointExpect D ht T F| ≤ K * (|X y| + jointExpect D ht T (fun t => |X t|)) := by
  obtain ⟨Ω, _, _, _, P, _, φ, hφ⟩ := jointRepr D ht T
  rw [hφ, hφ]
  have h1 : |∫ ω, F (φ ω) ∂P| ≤ ∫ ω, K * |X (φ ω)| ∂P :=
    (abs_integral_le_integral_abs).trans
      (integral_mono Integrable.of_finite Integrable.of_finite fun ω => hF (φ ω))
  rw [integral_const_mul] at h1
  calc |F y - ∫ ω, F (φ ω) ∂P| ≤ |F y| + |∫ ω, F (φ ω) ∂P| := abs_sub _ _
    _ ≤ K * |X y| + K * ∫ ω, |X (φ ω)| ∂P := add_le_add (hF y) h1
    _ = _ := by ring

private theorem clipAbsLe {H : ℝ} (hH : 0 ≤ H) (u : ℝ) : |SKUpper.clip H u| ≤ |u| := by
  unfold SKUpper.clip
  exact abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg u]) (neg_abs_le u)),
    max_le (by linarith [abs_nonneg u]) ((min_le_right _ _).trans (le_abs_self u))⟩

private theorem zeroPlain (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (X G : (O → Configuration D.N) → ℝ) {W : ℝ} (hW : 0 < W)
    (y : O → Configuration D.N)
    (hG : G y = X y / W - jointExpect D ht T (fun t => X t / W)) :
    W * |G y| ≤ |X y| + jointExpect D ht T (fun t => |X t|) := by
  have hc := centerAbs D ht T X X (K := 1) (fun t => by rw [one_mul]) y
  rw [hG, jointDiv, ← sub_div, abs_div, abs_of_pos hW, mul_div_cancel₀ _ hW.ne']
  linarith

private theorem zeroClip (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (X G : (O → Configuration D.N) → ℝ) {H : ℝ} (hH : 0 < H) (c : ℝ)
    (y : O → Configuration D.N)
    (hG : G y = (SKUpper.clip H (X y) - c) / H -
      jointExpect D ht T (fun t => (SKUpper.clip H (X t) - c) / H)) :
    H * |G y| ≤ |X y| + jointExpect D ht T (fun t => |X t|) := by
  have hc := centerAbs D ht T (fun t => SKUpper.clip H (X t)) X (K := 1)
    (fun t => by rw [one_mul]; exact clipAbsLe hH.le _) y
  rw [hG, jointDiv D ht T (fun t => SKUpper.clip H (X t) - c),
    jointSubConst D ht T (fun t => SKUpper.clip H (X t)), ← sub_div, abs_div, abs_of_pos hH,
    mul_div_cancel₀ _ hH.ne']
  have he : SKUpper.clip H (X y) - c -
      (jointExpect D ht T (fun t => SKUpper.clip H (X t)) - c) =
      SKUpper.clip H (X y) - jointExpect D ht T (fun t => SKUpper.clip H (X t)) := by ring
  rw [he]
  linarith

private theorem zeroMixed (D : Trial) (ht : 0 < D.ρ) {O : Type} (T : CompactTree (Name O))
    (X Y G : (O → Configuration D.N) → ℝ) {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (c : ℝ)
    (hX : ∀ t, |SKUpper.clip H (X t) - c| ≤ 2 * H)
    (y : O → Configuration D.N)
    (hG : G y = (SKUpper.clip H (X y) - c) / H * (Y y / W) -
      jointExpect D ht T (fun t => (SKUpper.clip H (X t) - c) / H * (Y t / W))) :
    H * W * |G y| ≤ 2 * H * (|Y y| + jointExpect D ht T (fun t => |Y t|)) := by
  let F := fun t => (SKUpper.clip H (X t) - c) * Y t
  have hF : ∀ t, |F t| ≤ 2 * H * |Y t| := fun t => by
    simp only [F, abs_mul]
    exact mul_le_mul_of_nonneg_right (hX t) (abs_nonneg _)
  have hc := centerAbs D ht T F Y hF y
  have hfun : (fun t => (SKUpper.clip H (X t) - c) / H * (Y t / W)) =
      fun t => F t / (H * W) := by
    funext t
    simp only [F]
    field_simp
  have hHW : 0 < H * W := mul_pos hH hW
  have hy : (SKUpper.clip H (X y) - c) / H * (Y y / W) = F y / (H * W) := by
    simp only [F]
    field_simp
  rw [hG, hfun, hy, jointDiv, ← sub_div, abs_div, abs_of_pos hHW, mul_div_cancel₀ _ hHW.ne']
  exact hc

private theorem zeroTest (hS : SpineReadoutStatement) (hJ : JointSlotsStatement)
    (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N) (hWeak : WeakClock D)
    (hVMT : VarianceClockMassTransport D) {h : ℕ} (x : JointTimes h)
    (hx : x ∈ jointDomain D h (· ≤ ·)) (n : ℕ) (mixed clip : Bool)
    (hmc : mixed = true → clip = true) (hh : h = if mixed then 2 else 1)
    {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (L : ℝ) :
    ∃ j : Fin h, ∀ y : JointName h → Configuration D.N,
      (if mixed then H*W else if clip then H else W) *
        |(shortGrowthViews D ht.1 x n (if mixed then 2 else 1) clip true H W L).1 y| ≤
      2 * (if mixed then H else 1) *
        (|overlap D.N (y (some j,false)) (y (some j,true)) - expectedSelfOverlap D (x.1 j)| +
          Path.replicaMoment D (x.1 j) 1 1) := by
  have hmarg : ∀ j : Fin h, jointExpect D ht.1 (jointTree x) (fun t =>
      |overlap D.N (t (some j,false)) (t (some j,true)) - expectedSelfOverlap D (x.1 j)|) =
      Path.replicaMoment D (x.1 j) 1 1 := by
    intro j
    have := slotMarginal hS hJ D ht hN hWeak hVMT x hx j 1 1
    simpa only [div_one, pow_one] using this
  have hnn : ∀ j : Fin h, 0 ≤ Path.replicaMoment D (x.1 j) 1 1 := fun j => by
    rw [← hmarg j]
    exact jointNonneg D ht.1 _ _ fun t => abs_nonneg _
  cases mixed <;> cases clip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hh hmc ⊢
  · subst hh
    refine ⟨0, fun y => ?_⟩
    have h1 := zeroPlain D ht.1 (jointTree x)
      (fun t => overlap D.N (t (some 0,false)) (t (some 0,true)) - expectedSelfOverlap D (x.1 0))
      (shortGrowthViews D ht.1 x n 1 false true H W L).1 hW y
      (by simp [shortGrowthViews, List.finRange_succ, shortGrowthSlot])
    rw [hmarg 0] at h1
    have := hnn 0
    have := abs_nonneg (overlap D.N (y (some 0,false)) (y (some 0,true)) -
      expectedSelfOverlap D (x.1 0))
    linarith
  · subst hh
    refine ⟨0, fun y => ?_⟩
    have h1 := zeroClip D ht.1 (jointTree x)
      (fun t => overlap D.N (t (some 0,false)) (t (some 0,true)) - expectedSelfOverlap D (x.1 0))
      (shortGrowthViews D ht.1 x n 1 true true H W L).1 hH (clipMeanAt D H (x.1 0)) y
      (by simp [shortGrowthViews, List.finRange_succ, shortGrowthSlot])
    rw [hmarg 0] at h1
    have := hnn 0
    have := abs_nonneg (overlap D.N (y (some 0,false)) (y (some 0,true)) -
      expectedSelfOverlap D (x.1 0))
    linarith
  · exact absurd (hmc trivial) (by simp)
  · subst hh
    refine ⟨1, fun y => ?_⟩
    have h1 := zeroMixed D ht.1 (jointTree x)
      (fun t => overlap D.N (t (some 0,false)) (t (some 0,true)) - expectedSelfOverlap D (x.1 0))
      (fun t => overlap D.N (t (some 1,false)) (t (some 1,true)) - expectedSelfOverlap D (x.1 1))
      (shortGrowthViews D ht.1 x n 2 true true H W L).1 hH hW (clipMeanAt D H (x.1 0))
      (fun t => centeredPairClipAt_bound D hH.le (x.1 0) (t (some 0,false)) (t (some 0,true))) y
      (by simp [shortGrowthViews, List.finRange_succ, shortGrowthSlot])
    rw [hmarg 1] at h1
    exact h1

private theorem momentOfFinite {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P] (F : Ω → ℝ)
    (p : ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∫ ω, |F ω| ^ p ∂P ≤ B ^ p) :
    MomentBound P p F B := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun ω => |F ω|).bddAbove
  refine ⟨memLp_top_of_bound (measurable_of_countable F).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => ?_), hB, h⟩
  have h1 : |F ω| ≤ C := hC (Set.mem_range_self ω)
  simpa [Real.norm_eq_abs] using h1

private theorem momentSum {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (F : ι → Ω → ℝ) (B : ι → ℝ)
    (hF : ∀ i ∈ s, MomentBound P 4 (F i) (B i)) :
    MomentBound P 4 (fun ω => ∑ i ∈ s, F i ω) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MemLp.zero, le_rfl, ?_⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))) (by norm_num)

private theorem fourthPoly {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : ℕ}
    (slot : Fin h → Ω → ℝ) (c : Fin (h+1) → ℝ) (S : Fin (h+1) → Finset (Fin h))
    {U : ℝ} (hU : 1 ≤ U) (hs : ∀ j, ∫ ω, |slot j ω|^(4*h) ∂P ≤ U^(4*h)) :
    ∫ ω, (∑ i, c i * ∏ j ∈ S i, slot j ω)^4 ∂P ≤ ((∑ i, |c i|) * U^h)^4 := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hM : ∀ j, MomentBound P (4*h) (slot j) U := fun j =>
    momentOfFinite P (slot j) _ U hU0 (hs j)
  have hT : ∀ i ∈ (Finset.univ : Finset (Fin (h+1))),
      MomentBound P 4 (fun ω => c i * ∏ j ∈ S i, slot j ω) (|c i| * U^h) := by
    intro i _
    have hcard : (S i).card ≤ h := (Finset.card_le_univ _).trans (by simp)
    have hp := product_moment_bound P (s := S i) (X := slot) 4 (B := U)
      (fun j _ => (hM j).lower (by omega))
    have hprod : MomentBound P 4 (fun ω => ∏ j ∈ S i, slot j ω) (U^(S i).card) :=
      momentOfFinite P _ 4 _ (pow_nonneg hU0 _) (by rw [← pow_mul, mul_comm]; exact hp)
    exact (hprod.enlarge (pow_le_pow_right₀ hU hcard)).scale (c i)
  have hsum := momentSum (P := P) Finset.univ _ _ hT
  have hb := hsum.bound
  have he : ∀ ω, (∑ i, c i * ∏ j ∈ S i, slot j ω)^4 =
      |∑ i, c i * ∏ j ∈ S i, slot j ω|^4 := fun ω => by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp_rw [he]
  refine hb.trans (le_of_eq ?_)
  rw [Finset.sum_mul]

private theorem natLtTwoPow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem numPrice (p : GrowthSetup) :
    ∃ c : ℕ, ∀ m h : ℕ, h ≤ m + 2 →
      (GrowthInput.num (p := p) (4*h))^h ≤ Sides.price m c := by
  let M := UpperFlank.momentConstant p.top p.C
  let C := 4 + 2*M*8^7
  have hM : 0 < M := UpperFlank.momentConstant_pos p.top p.C
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨2*b+14, ?_⟩
  intro m h hh
  let n := m+1
  have hn : 1 ≤ n := by omega
  have ha : 4*h ≤ 8*n := by omega
  have haR : (4*h:ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast ha
  have haPow : (4*h:ℝ)^7 ≤ (8*(n:ℝ))^7 := pow_le_pow_left₀ (by positivity) haR 7
  have hnPow : (1:ℝ) ≤ (n:ℝ)^7 := one_le_pow₀ (by exact_mod_cast hn)
  have hU : GrowthInput.num (p := p) (4*h) ≤ C*(n:ℝ)^7 := by
    unfold GrowthInput.num
    have hMul := mul_le_mul_of_nonneg_left haPow
      (by positivity : (0:ℝ) ≤ 2*UpperFlank.momentConstant p.top p.C)
    have h8 : (8*(n:ℝ))^7 = 8^7*(n:ℝ)^7 := by ring
    rw [h8] at hMul
    push_cast
    have : C*(n:ℝ)^7 = 4*(n:ℝ)^7 + 2*M*8^7*(n:ℝ)^7 := by simp only [C]; ring
    rw [this]
    nlinarith [hMul, hnPow]
  have hn2 : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (natLtTwoPow n).le
  have hU2 : GrowthInput.num (p := p) (4*h) ≤ (2:ℝ)^(b+7*n) := by
    calc GrowthInput.num (p := p) (4*h)
        ≤ C*(n:ℝ)^7 := hU
      _ ≤ (2:ℝ)^b*(n:ℝ)^7 := mul_le_mul_of_nonneg_right hb.le (by positivity)
      _ ≤ (2:ℝ)^b*((2:ℝ)^n)^7 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hn2 7) (by positivity)
      _ = (2:ℝ)^(b+7*n) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hU0 : 0 ≤ GrowthInput.num (p := p) (4*h) := by
    unfold GrowthInput.num
    positivity
  have hpow : (GrowthInput.num (p := p) (4*h))^h ≤ (2:ℝ)^((b+7*n)*h) := by
    calc (GrowthInput.num (p := p) (4*h))^h
        ≤ ((2:ℝ)^(b+7*n))^h := pow_le_pow_left₀ hU0 hU2 h
      _ = (2:ℝ)^((b+7*n)*h) := by rw [← pow_mul]
  have hexp : (b+7*n)*h ≤ (2*b+14)*n^2 := by
    have hhn : h ≤ 2*n := by omega
    calc (b+7*n)*h ≤ (b+7*n)*(2*n) := Nat.mul_le_mul_left _ hhn
      _ ≤ (2*b+14)*n^2 := by
        have hnn : n ≤ n^2 := Nat.le_self_pow (by norm_num) n
        have hbn : b*n ≤ b*n^2 := Nat.mul_le_mul_left b hnn
        have e1 : (b+7*n)*(2*n) = 2*(b*n) + 14*(n*n) := by ring
        have e2 : (2*b+14)*n^2 = 2*(b*n^2) + 14*n^2 := by ring
        rw [e1, e2, ← sq]
        omega
  have hpow' : (2:ℝ)^((b+7*n)*h) ≤ (2:ℝ)^((2*b+14)*n^2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  exact hpow.trans hpow'

private theorem priceCombine (m g c k : ℕ) (hk : 4*(g+c) ≤ k) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ Sides.price m g) (hb0 : 0 ≤ b) (hb : b ≤ Sides.price m c) :
    (a*b)^4 ≤ Sides.price m k := by
  unfold Sides.price at *
  calc (a*b)^4 ≤ ((2:ℝ)^(g*(m+1)^2) * 2^(c*(m+1)^2))^4 := by gcongr
    _ = 2^(4*(g+c)*(m+1)^2) := by rw [← pow_add, ← pow_mul]; congr 1; ring
    _ ≤ 2^(k*(m+1)^2) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

private theorem priceMono (m g k : ℕ) (hk : g ≤ k) : Sides.price m g ≤ Sides.price m k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

private theorem rmNonneg (D : Trial) (a : Level) (W : ℝ) (j : ℕ) :
    0 ≤ Path.replicaMoment D a W j := by
  unfold Path.replicaMoment
  exact integral_nonneg fun _ => by positivity

private theorem rootSlack {n : ℕ} (hn : 0 < n) (hR : 240 * (ell n)^1 ≤ (root n)⁻¹) (h : ℕ)
    (hh : h ≤ shortResponseDepth n + 2) : ((2*(4*h):ℕ):ℝ) ≤ (root n)⁻¹ := by
  have hℓ := ell_ge_one hn
  have hd := shortResponseDepth_size hn
  have h13 : (ell n)^(1/3:ℝ) ≤ ell n := by
    calc (ell n)^(1/3:ℝ) ≤ (ell n)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)
      _ = ell n := Real.rpow_one _
  have hhR : (h:ℝ) ≤ (shortResponseDepth n:ℝ) + 2 := by exact_mod_cast hh
  push_cast
  rw [pow_one] at hR
  nlinarith

public theorem ShortLocal : SKSharp.ShortLocalStatement := by
  intro hBlocks hInputs hMarks hStage hLaw Z _ s
  let p : GrowthSetup := {
    T := Z
    meas := inferInstance
    β := s.β
    hβ := s.beta
    K := s.K
    B := s.B
    e := 0
    P := 0
    top := s.top
    C := s.C
    Cw := s.Cw
    Q := s.Q
    Cv := s.Cv
    htop := s.interior
    hC := s.c
    hCw := s.cw
    hQ := s.q
    hCv := s.cv }
  have hReady : GrowthReady growthBlocks := hBlocks hInputs.exp hInputs.err
  have hSR : SpineReadoutStatement := hInputs.exp.2.2.1
  have hJS : JointSlotsStatement := hInputs.err.2.2.1
  obtain ⟨g, hgN⟩ := (hReady p).exists
  obtain ⟨c₀, hc₀⟩ := numPrice p
  obtain ⟨c₁, hc₁⟩ := pow_unbounded_of_one_lt
    ((UpperFlank.momentConstant s.top s.C * (4:ℝ)^7)^4) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (g + 4*(g+c₀) + c₁ + 1)] with k hk
  filter_upwards [hgN, polylog_to_root (A := 240) (by norm_num) 1,
    trial_trimmed_replica_moments s.beta s.c s.q s.interior] with n hGrowth hRoot hTrim
  intro x hkA u hu f w hwd
  have hxN : x.D.N = n := x.time.1
  have hxρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hn0 : 0 < n := by have := x.size; omega
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := lt_of_lt_of_le one_pos x.one
  have hW : 0 < x.W := mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hH : 0 < x.H := mul_pos hr (Real.rpow_pos_of_pos hA _)
  have : IsFiniteMeasure u.ζ := hu.finite
  have : IsFiniteMeasure u.χ := hu.listFinite
  obtain ⟨j₀, hcap⟩ := hu.caps
  have hVCG : VarianceClockGeometry x.D := x.geometry.2.1
  have hVMT : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hN2 : 2 ≤ x.D.N := by rw [hxN]; exact x.size
  have hMk : u.Marks w := hMarks u hu w (Nat.le_succ_of_le hwd)
  have hSt : u.Stage w := hStage u hu w hwd hMk
  have hHL : u.HistoryLaw f w := hLaw hInputs.exp u hu f w hMk hSt
  have hStc := hSt
  obtain ⟨hSt1, -, hSt3⟩ := hSt
  have hDom : ∀ b, ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) := by
    intro b
    filter_upwards [hSt3] with z hz
    exact hz.2.2.2.2.2.2.2 b
  have hScheduled : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j :=
    ae_of_ae_map hu.growth.rankMeas.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j)).filter_mono
        (ae_mono hu.scheduled))
  have hShift : ∀ᵐ z ∂u.χ, ∀ c ∈ Icc (0:ℝ) (2*upperRankShift x.r x.A x.d),
      u.o z+c ∈ Ioo 0 (u.ζ.real univ) :=
    hScheduled.mono fun z hz c hc => (goodRanks_shift hz).1 c hc
  have hSeed : u.seed = 1 ∨ (u.seed = 2 ∧ u.clip = true) := by
    by_cases hm : u.mixed
    · exact Or.inr ⟨by simp [ShortRun.seed, hm], hu.shape.1 hm⟩
    · exact Or.inl (by simp [ShortRun.seed, hm])
  let R : GrowthRow p n := {
    ρ := x.ρ
    hρ := x.hρ
    half := x.ht
    O := x.O
    node := x.time
    ordinary := x.ordinary
    μ := x.μ
    pen := x.penalty
    cdf := x.controls
    small := x.delta
    floor := x.geometry.1
    early := by simpa [atProfile, x.time.1] using x.cap
    short := x.poly
    i := x.i
    high := x.high
    low := x.band
    U := x.U
    geom := x.geometry
    ζ := u.ζ
    ζfin := hu.finite
    sub := hcap.sub
    χ := u.χ
    χfin := hu.listFinite
    x := u.o
    q := u.q
    list := hu.growth
    m := w.length
    depth := Nat.le_succ_of_le hwd }
  let gi : Bool → GrowthInput R := fun b => {
    seed := u.seed
    clipped := u.clip
    centered := true
    kind := hSeed
    u := u.offsets w
    a := some (upperChoiceShift x.r x.A w.length b)
    active := fun i => hMk.1 i
    current := by
      change ∀ᵐ z ∂u.χ, u.o z + upperChoiceShift x.r x.A w.length b ∈ Ioo 0 (u.ζ.real univ)
      filter_upwards [hShift] with z hz
      exact hz _ (upperChoiceShift_mem hr hA hwd b)
    start := by
      intro i hi
      have hs : 0 < u.seed := by rcases hSeed with h | ⟨h, -⟩ <;> omega
      unfold ShortRun.offsets
      simp [hi, hs]
    mixed := by
      intro i hs hi
      have hm : u.mixed = true := by
        by_contra hm
        simp [ShortRun.seed, hm] at hs
      have hlt : i.val < u.seed := by omega
      unfold ShortRun.offsets
      simp only [hlt, ↓reduceIte]
      by_cases hl : u.later <;> simp [hi, hl]
    domain := hDom b
    n := f.m
    hn := f.hm
    hN := f.size
    ht := f.ht
    hc := f.hc }
  obtain ⟨⟨hExp, hChart⟩, -, hSlots, hCoeff⟩ := hGrowth R
  have hFull : ∀ b, ∀ᵐ z ∂u.χ, u.centered f w z = (gi b).full z := by
    intro b
    filter_upwards [hHL] with z hz
    exact (hz.2 b).2.2

  have hMeas : ∀ y, AEStronglyMeasurable (fun z => u.centered f w z y) u.χ := by
    intro y
    obtain ⟨-, -, hFm, -, -⟩ := hChart (gi false)
    have hm := (measurable_pi_apply y).comp hFm
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hFull false, hDom false] with z hz hd
    have hd' : (gi false).times z ∈ (gi false).weak := hd
    change (if (gi false).times z ∈ (gi false).weak then (gi false).full z else fun _ => 0) y =
      u.centered f w z y
    simp only [hd', ↓reduceIte]
    rw [hz]

  have hTwig : ∀ᵐ z ∂u.χ,
      shortTwigTest x.D (u.past w z) (u.centered f w z) w.length k x.W u.S u.Θ := by
    filter_upwards [hHL, hCoeff (gi false), hDom false] with z hz hc hd
    refine ⟨(hz.2 false).1, fun y => ?_, fun hm0 => ?_⟩
    · rw [(hz.2 false).2.2]
      have hb := hc.2.2.2 y
      have hW' : |R.W| = R.W := abs_of_pos hW
      have hprod : ∏ i, (1 + |(gi false).charge z i y / R.W|) =
          ∏ j, (1 + |overlap x.D.N (y (some j,false)) (y (some j,true)) -
            expectedSelfOverlap x.D (u.past w z j)| / x.W) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [abs_div, hW']
        rfl
      rw [hprod] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (priceMono _ _ _ (by omega))
        (Finset.prod_nonneg fun _ _ => by positivity))
    · obtain ⟨j, hj⟩ := zeroTest hSR hJS x.D f.ht hN2 f.hc hVMT (u.upper w false z) hd f.m
        u.mixed u.clip hu.shape.1 (by show w.length + u.seed = _; rw [hm0, zero_add])
        hH hW ((ell x.D.N)^32)
      refine ⟨j, fun y => ?_⟩
      rw [(hz.2 false).2.2]
      have h2k : (2:ℝ) ≤ 2^k := by
        calc (2:ℝ) = 2^1 := (pow_one 2).symm
          _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hΘ : 0 ≤ u.Θ := by
        show 0 ≤ (if u.mixed then x.H else 1)
        split_ifs <;> linarith
      exact (hj y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k hΘ)
        (add_nonneg (abs_nonneg _) (rmNonneg _ _ _ _)))

  have hRoot8 : ((2*4:ℕ):ℝ) ≤ (root n)⁻¹ := by
    have := ell_ge_one hn0
    push_cast
    rw [pow_one] at hRoot
    linarith
  have hAeq : x.A = x.ρ / hardStart n := by
    show x.D.ρ / hardStart x.D.N = _
    rw [hxρ, hxN]
  have hWeq : x.W = UpperFlank.width (radius n) (x.ρ / hardStart n) := by
    show UpperFlank.width (radius x.D.N) x.A = _
    rw [hAeq, hxN]
  have hRepζ : ∀ᵐ q ∂u.ζ, Path.replicaMoment x.D q x.W 4 ≤
      (UpperFlank.momentConstant s.top s.C * (4:ℝ)^7)^4 := by
    have hCDF : Continuous (fun q : Level => cdf x.D q) := by
      have he : (fun q : Level => cdf x.D q) = scalarFullCDF x.D ∘ varianceMap x.D :=
        funext fun q => (hVMT.1 q).1.symm
      rw [he]
      exact hVMT.2.2.2.2.1.comp (varianceMap_continuous hVCG)
    have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
    have hνfin : IsFiniteMeasure (baseBand x.O x.D s.top (x.ρ / hardStart n) x.i) :=
      isFiniteMeasure_of_le (freeMeasure x.D)
        ((baseBand_le x.O x.D s.top (x.ρ / hardStart n) x.i).2.trans Measure.restrict_le_self)
    have hνle := (baseBand_le x.O x.D s.top (x.ρ / hardStart n) x.i).1
    have hνae := baseBand_ae x.O x.D s.top (x.ρ / hardStart n) x.i hCDF
    have hζtrim : u.ζ ≤ trimmedMeasure (baseBand x.O x.D s.top x.A x.i) x.W
        (x.W / flankFactor x.A x.v) := hcap.sub.trans x.geometry.2.2.2.1
    rw [hWeq, hAeq] at hζtrim
    have hcapA : x.ρ / hardStart n ≤ (radius n)^(-(7/20:ℝ)) := by
      rw [← hAeq]; exact x.cap
    have hhigh : (x.ρ / hardStart n)^(-(501/500:ℝ)) ≤ x.v := by
      rw [← hAeq]; exact x.high
    have key := hTrim x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty _ x.controls x.delta
      hcapA x.v hhigh x.band hνle hνae hζtrim
    filter_upwards [key] with q hq
    have := hq 4 (by norm_num) hRoot8
    rw [← hWeq] at this
    simpa only [Nat.cast_ofNat] using this
  have hRep : ∀ b, ∀ᵐ z ∂u.χ,
      Path.replicaMoment x.D (u.upper w b z).2 x.W 4 ≤ Sides.price w.length k := by
    intro b
    obtain ⟨hpm, hpl⟩ := hSt1 b
    filter_upwards [ae_of_ae_map hpm.aemeasurable (ae_mono hpl hRepζ)] with z hz
    refine hz.trans (hc₁.le.trans ?_)
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num)
      ((by omega : c₁ ≤ k).trans (Nat.le_mul_of_pos_right k (by positivity)))

  have hdn : x.d = shortResponseDepth n := by
    show shortResponseDepth x.D.N = _
    rw [hxN]
  have hFour : ∀ b, ∀ᵐ z ∂u.χ, jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
      (fun y => (u.centered f w z y)^4) ≤ Sides.price w.length k := by
    intro b
    have hh1 : 1 ≤ (gi b).h := by
      show 1 ≤ w.length + u.seed
      rcases hSeed with h | ⟨h, -⟩ <;> omega
    have hh2 : (gi b).h ≤ w.length + 2 := by
      show w.length + u.seed ≤ _
      rcases hSeed with h | ⟨h, -⟩ <;> omega
    have hroot : ((2*(4*(gi b).h):ℕ):ℝ) ≤ (root n)⁻¹ :=
      rootSlack hn0 hRoot _ (by omega)
    have hU1 : 1 ≤ GrowthInput.num (p := p) (4*(gi b).h) := by
      unfold GrowthInput.num
      have := UpperFlank.momentConstant_pos p.top p.C
      have h0 : 0 ≤ 2*UpperFlank.momentConstant p.top p.C*(((4*(gi b).h : ℕ)):ℝ)^7 := by
        positivity
      linarith
    filter_upwards [hFull b, hCoeff (gi b), hSlots (gi b)] with z hz hc hs
    rw [hz]
    obtain ⟨Ω, _, _, _, P, _, φ, hφ⟩ := jointRepr x.D f.ht.1 (jointTree (u.upper w b z))
    have he : jointExpect x.D f.ht.1 (jointTree (u.upper w b z)) (fun y => ((gi b).full z y)^4) =
        ∫ ω, (∑ i, (gi b).coeff z i *
          ∏ j ∈ (gi b).range i.val (gi b).h, (gi b).oldSlot z j (φ ω))^4 ∂P := by
      rw [hφ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      change ((gi b).full z (φ ω))^4 = _
      rw [(hExp (gi b) z).2.1 (φ ω)]
      rfl
    rw [he]
    have h4 := fourthPoly P (fun j ω => (gi b).oldSlot z j (φ ω)) ((gi b).coeff z)
      (fun i => (gi b).range i.val (gi b).h) hU1
      (fun j => (hφ _).symm.trans_le (hs j (4*(gi b).h) (by omega) hroot).1)
    exact h4.trans (priceCombine w.length g c₀ k (by omega)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) hc.1 (pow_nonneg (by linarith) _)
      (hc₀ _ _ hh2))
  refine ⟨hMk, hStc, hHL, hMeas, hTwig, fun b => ?_⟩
  filter_upwards [hFour b, hRep b] with z h1 h2
  exact ⟨h1, h2⟩

end SKSharp.Short.Proofs
