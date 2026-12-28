module
public import SX.Short.Statements.TwigCore
import KNamedScalarCumulantMove
import KSitesLinearTests
import KCompactIntegrate
import KCompactRetimingTrim
import KCompactWindowSupport
import HeatCubicSparse
import HeatTrialExpansion

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Scalar
open SKUpper SKSharp.Cavity QuantitativePaper
open scoped Classical

private theorem twig_choose_abs {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (x o : X) (a : ClockLevel) (F : CompactTree X → ℝ) {B : ℝ}
    (hB : 0 ≤ B)
    (hLeaf : |F (.leaf (x ::ₘ o ::ₘ 0))| ≤ B)
    (hBranch : ∀ q, |F (CompactTree.branchAt q x (.twig o))| ≤ B)
    (hMass : w.free.real Set.univ ≤ 1) :
    |(CompactTree.twig o).choose w x a F| ≤ 2 * B := by
  rw [show CompactTree.twig o = .leaf (o ::ₘ 0) from rfl, CompactTree.choose]
  have hInt : ‖∫ q in Ioc a 1, F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const
      (μ := w.free.restrict (Ioc a 1))
      (f := fun q => F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))))
      (C := B) (.of_forall fun q => by
        rw [Real.norm_eq_abs]
        simpa only [CompactTree.twig] using hBranch q)
    rw [measureReal_restrict_apply_univ] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans hMass) hB).trans_eq
      (by simp))
  have hInt' : |∫ q in Ioc a 1, F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free| ≤ B := by
    simpa only [Real.norm_eq_abs] using hInt
  calc
    |F (.leaf (x ::ₘ o ::ₘ 0)) - ∫ q in Ioc a 1,
        F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free|
      ≤ |F (.leaf (x ::ₘ o ::ₘ 0))| +
        |∫ q in Ioc a 1, F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free| := abs_sub _ _
    _ ≤ B + B := add_le_add hLeaf hInt'
    _ = 2 * B := by ring

private theorem twig_choose_move {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (x o : X) {a a' : ClockLevel} (haa : a ≤ a') (F F' : CompactTree X → ℝ) {B E : ℝ}
    (hm : Measurable fun q => F (CompactTree.branchAt q x (.twig o)))
    (hm' : Measurable fun q => F' (CompactTree.branchAt q x (.twig o)))
    (hB : ∀ q, |F (CompactTree.branchAt q x (.twig o))| ≤ B)
    (hB' : ∀ q, |F' (CompactTree.branchAt q x (.twig o))| ≤ B)
    (hLeaf : |F' (.leaf (x ::ₘ o ::ₘ 0)) - F (.leaf (x ::ₘ o ::ₘ 0))| ≤ E)
    (hBr : ∀ q, a' < q → |F' (CompactTree.branchAt q x (.twig o)) -
      F (CompactTree.branchAt q x (.twig o))| ≤ E)
    (hMass : w.free.real univ ≤ 1) :
    |(CompactTree.twig o).choose w x a' F' - (CompactTree.twig o).choose w x a F| ≤
      2 * E + B * w.free.real (Ioc a a') := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hLeaf
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a)
  rw [show CompactTree.twig o = .leaf (o ::ₘ 0) from rfl, CompactTree.choose, CompactTree.choose]
  have hgi : Integrable (fun q => F (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) w.free :=
    (integrable_const B).mono' hm.aestronglyMeasurable
      (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)
  have hgi' : Integrable (fun q => F' (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) w.free :=
    (integrable_const B).mono' hm'.aestronglyMeasurable
      (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB' q)
  have ha1 : a' ≤ 1 := a'.2.2
  have hsplit : ∫ q in Ioc a 1, F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free =
      ∫ q in Ioc a a', F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free +
      ∫ q in Ioc a' 1, F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free := by
    rw [← Ioc_union_Ioc_eq_Ioc haa ha1]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => absurd h2.1 (not_lt.mpr h1.2)) measurableSet_Ioc hgi.integrableOn hgi.integrableOn
  have hdiff : ∫ q in Ioc a' 1, F' (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free -
      ∫ q in Ioc a' 1, F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free =
      ∫ q in Ioc a' 1, (F' (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) -
        F (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) ∂w.free :=
    (integral_sub hgi'.integrableOn hgi.integrableOn).symm
  have hI1 : |∫ q in Ioc a' 1, (F' (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) -
        F (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) ∂w.free| ≤ E := by
    have h := norm_integral_le_of_norm_le_const (μ := w.free.restrict (Ioc a' 1))
      (f := fun q => F' (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) -
        F (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) (C := E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun q hq => by
        rw [Real.norm_eq_abs]; exact hBr q hq.1))
    rw [measureReal_restrict_apply_univ, Real.norm_eq_abs] at h
    have hm1 : w.free.real (Ioc a' 1) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans hMass
    exact h.trans (mul_le_of_le_one_right hE hm1)
  have hI2 : |∫ q in Ioc a a', F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free| ≤
      B * w.free.real (Ioc a a') := by
    have h := norm_integral_le_of_norm_le_const (μ := w.free.restrict (Ioc a a'))
      (f := fun q => F (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) (C := B)
      (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)
    rwa [measureReal_restrict_apply_univ, Real.norm_eq_abs] at h
  rw [hsplit]
  have key : ∀ P Q I1 I2 I3 : ℝ, (P - I1) - (Q - (I2 + I3)) = (P - Q) - (I1 - I3) + I2 := by
    intros; ring
  rw [key, hdiff]
  calc _ ≤ |F' (.leaf (x ::ₘ o ::ₘ 0)) - F (.leaf (x ::ₘ o ::ₘ 0))| +
        |∫ q in Ioc a' 1, (F' (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) -
          F (CompactTree.branchAt q x (.leaf (o ::ₘ 0)))) ∂w.free| +
        |∫ q in Ioc a a', F (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ E + E + B * w.free.real (Ioc a a') := add_le_add (add_le_add hLeaf hI1) hI2
    _ = _ := by ring

private def Good {X : Type} (s' : ClockLevel) (x o : X) (T : CompactTree X) : Prop :=
  T = .leaf (x ::ₘ o ::ₘ 0) ∨ ∃ q, s' < q ∧ T = CompactTree.branchAt q x (.twig o)

private theorem two_choose_abs {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hMass : w.free.real univ ≤ 1) (x y o o' : X) (s : ClockLevel)
    (Φ : CompactTree X → CompactTree X → ℝ) (hΦ : ∀ L R, |Φ L R| ≤ 6) :
    |(CompactTree.twig o).choose w x s (fun L => (CompactTree.twig o').choose w y s (Φ L))| ≤ 24 := by
  have h : ∀ L, |(CompactTree.twig o').choose w y s (Φ L)| ≤ 12 := fun L => by
    have := twig_choose_abs w y o' s (Φ L) (by norm_num) (hΦ _ _) (fun _ => hΦ _ _) hMass
    linarith
  have := twig_choose_abs w x o s (fun L => (CompactTree.twig o').choose w y s (Φ L))
    (by norm_num : (0:ℝ) ≤ 12) (h _) (fun _ => h _) hMass
  linarith

private theorem two_choose_move {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hMass : w.free.real univ ≤ 1) (x y o o' : X) {s s' : ClockLevel} (hss : s ≤ s')
    (Φ : ClockLevel → CompactTree X → CompactTree X → ℝ) (hΦ : ∀ p L R, |Φ p L R| ≤ 6)
    (hmO : ∀ p, Measurable fun q =>
      (CompactTree.twig o').choose w y p (Φ p (CompactTree.branchAt q x (.twig o))))
    (hmI : ∀ p L, Measurable fun q => Φ p L (CompactTree.branchAt q y (.twig o')))
    {Eφ : ℝ} (hcore : ∀ L R, Good s' x o L → Good s' y o' R → |Φ s' L R - Φ s L R| ≤ Eφ) :
    |(CompactTree.twig o).choose w x s' (fun L => (CompactTree.twig o').choose w y s' (Φ s' L)) -
      (CompactTree.twig o).choose w x s (fun L => (CompactTree.twig o').choose w y s (Φ s L))| ≤
      4 * Eφ + 24 * w.free.real (Ioc s s') := by
  have hν : 0 ≤ w.free.real (Ioc s s') := measureReal_nonneg
  have inner : ∀ p L, |(CompactTree.twig o').choose w y p (Φ p L)| ≤ 12 := fun p L => by
    have := twig_choose_abs w y o' p (Φ p L) (by norm_num) (hΦ _ _ _) (fun _ => hΦ _ _ _) hMass
    linarith
  have hinner : ∀ L, Good s' x o L →
      |(CompactTree.twig o').choose w y s' (Φ s' L) - (CompactTree.twig o').choose w y s (Φ s L)| ≤
        2 * Eφ + 6 * w.free.real (Ioc s s') := by
    intro L hL
    exact twig_choose_move w y o' hss (Φ s L) (Φ s' L) (hmI s L) (hmI s' L)
      (fun _ => hΦ _ _ _) (fun _ => hΦ _ _ _) (hcore L _ hL (Or.inl rfl))
      (fun q hq => hcore L _ hL (Or.inr ⟨q, hq, rfl⟩)) hMass
  have := twig_choose_move w x o hss
    (fun L => (CompactTree.twig o').choose w y s (Φ s L))
    (fun L => (CompactTree.twig o').choose w y s' (Φ s' L)) (hmO s) (hmO s')
    (fun _ => inner _ _) (fun _ => inner _ _) (hinner _ (Or.inl rfl))
    (fun q hq => hinner _ (Or.inr ⟨q, hq, rfl⟩)) hMass
  linarith

private def ctx {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel) (c : Fin l → Bool → CompactTree Y)
    (xs : List (Fin l)) (X : CompactTree Y) : CompactTree Y :=
  xs.foldr (fun i T => .fork (τ i) (.cons (c i false) (.cons (c i true) (.cons T .nil)))) X

private theorem ctx_cons {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel) (c : Fin l → Bool → CompactTree Y)
    (i : Fin l) (xs : List (Fin l)) (X : CompactTree Y) :
    ctx τ c (i :: xs) X =
      .fork (τ i) (.cons (c i false) (.cons (c i true) (.cons (ctx τ c xs X) .nil))) := rfl

private theorem ctx_ttm {Y E : Type} [MeasurableSpace E] {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) :
    ∀ (F : E → CompactTree Y → ℝ), TreeTestMeasurable F →
      TreeTestMeasurable (fun e X => F e (ctx τ c xs X)) := by
  induction xs with
  | nil => intro F hF; exact hF
  | cons i xs ih =>
    intro F hF
    have h1 : TreeTestMeasurable (fun e Y => F e
        (.fork (τ i) (.cons (c i false) (.cons (c i true) (.cons Y .nil))))) :=
      (((hF.forkFixed (τ i)).tailFixed (c i false)).tailFixed (c i true)).headFixed .nil
    exact ih _ h1

private theorem ctx_retime {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (g : ClockLevel → ClockLevel)
    (hτ : ∀ i, g (τ i) = τ i) (hc : ∀ i b, (c i b).retimeClocks g = c i b)
    (xs : List (Fin l)) (X : CompactTree Y) :
    (ctx τ c xs X).retimeClocks g = ctx τ c xs (X.retimeClocks g) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [ctx_cons, ctx_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, hτ, hc, ih]

private theorem ctx_window {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (J : Set ClockLevel)
    (hτ : ∀ i, τ i ∉ J) (hc : ∀ i b, (c i b).windowForks J = 0)
    (xs : List (Fin l)) (X : CompactTree Y) :
    (ctx τ c xs X).windowForks J = X.windowForks J := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.windowForks, CompactForest.windowForks, hτ i, ite_false, hc, ih,
      zero_add, add_zero]

private theorem ctx_ordered {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (hc : ∀ i b, Deletion.Ordered (τ i) (c i b))
    (X : CompactTree Y) (xs : List (Fin l)) (hmono : xs.Pairwise (fun i j => τ i ≤ τ j))
    (hX : ∀ i ∈ xs, Deletion.Ordered (τ i) X) :
    ∀ a, (∀ i ∈ xs, a ≤ τ i) → Deletion.Ordered a X → Deletion.Ordered a (ctx τ c xs X) := by
  induction xs with
  | nil => intro a _ h; exact h
  | cons i xs ih =>
    intro a ha _
    rw [ctx_cons]
    have hp := List.pairwise_cons.mp hmono
    exact ⟨ha i List.mem_cons_self, hc i false, hc i true,
      ih hp.2 (fun j hj => hX j (List.mem_cons_of_mem _ hj)) (τ i) hp.1
        (hX i List.mem_cons_self), trivial⟩

private theorem ctx_size {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (hc : ∀ i b, (c i b).size ≤ 5)
    (xs : List (Fin l)) (X : CompactTree Y) :
    (ctx τ c xs X).size ≤ 11 * xs.length + X.size := by
  induction xs with
  | nil => simp [ctx]
  | cons i xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.size, CompactForest.size, List.length_cons]
    have h1 := hc i false
    have h2 := hc i true
    omega

private theorem ctx_mem_X {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) (X : CompactTree Y) (z : Y)
    (hz : z ∈ X.labels) : z ∈ (ctx τ c xs X).labels := by
  induction xs with
  | nil => exact hz
  | cons i xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add]
    exact Or.inr (Or.inr (Or.inl ih))

private theorem ctx_mem_c {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) (X : CompactTree Y) (z : Y)
    (i : Fin l) (b : Bool) (hi : i ∈ xs) (hz : z ∈ (c i b).labels) :
    z ∈ (ctx τ c xs X).labels := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add]
    rcases List.mem_cons.mp hi with h | h
    · subst h
      cases b
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl (ih h)))

private theorem ctx_card {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (slot : Fin l)
    (hc : ∀ i, Multiset.card (c i false).labels + Multiset.card (c i true).labels ≤
      2 + if i = slot then 2 else 0)
    (xs : List (Fin l)) (X : CompactTree Y) :
    Multiset.card (ctx τ c xs X).labels ≤
      2 * xs.length + 2 * xs.count slot + Multiset.card X.labels := by
  induction xs with
  | nil => simp [ctx]
  | cons i xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.card_add,
      Multiset.card_zero, List.length_cons, List.count_cons]
    have h := hc i
    by_cases hi : i = slot
    · subst hi
      simp only [ite_true, beq_self_eq_true] at h ⊢
      omega
    · have hb : (i == slot) = false := by simpa using hi
      simp only [hi, ite_false, hb] at h ⊢
      omega

private theorem six_bound {A B C D E F G : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hD : |D| ≤ 1) (hE : |E| ≤ 1) (hF : |F| ≤ 1) (hG : |G| ≤ 1) :
    |A - B * C - (D - B * E) * F - (G - B * F) * E| ≤ 6 := by
  have p1 : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hX : |D - B * E| ≤ 2 := (abs_sub _ _).trans (by linarith [p1 B E hB hE])
  have hY : |G - B * F| ≤ 2 := (abs_sub _ _).trans (by linarith [p1 B F hB hF])
  have hXF : |(D - B * E) * F| ≤ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (D - B * E), abs_nonneg F]
  have hYE : |(G - B * F) * E| ≤ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (G - B * F), abs_nonneg E]
  have h1 := abs_sub (A - B * C - (D - B * E) * F) ((G - B * F) * E)
  have h2 := abs_sub (A - B * C) ((D - B * E) * F)
  have h3 := abs_sub A (B * C)
  linarith [p1 B C hB hC]

private theorem scalarFactor_two_abs {O : Type} {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (a c : O) (i j : ℕ) (hij : i ≠ j) (T : CompactTree (Name O)) :
    |scalarFactor Q μ (pair a c) {i,j} T| ≤ 6 := by
  have hm : ∀ b U, |Q.m μ (pair a c) b U T| ≤ 1 := fun b U =>
    Q.abs_m μ (pair a c) le_rfl (fun z => (pair_abs a c z).le) b U T
  unfold scalarFactor
  rw [cumulant_two _ i j hij, cumulant_one, cumulant_one]
  exact six_bound (hm _ _) (hm _ _) (hm _ _) (hm _ _) (hm _ _) (hm _ _) (hm _ _)

private theorem scalar_ttm {O : Type} {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (a c : O) (A : Labels) :
    TreeTestMeasurable (fun (_ : Unit) (T : CompactTree (Name O)) => scalarFactor Q μ (pair a c) A T) := by
  intro t
  exact ((scalar_admissible Q μ (pair a c) (fun z => (pair_abs a c z).le) A).meas t).comp
    measurable_snd

private def brShape {Y : Type} (x o : Y) : CompactShape Y :=
  .fork (.cons (.leaf (o ::ₘ 0)) (.cons (.leaf (x ::ₘ 0)) .nil))

private theorem outer_ttm {Y : Type} (F : Unit → CompactTree Y → ℝ) (hF : TreeTestMeasurable F)
    (p : ClockLevel) (x o : Y) :
    TreeTestMeasurable (fun (q : ClockLevel) (R : CompactTree Y) =>
      F () (.fork p (.cons (CompactTree.branchAt q x (.twig o)) (.cons R .nil)))) := by
  have h := ((hF.forkFixed p).tail (brShape x o)).headFixed .nil
  intro t
  have hg : Measurable (fun z : ClockLevel × CompactShape.clocks t =>
      ((((), (z.1, ((), ((), ())))) : Unit × CompactShape.clocks (brShape x o)), z.2)) :=
    (measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  exact (h t).comp hg

private theorem inner_meas {Y : Type} (F : Unit → CompactTree Y → ℝ) (hF : TreeTestMeasurable F)
    (p : ClockLevel) (L : CompactTree Y) (x o : Y) :
    Measurable (fun q : ClockLevel =>
      F () (.fork p (.cons L (.cons (CompactTree.branchAt q x (.twig o)) .nil)))) := by
  have h := (((hF.forkFixed p).tailFixed L).tail (brShape x o)).eval .nil
  have hg : Measurable (fun q : ClockLevel =>
      (((), (q, ((), ((), ())))) : Unit × CompactShape.clocks (brShape x o))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact h.comp hg

private abbrev cU {l : ℕ} (slot : Fin l) (side : Bool) (U : Twig.Tree l) :
    Fin l → Bool → Twig.Tree l :=
  fun i b => if i = slot ∧ b = side then U else CompactTree.twig (.inl (some i, b))

private theorem tree_eq {l : ℕ} (τ : Fin l → Level) (slot : Fin l) (side : Bool) (U : Twig.Tree l)
    (p : Level) (L R : Twig.Tree l) :
    shortTwigTree τ slot side U p L R =
      ctx τ (cU slot side U) (List.finRange l) (.fork p (.cons L (.cons R .nil))) := rfl

private theorem good_facts {Y : Type} {s' : ClockLevel} {x o : Y} {T : CompactTree Y}
    (h : Good s' x o T) :
    x ∈ T.labels ∧ o ∈ T.labels ∧ Multiset.card T.labels = 2 ∧ T.size ≤ 3 := by
  rcases h with rfl | ⟨q, -, rfl⟩
  · simp [CompactTree.labels, CompactTree.size]
  · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.labels, CompactTree.forestLabels,
      CompactTree.size, CompactForest.size]

private theorem good_ordered {Y : Type} {s' : ClockLevel} {x o : Y} {T : CompactTree Y}
    (h : Good s' x o T) (p : ClockLevel) (hp : p ≤ s') : Deletion.Ordered p T := by
  rcases h with rfl | ⟨q, hq, rfl⟩
  · trivial
  · exact ⟨hp.trans hq.le, trivial, trivial, trivial⟩

private theorem card_active_two {l : ℕ} (i j : ℕ) (hij : i ≠ j) :
    (active (O := JointName l) {i, j}).card = 2 * (l + 1) + 4 := by
  have h0 : (active (O := JointName l) ∅).card = 2 * (l + 1) := by
    simp [active]
    ring
  let _ : DecidableEq (Name (JointName l)) := instDecidableEqName
  have hj := active_insert (O := JointName l) ∅ j
  rw [Finset.insert_empty] at hj
  have hi := active_insert (O := JointName l) {j} i
  have n1 : mark (O := JointName l) j true ∉ active ∅ := by simp
  have n2 : mark (O := JointName l) j false ∉ insert (mark j true) (active ∅) := by
    simp [mark_distinct]
  have n3 : mark (O := JointName l) i true ∉ active {j} := by simp [hij]
  have n4 : mark (O := JointName l) i false ∉ insert (mark i true) (active {j}) := by
    simp [mark_distinct, hij]
  rw [hi, Finset.card_insert_of_notMem n4, Finset.card_insert_of_notMem n3, hj,
    Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1, h0]

private theorem labels_eq {l : ℕ} (e : Twig.Arm l) (τ : Fin l → Level) (U : Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (p s' : Level) (L R : Twig.Tree l)
    (hL : Good s' e.left (.inl (none,false)) L) (hR : Good s' e.right (.inl (none,true)) R) :
    (shortTwigTree τ e.slot e.side U p L R).labels =
      (active (O := JointName l) {e.i, e.j}).val := by
  rw [tree_eq]
  set M := (ctx τ (cU e.slot e.side U) (List.finRange l)
    (.fork p (.cons L (.cons R .nil)))).labels with hM
  have hXl : (CompactTree.fork p (.cons L (.cons R .nil))).labels = L.labels + (R.labels + 0) := rfl
  obtain ⟨hLx, hLo, hLc, -⟩ := good_facts hL
  obtain ⟨hRx, hRo, hRc, -⟩ := good_facts hR
  have memL : ∀ z, z ∈ L.labels → z ∈ M := fun z hz =>
    ctx_mem_X _ _ _ _ z (by rw [hXl]; exact Multiset.mem_add.mpr (Or.inl hz))
  have memR : ∀ z, z ∈ R.labels → z ∈ M := fun z hz =>
    ctx_mem_X _ _ _ _ z (by
      rw [hXl]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hz))))
  have memC : ∀ z (i : Fin l) (b : Bool), z ∈ (cU e.slot e.side U i b).labels → z ∈ M :=
    fun z i b hz => ctx_mem_c _ _ _ _ z i b (List.mem_finRange i) hz
  have hUmem : ∀ z, z ∈ U.labels → z ∈ M := fun z hz =>
    memC z e.slot e.side (by simp only [cU, and_self, ite_true]; exact hz)
  have hcard : Multiset.card M ≤ 2 * (l + 1) + 4 := by
    have h := ctx_card τ (cU e.slot e.side U) e.slot ?_ (List.finRange l)
      (.fork p (.cons L (.cons R .nil)))
    · rw [List.length_finRange, List.count_eq_one_of_mem (List.nodup_finRange l)
        (List.mem_finRange _), hXl] at h
      simp only [Multiset.card_add, Multiset.card_zero, hLc, hRc] at h
      rw [hM]
      omega
    · intro i
      by_cases hi : i = e.slot
      · subst hi
        cases e.side <;> simp [cU, hU, CompactTree.twig, CompactTree.labels]
      · simp [cU, hi, CompactTree.twig, CompactTree.labels]
  have hle : (active (O := JointName l) {e.i, e.j}).val ≤ M := by
    rw [Multiset.le_iff_subset (active _).nodup]
    intro z hz
    rcases z with ⟨k, bb⟩ | ⟨n, bb⟩
    · rcases k with _ | k
      · cases bb
        · exact memL _ hLo
        · exact memR _ hRo
      · by_cases hk : k = e.slot ∧ bb = e.side
        · obtain ⟨rfl, rfl⟩ := hk
          exact hUmem _ (by rw [hU]; simp)
        · exact memC _ k bb (by simp [cU, hk, CompactTree.twig, CompactTree.labels])
    · have hn : n = e.i ∨ n = e.j := by
        have := (active_mark (O := JointName l) {e.i, e.j} n bb).mp (Finset.mem_val.mp hz)
        simpa using this
      have hx : mark e.i e.ex ∈ M := hUmem _ (by rw [hU]; simp)
      have hy : mark e.j e.ey ∈ M := hUmem _ (by rw [hU]; simp)
      have hl : e.left ∈ M := memL _ hLx
      have hr : e.right ∈ M := memR _ hRx
      have hl' : mark e.i (!e.ex) ∈ M := by
        cases hs : e.swap
        · simpa [Twig.Arm.left, hs] using hl
        · simpa [Twig.Arm.right, hs] using hr
      have hr' : mark e.j (!e.ey) ∈ M := by
        cases hs : e.swap
        · simpa [Twig.Arm.right, hs] using hr
        · simpa [Twig.Arm.left, hs] using hl
      change mark n bb ∈ M
      rcases hn with rfl | rfl
      · by_cases hb : bb = e.ex
        · rw [hb]; exact hx
        · have : bb = !e.ex := by cases bb <;> cases h : e.ex <;> simp_all
          rw [this]; exact hl'
      · by_cases hb : bb = e.ey
        · rw [hb]; exact hy
        · have : bb = !e.ey := by cases bb <;> cases h : e.ey <;> simp_all
          rw [this]; exact hr'
  have hcA : Multiset.card (active (O := JointName l) {e.i, e.j}).val = 2 * (l + 1) + 4 := by
    rw [Finset.card_val]; exact card_active_two e.i e.j e.distinct
  exact (Multiset.eq_of_le_of_card_le hle (by rw [hcA]; exact hcard)).symm

private noncomputable abbrev Φ {f : Twig.Fixed} {l : ℕ} (b : Twig.Band f) (e : Twig.Arm l) (τ : Fin l → Level)
    (U : Twig.Tree l) (p : ClockLevel) (L R : Twig.Tree l) : ℝ :=
  scalarFactor b.site b.D.profile.val (pair ((none,false) : JointName l) (none,true)) {e.i,e.j}
    (shortTwigTree τ e.slot e.side U p L R)

private theorem core {f : Twig.Fixed} {l : ℕ} (b : Twig.Band f) (e : Twig.Arm l)
    (τ : Fin l → Level) (hτ : Monotone τ) (U : Twig.Tree l) (hU : e.valid (τ e.slot) U)
    {s s' : Level} (hs : ∀ i, τ i ≤ s) (hss : s ≤ s') (L R : Twig.Tree l)
    (hL : Good s' e.left (.inl (none,false)) L) (hR : Good s' e.right (.inl (none,true)) R) :
    |Φ b e τ U s' L R - Φ b e τ U s L R| ≤
      cumulantMoveCap 2 * (scalarMovingSlopeCap (Real.sqrt b.site.scalarRate) (11*l+7) (11*l+7) *
        ((varianceMap b.D s' : ℝ) - varianceMap b.D s)) := by
  obtain ⟨hBef, hlab, hord, -, hsz⟩ := hU
  have : Infinite ClockLevel := (Set.Icc_infinite (zero_lt_one' ℝ)).to_subtype
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image τ ∪ U.forkNodes ∪ L.forkNodes ∪ R.forkNodes)
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hu
  obtain ⟨⟨⟨hτu, hUu⟩, hLu⟩, hRu⟩ := hu
  let c := cU e.slot e.side U
  let T := ctx τ c (List.finRange l) (.fork u (.cons L (.cons R .nil)))
  have hret : ∀ p, T.retimeClocks (Function.update id u p) =
      shortTwigTree τ e.slot e.side U p L R := by
    intro p
    rw [tree_eq]
    have hfix : ∀ (V : Twig.Tree l), u ∉ V.forkNodes →
        V.retimeClocks (Function.update id u p) = V := fun V hV =>
      CompactTree.retime_eq_of_fixed _ V (fun q hq =>
        Function.update_of_ne (fun h => hV (by rw [← h]; exact hq)) _ _)
    rw [ctx_retime τ c _ (fun i => Function.update_of_ne (fun h => hτu ⟨i, h⟩) _ _)]
    · simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, Function.update_self,
        hfix L hLu, hfix R hRu]
      rfl
    · intro i bb
      simp only [c, cU]
      split_ifs
      · exact hfix U hUu
      · rfl
  have hwin : T.windowForks {u} = u ::ₘ 0 := by
    have hz : ∀ (V : Twig.Tree l), u ∉ V.forkNodes → V.windowForks {u} = 0 := fun V hV =>
      CompactTree.windowForks_eq_zero_of_disjoint V {u} (fun q hq hqu => hV (by
        rw [Set.mem_singleton_iff.mp hqu] at hq; exact hq))
    rw [ctx_window τ c {u} (fun i h => hτu ⟨i, Set.mem_singleton_iff.mp h⟩)]
    · simp [CompactTree.windowForks, CompactForest.windowForks, hz L hLu, hz R hRu]
    · intro i bb
      simp only [c, cU]
      split_ifs
      · exact hz U hUu
      · rfl
  have hlabT : T.labels = (active (O := JointName l) {e.i, e.j}).val := by
    rw [← CompactTree.retime_labels (Function.update id u s), hret]
    exact labels_eq e τ U hlab s s' L R hL hR
  have hordP : ∀ p, s ≤ p → p ≤ s' →
      Deletion.Ordered 0 (shortTwigTree τ e.slot e.side U p L R) := by
    intro p hp1 hp2
    rw [tree_eq]
    have hX : Deletion.Ordered p (CompactTree.fork p (.cons L (.cons R .nil))) :=
      ⟨le_rfl, good_ordered hL p hp2, good_ordered hR p hp2, trivial⟩
    refine ctx_ordered τ c ?_ _ _ ((List.pairwise_lt_finRange l).imp (fun h => hτ h.le))
      (fun i _ => hX.mono ((hs i).trans hp1)) 0 (fun i _ => bot_le) (hX.mono bot_le)
    intro i bb
    simp only [c, cU]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      cases U with
      | leaf => trivial
      | fork q cs => exact ⟨(hBef q cs rfl).le, (Deletion.from_strict hord).2⟩
    · trivial
  have hmain := scalarFactor_symbolicSlot_lipschitz b.site b.D.profile.val
    ((none,false) : JointName l) (none,true) (by simp) {e.i, e.j} T id u s s' hwin hlabT
    (by rw [hret]; exact hordP s le_rfl hss) (by rw [hret]; exact hordP s' hss le_rfl)
  dsimp only at hmain
  rw [hret, hret, Finset.card_pair e.distinct,
    CompactRow.ofTrial_levelClock b.D b.hr b.ht b.hc] at hmain
  have hΔ : (varianceMap b.D s : ℝ) ≤ varianceMap b.D s' :=
    (CompactRow.trialVarianceClock_properties b.D b.hc).2.1.monotone hss
  rw [abs_of_nonneg (sub_nonneg.mpr hΔ)] at hmain
  have hsize : T.size ≤ 11 * l + 7 := by
    have h := ctx_size τ c (fun i bb => by
      simp only [c, cU]
      split_ifs
      · exact hsz
      · simp [CompactTree.twig, CompactTree.size]) (List.finRange l)
      (.fork u (.cons L (.cons R .nil)))
    have hL3 := (good_facts hL).2.2.2
    have hR3 := (good_facts hR).2.2.2
    simp only [CompactTree.size, CompactForest.size, List.length_finRange] at h
    change T.size ≤ _ at h
    omega
  refine hmain.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (scalarMovingSlopeCap_mono _ hsize hsize) (sub_nonneg.mpr hΔ)) (cumulantMoveCap_nonneg 2))

private theorem slope_main {f : Twig.Fixed} {l : ℕ} (b : Twig.Band f) (e : Twig.Arm l)
    (τ : Fin l → Level) (hτ : Monotone τ) (U : Twig.Tree l) (hU : e.valid (τ e.slot) U)
    (s s' : Level) (hs : ∀ i, τ i ≤ s) (hss : s ≤ s') :
    |Twig.coeff b e τ s U| ≤ 24 ∧
    |Twig.coeff b e τ s' U - Twig.coeff b e τ s U| ≤
      4 * (cumulantMoveCap 2 * scalarMovingSlopeCap (Real.sqrt b.site.scalarRate) (11*l+7) (11*l+7)) *
        ((varianceMap b.D s' : ℝ) - varianceMap b.D s) + 24 * (freeMeasure b.D).real (Ioc s s') := by
  have : IsFiniteMeasure (freeMeasure b.D) := ⟨freeMeasure_univ_lt_top b.D⟩
  let w := CompactWeights.ofFree b.D.s (freeMeasure b.D)
  have : IsFiniteMeasure w.free := ‹IsFiniteMeasure (freeMeasure b.D)›
  have hMass : w.free.real univ ≤ 1 := by
    change (freeMeasure b.D).real univ ≤ 1
    rw [freeMeasure_real_univ_reserve]
    linarith [b.D.floorRange.1]
  have hΦ : ∀ p L R, |Φ b e τ U p L R| ≤ 6 := fun p L R =>
    scalarFactor_two_abs _ _ _ _ _ _ e.distinct _
  have hF : TreeTestMeasurable (fun (_ : Unit) X =>
      scalarFactor b.site b.D.profile.val (pair ((none,false) : JointName l) (none,true))
        {e.i,e.j} (ctx τ (cU e.slot e.side U) (List.finRange l) X)) :=
    ctx_ttm τ _ _ _ (scalar_ttm _ _ _ _ _)
  have hco : ∀ p, Twig.coeff b e τ p U =
      (CompactTree.twig (.inl ((none,false) : JointName l))).choose w e.left p (fun L =>
        (CompactTree.twig (.inl ((none,true) : JointName l))).choose w e.right p
          (Φ b e τ U p L)) := fun p => rfl
  rw [hco, hco]
  refine ⟨two_choose_abs w hMass e.left e.right _ _ s (Φ b e τ U s) (hΦ s), ?_⟩
  have h := two_choose_move w hMass e.left e.right (.inl ((none,false) : JointName l))
    (.inl ((none,true) : JointName l)) hss (Φ b e τ U) hΦ
    (fun p => (outer_ttm _ hF p e.left (.inl (none,false))).choose_fixed w
      (CompactWeights.ofFree_left_measurable _ _) (CompactWeights.ofFree_right_measurable _ _)
      e.right p (.twig (.inl (none,true))))
    (fun p L => inner_meas _ hF p L e.right (.inl (none,true)))
    (fun L R hL hR => core b e τ hτ U hU hs hss L R hL hR)
  refine h.trans (le_of_eq ?_)
  change _ = _ + 24 * w.free.real (Ioc s s')
  ring

private theorem scalarRate_le {n : ℕ} (Q : CompactRow n) : Q.scalarRate ≤ Q.beta ^ 2 := by
  have ht := Q.time_range
  have hb : 0 ≤ Q.beta ^ 2 := sq_nonneg _
  have hfrac : (n:ℝ) * (Q.time * (Q.beta ^ 2 / (n + 1 : ℝ))) ≤ Q.time * Q.beta ^ 2 := by
    rw [show (n:ℝ) * (Q.time * (Q.beta ^ 2 / (n + 1 : ℝ))) =
      Q.time * Q.beta ^ 2 * ((n:ℝ) / (n + 1)) by ring]
    exact mul_le_of_le_one_right (mul_nonneg ht.1.le hb)
      ((div_le_one (by positivity)).mpr (by linarith))
  change (1 - Q.time) * Q.beta ^ 2 + (n:ℝ) * (Q.time * (Q.beta ^ 2 / (n + 1 : ℝ))) ≤ Q.beta ^ 2
  nlinarith

private theorem rate_bound (c m l : ℕ) (hl : l ≤ m + 2) (r B : ℝ) (hr0 : 0 ≤ r) (hrB : r ≤ B)
    (hc : max (B / 2) (Real.exp B) < 2 ^ c) :
    4 * (cumulantMoveCap 2 * scalarMovingSlopeCap (Real.sqrt r) (11*l+7) (11*l+7)) ≤
      Twig.rate (125 + 61 * c) m := by
  have h93 : cumulantMoveCap 2 = 93 := by norm_num [cumulantMoveCap]
  have hE : Real.exp r ≤ 2 ^ c :=
    (Real.exp_le_exp.mpr hrB).trans ((le_max_right _ _).trans hc.le)
  have hB2 : r / 2 ≤ 2 ^ c :=
    (div_le_div_of_nonneg_right hrB (by norm_num)).trans ((le_max_left _ _).trans hc.le)
  set n := 11 * l + 7 with hn
  have hn2 : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hcap : 4 * (cumulantMoveCap 2 * scalarMovingSlopeCap (Real.sqrt r) n n) ≤
      (2:ℝ) ^ (9 + 3 * c + 4 * n + 2 * c * n) := by
    rw [h93]
    unfold scalarMovingSlopeCap scalarTreeSlopeCap
    rw [Real.sq_sqrt hr0]
    calc 4 * (93 * (r / 2 * ((n:ℝ) ^ 2 * ((n:ℝ) * Real.exp r ^ n * Real.exp r) ^ 2)))
        = 372 * (r / 2 * ((n:ℝ) ^ 2 * ((n:ℝ) * Real.exp r ^ n * Real.exp r) ^ 2)) := by ring
      _ ≤ 512 * ((2:ℝ) ^ c * (((2:ℝ) ^ n) ^ 2 * ((2:ℝ) ^ n * ((2:ℝ) ^ c) ^ n * (2:ℝ) ^ c) ^ 2)) := by
        gcongr
        norm_num
      _ = (2:ℝ) ^ (9 + 3 * c + 4 * n + 2 * c * n) := by ring
  have hexp : 9 + 3 * c + 4 * n + 2 * c * n ≤ (125 + 61 * c) * (m + 1) ^ 2 := by
    have h1 : c * n ≤ c * (11 * m + 29) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
    have h3 : (125 + 61 * c) * (m + 1) ≤ (125 + 61 * c) * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left _ h2
    have h4 : n ≤ 11 * m + 29 := by omega
    nlinarith
  exact hcap.trans (pow_le_pow_right₀ (by norm_num) hexp)

public theorem TwigSlope : SKSharp.Twig.SlopeStatement := by
  intro f
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max (f.β ^ 2 / 2) (Real.exp (f.β ^ 2)))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨125 + 61 * c, fun b => ?_⟩
  intro m l hl e τ hτ U hU s s' hs hss
  obtain ⟨h1, h2⟩ := slope_main b e τ hτ U hU s s' hs hss
  refine ⟨h1, h2.trans ?_⟩
  have hβ : b.site.beta = f.β := b.node.2.1
  have hr0 : 0 ≤ b.site.scalarRate := b.site.scalarRate_pos.le
  have hrB : b.site.scalarRate ≤ f.β ^ 2 := hβ ▸ scalarRate_le b.site
  have hK := rate_bound c m l hl _ _ hr0 hrB hc
  have h24 : (24:ℝ) ≤ Twig.rate (125 + 61 * c) m := by
    unfold Twig.rate
    calc (24:ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ ((125 + 61 * c) * (m + 1) ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le (c * (m + 1) ^ 2)])
  have hΔ : (varianceMap b.D s : ℝ) ≤ varianceMap b.D s' :=
    (CompactRow.trialVarianceClock_properties b.D b.hc).2.1.monotone hss
  have hν : 0 ≤ (freeMeasure b.D).real (Ioc s s') := measureReal_nonneg
  change _ ≤ Twig.rate (125 + 61 * c) m *
    (((varianceMap b.D s' : ℝ) - varianceMap b.D s) + (freeMeasure b.D).real (Ioc s s'))
  nlinarith [mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hΔ),
    mul_le_mul_of_nonneg_right h24 hν]

end SKSharp.Short.Proofs
