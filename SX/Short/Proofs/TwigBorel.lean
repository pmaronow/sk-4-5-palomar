module
public import SX.Short.Statements.TwigCore
public import KCompactIntegrate
public import KChoiceFrameMeas
public import HeatCubicTrialFamily

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Short.Proofs
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open Heat Heat.MarkedNames Heat.Sites
open SKSharp.Heat SKSharp.Heat.CompactShape

mutual
  private def bwT {X : Type} (q : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork r cs => q ≤ r ∧ bwF r cs
  private def bwF {X : Type} (q : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => bwT q t ∧ bwF q ts
end

private theorem bwT_fork_iff {X : Type} (q r : ClockLevel) (cs : CompactForest X) :
    bwT q (CompactTree.fork r cs) ↔ q ≤ r ∧ bwF r cs := Iff.rfl

private theorem bwF_cons_iff {X : Type} (q : ClockLevel) (t : CompactTree X) (ts : CompactForest X) :
    bwF q (CompactForest.cons t ts) ↔ bwT q t ∧ bwF q ts := Iff.rfl

private theorem bwT_leaf {X : Type} (q : ClockLevel) (A : Multiset X) : bwT q (CompactTree.leaf A) := trivial

private theorem bwF_nil {X : Type} (q : ClockLevel) : bwF q (CompactForest.nil : CompactForest X) := trivial

private theorem bwT_branchAt {X : Type} {lower r : ClockLevel} (x : X) {T : CompactTree X}
    (h : lower ≤ r) (hT : bwT r T) : bwT lower (CompactTree.branchAt r x T) :=
  (bwT_fork_iff _ _ _).2 ⟨h, (bwF_cons_iff _ _ _).2 ⟨hT, (bwF_cons_iff _ _ _).2
    ⟨bwT_leaf _ _, bwF_nil _⟩⟩⟩

mutual
  private theorem choose_congr_bw {X : Type} (w : CompactWeights) (x : X) :
      (T : CompactTree X) → (lower : ClockLevel) → (f g : CompactTree X → ℝ) →
      bwT lower T → (∀ U, bwT lower U → f U = g U) → T.choose w x lower f = T.choose w x lower g
    | .leaf A, lower, f, g, _, h => by
      simp only [CompactTree.choose]
      rw [h _ (bwT_leaf _ _)]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => h _ (bwT_branchAt x hr.1.le (bwT_leaf _ _)))
    | .fork q cs, lower, f, g, hT, h => by
      have hq : lower ≤ q := ((bwT_fork_iff _ _ _).1 hT).1
      have hcs : bwF q cs := ((bwT_fork_iff _ _ _).1 hT).2
      simp only [CompactTree.choose]
      have e0 : CompactTree.chooseChildren w x q cs (fun ds => f (.fork q ds)) =
          CompactTree.chooseChildren w x q cs (fun ds => g (.fork q ds)) :=
        chooseForest_congr_bw w x cs q (fun ds => f (.fork q ds)) (fun ds => g (.fork q ds)) hcs
          (fun ds hds => h _ ((bwT_fork_iff _ _ _).2 ⟨hq, hds⟩))
      have e1 : f (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) =
          g (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) :=
        h _ ((bwT_fork_iff _ _ _).2 ⟨hq, (bwF_cons_iff _ _ _).2 ⟨bwT_leaf _ _, hcs⟩⟩)
      have e2 : (∫ r in Ioo lower q, f (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free) =
          ∫ r in Ioo lower q, g (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free :=
        setIntegral_congr_fun measurableSet_Ioo
          (fun r hr => h _ (bwT_branchAt x hr.1.le ((bwT_fork_iff _ _ _).2 ⟨hr.2.le, hcs⟩)))
      rw [e0, e1, e2]
  private theorem chooseForest_congr_bw {X : Type} (w : CompactWeights) (x : X) :
      (cs : CompactForest X) → (q : ClockLevel) → (f g : CompactForest X → ℝ) →
      bwF q cs → (∀ ds, bwF q ds → f ds = g ds) →
        CompactTree.chooseChildren w x q cs f = CompactTree.chooseChildren w x q cs g
    | .nil, q, f, g, _, _ => by simp [CompactTree.chooseChildren]
    | .cons t ts, q, f, g, hF, h => by
      have h1 := (bwF_cons_iff _ _ _).1 hF
      simp only [CompactTree.chooseChildren]
      rw [choose_congr_bw w x t q (fun u => f (.cons u ts)) (fun u => g (.cons u ts)) h1.1
          (fun U hU => h _ ((bwF_cons_iff _ _ _).2 ⟨hU, h1.2⟩)),
        chooseForest_congr_bw w x ts q (fun us => f (.cons t us)) (fun us => g (.cons t us)) h1.2
          (fun ds hds => h _ ((bwF_cons_iff _ _ _).2 ⟨h1.1, hds⟩))]
end

private theorem run_congr_bw {X : Type} (w : CompactWeights) (lower : ClockLevel) :
    (xs : List X) → (T : CompactTree X) → (f g : CompactTree X → ℝ) →
    bwT lower T → (∀ U, bwT lower U → f U = g U) → CompactTree.run w lower xs T f = CompactTree.run w lower xs T g
  | [], T, f, g, hT, h => h T hT
  | x :: xs, T, f, g, hT, h => by
    simp only [CompactTree.run]
    exact choose_congr_bw w x T lower _ _ hT (fun U hU => run_congr_bw w lower xs U f g hU h)

mutual
  private theorem bwT_realize {X : Type} : (t : CompactShape X) → (q : ClockLevel) → (c : CompactShape.clocks t) →
      bwT q (CompactShape.realize t c) → CompactShape.clockOrdered q t c
    | .leaf _, _, _, _ => trivial
    | .fork ts, q, c, h => by
      have h' : q ≤ c.1 ∧ bwF c.1 (CompactShape.realizeForest ts c.2) := h
      exact ⟨h'.1, bwF_realizeForest ts c.1 c.2 h'.2⟩
  private theorem bwF_realizeForest {X : Type} : (ts : CompactForestShape X) → (q : ClockLevel) →
      (c : CompactShape.forestClocks ts) →
      bwF q (CompactShape.realizeForest ts c) → CompactShape.forestClockOrdered q ts c
    | .nil, _, _, _ => trivial
    | .cons t ts, q, c, h => by
      have h' : bwT q (CompactShape.realize t c.1) ∧ bwF q (CompactShape.realizeForest ts c.2) := h
      exact ⟨bwT_realize t q c.1 h'.1, bwF_realizeForest ts q c.2 h'.2⟩
end

private theorem productMoment_eq_endpoint {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O)) (hT : bwT 0 T) :
    Sites.productMoment D ht G A T = Sites.endpointProductMoment D ht id G A T := by
  have he : CompactShape.realize (shapeOf T).1 (shapeOf T).2 = T := CompactShape.realize_shapeOf T
  have hT' := hT
  rw [← he] at hT'
  have ho : CompactShape.clockOrdered 0 (shapeOf T).1 (shapeOf T).2 := bwT_realize _ _ _ hT'
  have key : Sites.endpointProductMoment D ht id G A T = Sites.productMoment D ht G A T := by
    conv_lhs => rw [← he, Sites.endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho,
      CompactShape.mapClocks_id]
    conv_rhs => rw [← he, Sites.productMoment, CompactTree.namedEval_realize]
    rfl
  exact key.symm

private theorem foldr_bw {X : Type} {l : ℕ} (τ : Fin l → Level) (hmono : Monotone τ)
    (c : Fin l → Bool → CompactTree X) (hc : ∀ i b, bwT (τ i) (c i b))
    (p : Level) (L R : CompactTree X) (hp : ∀ i, τ i ≤ p) (hL : bwT p L) (hR : bwT p R) :
    ∀ (ks : List (Fin l)), ks.Pairwise (· ≤ ·) → ∀ q : ClockLevel, q ≤ p → (∀ i ∈ ks, q ≤ τ i) →
      bwT q (ks.foldr (fun i T => CompactTree.fork (τ i) (CompactForest.cons (c i false)
        (CompactForest.cons (c i true) (CompactForest.cons T CompactForest.nil))))
        (CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil))))
  | [], _, q, hqp, _ =>
    (bwT_fork_iff _ _ _).2 ⟨hqp, (bwF_cons_iff _ _ _).2 ⟨hL, (bwF_cons_iff _ _ _).2 ⟨hR, bwF_nil _⟩⟩⟩
  | i :: ks, hpw, q, hqp, hq => by
    have hrel := List.pairwise_cons.1 hpw
    have ih := foldr_bw τ hmono c hc p L R hp hL hR ks hrel.2 (τ i) (hp i)
      (fun j hj => hmono (hrel.1 j hj))
    exact (bwT_fork_iff _ _ _).2 ⟨hq i (by simp), (bwF_cons_iff _ _ _).2 ⟨hc i false,
      (bwF_cons_iff _ _ _).2 ⟨hc i true, (bwF_cons_iff _ _ _).2 ⟨ih, bwF_nil _⟩⟩⟩⟩

private theorem ite_cm {E X : Type} [MeasurableSpace E] (P : Prop) [Decidable P] (U : E → CompactTree X)
    (hU : CompactTree.ClockMeasurable U) (T0 : CompactTree X) :
    CompactTree.ClockMeasurable (fun e => if P then U e else T0) := by
  by_cases h : P
  · simpa [h] using hU
  · simpa [h] using CompactTree.ClockMeasurable.const (E := E) T0

private theorem foldr_cm {E X : Type} [MeasurableSpace E] {l : ℕ} (τ : E → Fin l → Level)
    (hτ : ∀ i, Measurable fun e => τ e i) (c : Fin l → Bool → E → CompactTree X)
    (hc : ∀ i b, CompactTree.ClockMeasurable (c i b)) {base : E → CompactTree X}
    (hb : CompactTree.ClockMeasurable base) (ks : List (Fin l)) :
    CompactTree.ClockMeasurable (fun e => ks.foldr (fun i T => CompactTree.fork (τ e i)
      (CompactForest.cons (c i false e) (CompactForest.cons (c i true e) (CompactForest.cons T CompactForest.nil))))
      (base e)) := by
  induction ks with
  | nil => exact hb
  | cons i ks ih =>
    exact CompactTree.ClockMeasurable.fork (hτ i)
      (CompactForest.ClockMeasurable.cons (hc i false) (CompactForest.ClockMeasurable.cons (hc i true)
        (CompactForest.ClockMeasurable.cons ih (CompactForest.ClockMeasurable.const CompactForest.nil))))

private theorem tt_choose {E X : Type} [MeasurableSpace E] {F : E → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left)
    (hR : Measurable w.right) (x : X) {q : E → ClockLevel} (hq : Measurable q) :
    TreeTestMeasurable (fun e T => T.choose w x (q e) (F e)) := by
  intro t
  exact (choose_measurable w hL hR x t hF).comp
    (measurable_fst.prodMk ((hq.comp measurable_fst).prodMk measurable_snd))

private theorem tt_cm {E E' X : Type} [MeasurableSpace E] [MeasurableSpace E'] {F : E' → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) {g : E → E'} (hg : Measurable g) {f : E → CompactTree X}
    (hf : CompactTree.ClockMeasurable f) : Measurable (fun e => F (g e) (f e)) := by
  obtain ⟨S, q, hq, he⟩ := hf
  have h : (fun e => F (g e) (f e)) =
      (fun p : E' × CompactShape.clocks S => F p.1 (CompactShape.realize S p.2)) ∘ (fun e => (g e, q e)) := by
    funext e
    simp only [Function.comp_apply, he e]
  rw [h]
  exact (hF S).comp (hg.prodMk hq)

private theorem nested_meas {E X : Type} [MeasurableSpace E] (w : CompactWeights) [SFinite w.free]
    (hL : Measurable w.left) (hR : Measurable w.right) (x1 x2 : X) (T1 T2 : CompactTree X)
    {s : E → ClockLevel} (hs : Measurable s) {F : E → CompactTree X → CompactTree X → ℝ}
    (hF : ∀ t1 t2 : CompactShape X, Measurable (fun p : E × CompactShape.clocks t1 × CompactShape.clocks t2 =>
        F p.1 (CompactShape.realize t1 p.2.1) (CompactShape.realize t2 p.2.2))) :
    Measurable (fun e => T1.choose w x1 (s e) (fun L => T2.choose w x2 (s e) (fun R => F e L R))) := by
  have hin : TreeTestMeasurable (fun (e : E) (L : CompactTree X) => T2.choose w x2 (s e) (fun R => F e L R)) := by
    intro tL
    have hTT : TreeTestMeasurable (fun (p : E × CompactShape.clocks tL) (R : CompactTree X) =>
        F p.1 (CompactShape.realize tL p.2) R) := by
      intro tR
      exact (hF tL tR).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact TreeTestMeasurable.choose_moving hTT w hL hR x2 (hs.comp measurable_fst) T2
  exact TreeTestMeasurable.choose_moving hin w hL hR x1 hs T1

private theorem abs_spinSign_le (x : Bool) : |Paper.spinSign x| ≤ 1 := by
  cases x <;> norm_num [Paper.spinSign]

private theorem abs_pair_le {l : ℕ} (a b : JointName l) (σ : JointName l → Bool) :
    |pair a b σ| ≤ 1 := by
  unfold pair
  rw [abs_mul]
  have h1 := abs_spinSign_le (σ a)
  have h2 := abs_spinSign_le (σ b)
  nlinarith [abs_nonneg (Paper.spinSign (σ a)), abs_nonneg (Paper.spinSign (σ b))]

private theorem tt_scal {O : Type} {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Finset ℕ) :
    TreeTestMeasurable (fun (_ : Unit) (T : CompactTree (Name O)) => Sites.scalarFactor Q μ L A T) := by
  intro t
  exact ((Sites.scalar_admissible Q μ L hL A).meas t).comp measurable_snd

private theorem shortTwig_cm {E : Type} [MeasurableSpace E] {l : ℕ} (τ : E → Fin l → Level)
    (hτ : ∀ i, Measurable fun e => τ e i) (slot : Fin l) (side : Bool)
    {U L R : E → CompactTree (Name (JointName l))} (hU : CompactTree.ClockMeasurable U)
    (p : E → Level) (hp : Measurable p) (hL : CompactTree.ClockMeasurable L)
    (hR : CompactTree.ClockMeasurable R) :
    CompactTree.ClockMeasurable (fun e => shortTwigTree (τ e) slot side (U e) (p e) (L e) (R e)) := by
  have hc : ∀ (i : Fin l) (b : Bool), CompactTree.ClockMeasurable
      (fun e => if i = slot ∧ b = side then U e else CompactTree.twig (Sum.inl (some i, b))) :=
    fun i b => ite_cm _ U hU _
  have hb := CompactTree.ClockMeasurable.fork hp (CompactForest.ClockMeasurable.cons hL
    (CompactForest.ClockMeasurable.cons hR (CompactForest.ClockMeasurable.const CompactForest.nil)))
  exact foldr_cm τ hτ (fun i b e => if i = slot ∧ b = side then U e else CompactTree.twig (Sum.inl (some i, b)))
    hc hb (List.finRange l)

private theorem tt_psi {Z : Type} [MeasurableSpace Z] {n l : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (w : CompactWeights) [SFinite w.free] (hwL : Measurable w.left) (hwR : Measurable w.right)
    (slot : Fin l) (side : Bool) (a b : JointName l) (A : Finset ℕ)
    (l₀ r₀ : Name (JointName l)) (τ : Z → Fin l → Level) (hτ : ∀ k, Measurable fun z => τ z k)
    (G : Z → JointTest l D.N) (hG : ∀ y, Measurable fun z => G z y)
    (s pl : Z → Level) (hs : Measurable s) (hpl : Measurable pl) :
    TreeTestMeasurable (fun (z : Z) (V : CompactTree (Name (JointName l))) =>
      (CompactTree.twig (Sum.inl a)).choose w l₀ (s z) (fun L =>
        (CompactTree.twig (Sum.inl b)).choose w r₀ (s z) (fun R =>
          Sites.scalarFactor Q D.profile.val (pair a b) A (shortTwigTree (τ z) slot side V (s z) L R))) *
      Sites.endpointProductMoment D ht id (G z) A (shortTwigTree (τ z) slot side V (pl z)
        (.leaf (l₀ ::ₘ Sum.inl a ::ₘ 0)) (.leaf (r₀ ::ₘ Sum.inl b ::ₘ 0)))) := by
  intro tV
  have hC : Measurable (fun p : Z × CompactShape.clocks tV =>
      (CompactTree.twig (Sum.inl a)).choose w l₀ (s p.1) (fun L =>
        (CompactTree.twig (Sum.inl b)).choose w r₀ (s p.1) (fun R =>
          Sites.scalarFactor Q D.profile.val (pair a b) A
            (shortTwigTree (τ p.1) slot side (CompactShape.realize tV p.2) (s p.1) L R)))) := by
    refine nested_meas (E := Z × CompactShape.clocks tV) w hwL hwR l₀ r₀ _ _ (hs.comp measurable_fst) ?_
    intro t1 t2
    exact tt_cm (tt_scal Q D.profile.val (pair a b) (abs_pair_le a b) A) (g := fun _ => ()) measurable_const
      (shortTwig_cm (E := (Z × CompactShape.clocks tV) × CompactShape.clocks t1 × CompactShape.clocks t2)
        (fun q => τ q.1.1) (fun k => (hτ k).comp (measurable_fst.comp measurable_fst)) slot side
        (U := fun q => CompactShape.realize tV q.1.2) ⟨tV, fun q => q.1.2, measurable_snd.comp measurable_fst, fun _ => rfl⟩
        (fun q => s q.1.1) (hs.comp (measurable_fst.comp measurable_fst))
        ⟨t1, fun q => q.2.1, measurable_fst.comp measurable_snd, fun _ => rfl⟩
        ⟨t2, fun q => q.2.2, measurable_snd.comp measurable_snd, fun _ => rfl⟩)
  have hP : Measurable (fun p : Z × CompactShape.clocks tV =>
      Sites.endpointProductMoment D ht id (G p.1) A (shortTwigTree (τ p.1) slot side
        (CompactShape.realize tV p.2) (pl p.1) (.leaf (l₀ ::ₘ Sum.inl a ::ₘ 0)) (.leaf (r₀ ::ₘ Sum.inl b ::ₘ 0)))) :=
    tt_cm (Sites.endpointProductMoment_measurable D ht id measurable_id G hG A) measurable_fst
      (shortTwig_cm (E := Z × CompactShape.clocks tV) (fun p => τ p.1) (fun k => (hτ k).comp measurable_fst)
        slot side (U := fun p => CompactShape.realize tV p.2) ⟨tV, fun p => p.2, measurable_snd, fun _ => rfl⟩
        (fun p => pl p.1) (hpl.comp measurable_fst)
        (CompactTree.ClockMeasurable.const _) (CompactTree.ClockMeasurable.const _))
  exact hC.mul hP

private noncomputable def psiF {Z : Type} {n l : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (w : CompactWeights) (slot : Fin l) (side : Bool) (a b : JointName l) (A : Finset ℕ)
    (l₀ r₀ : Name (JointName l)) (τ : Z → Fin l → Level) (G : Z → JointTest l D.N) (s pl : Z → Level)
    (z : Z) (V : CompactTree (Name (JointName l))) : ℝ :=
  (CompactTree.twig (Sum.inl a)).choose w l₀ (s z) (fun L =>
    (CompactTree.twig (Sum.inl b)).choose w r₀ (s z) (fun R =>
      Sites.scalarFactor Q D.profile.val (pair a b) A (shortTwigTree (τ z) slot side V (s z) L R))) *
  Sites.endpointProductMoment D ht id (G z) A (shortTwigTree (τ z) slot side V (pl z)
    (.leaf (l₀ ::ₘ Sum.inl a ::ₘ 0)) (.leaf (r₀ ::ₘ Sum.inl b ::ₘ 0)))

private theorem bw_group_ae {Z : Type} [MeasurableSpace Z] {n l : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (slot : Fin l) (i j : ℕ) (side swap ex ey : Bool)
    (τ : Z → Fin l → Level) (hτ : ∀ k, Measurable fun z => τ z k)
    (G : Z → JointTest l D.N) (hG : ∀ y, Measurable fun z => G z y)
    (s p : Z → Level) (hs : Measurable s) (hp : Measurable p) (χ : Measure Z)
    (hχ : ∀ᵐ z ∂χ, Monotone (τ z) ∧ ∀ k, τ z k ≤ s z ∧ τ z k ≤ p z) :
    AEStronglyMeasurable (fun z => shortTwigGroup D ht Q (τ z) (G z) slot i j side swap ex ey (s z) (p z)) χ := by
  have hfin : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    exact QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hsf : SFinite (CompactWeights.ofFree D.s (freeMeasure D)).free :=
    (inferInstance : SFinite (freeMeasure D))
  have hwL := CompactWeights.ofFree_left_measurable D.s (freeMeasure D)
  have hwR := CompactWeights.ofFree_right_measurable D.s (freeMeasure D)
  have hΨ := tt_psi (Z := Z) D ht Q (CompactWeights.ofFree D.s (freeMeasure D)) hwL hwR slot side
    ((none, false) : JointName l) ((none, true) : JointName l) ({i, j} : Finset ℕ)
    (if swap then mark j (!ey) else mark i (!ex)) (if swap then mark i (!ex) else mark j (!ey))
    τ hτ G hG s p hs hp
  have hY := tt_choose hΨ (CompactWeights.ofFree D.s (freeMeasure D)) hwL hwR (mark j ey : Name (JointName l))
    (q := fun z => τ z slot) (hτ slot)
  have hfin : Measurable (fun z => CompactTree.run (CompactWeights.ofFree D.s (freeMeasure D)) (τ z slot)
      [(mark i ex : Name (JointName l)), (mark j ey : Name (JointName l))]
      (CompactTree.twig (Sum.inl ((some slot, side) : JointName l)))
      (psiF D ht Q (CompactWeights.ofFree D.s (freeMeasure D)) slot side ((none, false) : JointName l)
        ((none, true) : JointName l) ({i, j} : Finset ℕ)
        (if swap then mark j (!ey) else mark i (!ex)) (if swap then mark i (!ex) else mark j (!ey))
        τ G s p z)) :=
    TreeTestMeasurable.choose_moving hY (CompactWeights.ofFree D.s (freeMeasure D)) hwL hwR
      (mark i ex : Name (JointName l)) (hτ slot) (CompactTree.twig (Sum.inl ((some slot, side) : JointName l)))
  have hgroup : ∀ z, Monotone (τ z) → (∀ k, τ z k ≤ s z ∧ τ z k ≤ p z) →
      shortTwigGroup D ht Q (τ z) (G z) slot i j side swap ex ey (s z) (p z) =
        CompactTree.run (CompactWeights.ofFree D.s (freeMeasure D)) (τ z slot)
          [(mark i ex : Name (JointName l)), (mark j ey : Name (JointName l))]
          (CompactTree.twig (Sum.inl ((some slot, side) : JointName l)))
          (psiF D ht Q (CompactWeights.ofFree D.s (freeMeasure D)) slot side ((none, false) : JointName l)
            ((none, true) : JointName l) ({i, j} : Finset ℕ)
            (if swap then mark j (!ey) else mark i (!ex)) (if swap then mark i (!ex) else mark j (!ey))
            τ G s p z) := by
    intro z hmono hb
    unfold shortTwigGroup
    refine run_congr_bw _ _ _ _ _ _ (bwT_leaf _ _) ?_
    intro V hV
    have hc : ∀ (k : Fin l) (b' : Bool), bwT (τ z k)
        (if k = slot ∧ b' = side then V else CompactTree.twig (Sum.inl (some k, b'))) := by
      intro k b'
      split_ifs with h
      · obtain ⟨rfl, -⟩ := h
        exact hV
      · exact bwT_leaf _ _
    have hbw : bwT 0 (shortTwigTree (τ z) slot side V (p z)
        (.leaf ((if swap then mark j (!ey) else mark i (!ex)) ::ₘ Sum.inl ((none, false) : JointName l) ::ₘ 0))
        (.leaf ((if swap then mark i (!ex) else mark j (!ey)) ::ₘ Sum.inl ((none, true) : JointName l) ::ₘ 0))) :=
      foldr_bw (τ z) hmono
        (fun k b' => if k = slot ∧ b' = side then V else CompactTree.twig (Sum.inl (some k, b'))) hc (p z) _ _
        (fun k => (hb k).2) (bwT_leaf _ _) (bwT_leaf _ _) (List.finRange l)
        ((List.pairwise_lt_finRange l).imp le_of_lt) 0 zero_le (fun k _ => zero_le)
    unfold psiF
    dsimp only
    congr 1
    exact productMoment_eq_endpoint D ht (G z) ({i, j} : Finset ℕ) _ hbw
  have hae : (fun z => CompactTree.run (CompactWeights.ofFree D.s (freeMeasure D)) (τ z slot)
          [(mark i ex : Name (JointName l)), (mark j ey : Name (JointName l))]
          (CompactTree.twig (Sum.inl ((some slot, side) : JointName l)))
          (psiF D ht Q (CompactWeights.ofFree D.s (freeMeasure D)) slot side ((none, false) : JointName l)
            ((none, true) : JointName l) ({i, j} : Finset ℕ)
            (if swap then mark j (!ey) else mark i (!ex)) (if swap then mark i (!ex) else mark j (!ey))
            τ G s p z))
      =ᵐ[χ] (fun z => shortTwigGroup D ht Q (τ z) (G z) slot i j side swap ex ey (s z) (p z)) := by
    filter_upwards [hχ] with z hz
    exact (hgroup z hz.1 hz.2).symm
  exact hfin.aestronglyMeasurable.congr hae

public theorem TwigBorel : SKSharp.Twig.BorelStatement := by
  intro f b Z _ l e τ G s p hτ hG hs hp χ hχ
  exact bw_group_ae b.D b.ht.1 b.site e.slot e.i e.j e.side e.swap e.ex e.ey τ hτ G hG s p hs hp χ hχ

end
end SKSharp.Short.Proofs
