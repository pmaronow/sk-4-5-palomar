module
public import SX.Long.Statements.ExteriorTwig
public import KNamedScalarCumulantMove
public import HeatCompactChooseMeasure

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long.Proofs

noncomputable section

open SKSharp.Long.Exterior SKSharp.LongTwig
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Cavity

private def E4 (ν : Measure Level) (l : Level) (a : ℝ) (b c : Level → ℝ)
    (e : Level → Level → ℝ) : ℝ :=
  a - ∫ s in Ioc l 1, b s ∂ν - ∫ r in Ioc l 1, (c r - ∫ s in Ioc l 1, e r s ∂ν) ∂ν

private lemma intOn {ν : Measure Level} [IsFiniteMeasure ν] {f : Level → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (S : Set Level) : IntegrableOn f S ν :=
  (Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)).integrableOn

private lemma absInt_le {ν : Measure Level} [IsFiniteMeasure ν] {f : Level → ℝ} {B : ℝ}
    (S : Set Level) (hB : ∀ x ∈ S, |f x| ≤ B) : |∫ x in S, f x ∂ν| ≤ B * ν.real S := by
  have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := S) (f := f) (C := B)
    (measure_lt_top _ _) (fun x hx => by simpa [Real.norm_eq_abs] using hB x hx)
  simpa [Real.norm_eq_abs] using this

private lemma inner_meas {ν : Measure Level} [IsFiniteMeasure ν] {e : Level → Level → ℝ}
    (he : Measurable (Function.uncurry e)) (S : Set Level) :
    Measurable (fun r => ∫ s in S, e r s ∂ν) := by
  have h := (he.stronglyMeasurable.integral_prod_right' (ν := ν.restrict S)).measurable
  exact h

private lemma inner_bound {ν : Measure Level} [IsFiniteMeasure ν] {e : Level → Level → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hν : ν.real univ ≤ 1) (hB : ∀ r s, |e r s| ≤ B) (S : Set Level) (r : Level) :
    |∫ s in S, e r s ∂ν| ≤ B := by
  refine (absInt_le S (fun s _ => hB r s)).trans ?_
  have : ν.real S ≤ 1 := (measureReal_mono (subset_univ S)).trans hν
  nlinarith [measureReal_nonneg (μ := ν) (s := S)]

private lemma diff_int_le {ν : Measure Level} [IsFiniteMeasure ν] {f g : Level → ℝ} {L : ℝ}
    {S : Set Level} (hf : IntegrableOn f S ν) (hg : IntegrableOn g S ν)
    (hL : ∀ x ∈ S, |f x - g x| ≤ L) :
    |∫ x in S, f x ∂ν - ∫ x in S, g x ∂ν| ≤ L * ν.real S := by
  rw [← integral_sub hf hg]
  exact absInt_le S hL

private lemma real_le_one {ν : Measure Level} (hν : ν.real univ ≤ 1) (S : Set Level)
    [IsFiniteMeasure ν] : ν.real S ≤ 1 :=
  (measureReal_mono (subset_univ S)).trans hν

private lemma E4_lip {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (l : Level) {a a' L B : ℝ} {b b' c c' : Level → ℝ} {e e' : Level → Level → ℝ}
    (hB0 : 0 ≤ B) (hL0 : 0 ≤ L)
    (hb : Measurable b) (hb' : Measurable b') (hc : Measurable c) (hc' : Measurable c')
    (he : Measurable (Function.uncurry e)) (he' : Measurable (Function.uncurry e'))
    (hbB : ∀ s, |b s| ≤ B) (hbB' : ∀ s, |b' s| ≤ B) (hcB : ∀ s, |c s| ≤ B)
    (hcB' : ∀ s, |c' s| ≤ B) (heB : ∀ r s, |e r s| ≤ B) (heB' : ∀ r s, |e' r s| ≤ B)
    (ha : |a - a'| ≤ L) (hbL : ∀ s ∈ Ioc l 1, |b s - b' s| ≤ L)
    (hcL : ∀ r ∈ Ioc l 1, |c r - c' r| ≤ L)
    (heL : ∀ r ∈ Ioc l 1, ∀ s ∈ Ioc l 1, |e r s - e' r s| ≤ L) :
    |E4 ν l a b c e - E4 ν l a' b' c' e'| ≤ 4 * L := by
  set S := Ioc l 1
  have hm := real_le_one hν S
  have hm0 : 0 ≤ ν.real S := measureReal_nonneg
  have h1 := diff_int_le (ν := ν) (intOn hb hbB S) (intOn hb' hbB' S) hbL
  have hg := inner_meas (ν := ν) he S
  have hg' := inner_meas (ν := ν) he' S
  have hgB := inner_bound hB0 hν heB S
  have hgB' := inner_bound hB0 hν heB' S
  have hgL : ∀ r ∈ S, |∫ s in S, e r s ∂ν - ∫ s in S, e' r s ∂ν| ≤ L * ν.real S := fun r hr =>
    diff_int_le (intOn (he.comp (measurable_const.prodMk measurable_id)) (heB r) S)
      (intOn (he'.comp (measurable_const.prodMk measurable_id)) (heB' r) S) (heL r hr)
  have h2 := diff_int_le (ν := ν) (S := S)
    (f := fun r => c r - ∫ s in S, e r s ∂ν) (g := fun r => c' r - ∫ s in S, e' r s ∂ν)
    (intOn (f := fun r => c r - ∫ s in S, e r s ∂ν) (hc.sub hg) (B := B + B)
      (fun r => (abs_sub _ _).trans (add_le_add (hcB r) (hgB r))) S)
    (intOn (f := fun r => c' r - ∫ s in S, e' r s ∂ν) (hc'.sub hg') (B := B + B)
      (fun r => (abs_sub _ _).trans (add_le_add (hcB' r) (hgB' r))) S)
    (L := L + L * ν.real S) (fun r hr => by
      have := abs_sub_le_iff.mp (hgL r hr); have := abs_sub_le_iff.mp (hcL r hr)
      rw [abs_le]; constructor <;> linarith)
  unfold E4
  have e1 : L * ν.real S ≤ L := by nlinarith
  have e2 : (L + L * ν.real S) * ν.real S ≤ 2 * L := by nlinarith
  rw [abs_le] at ha h1 h2 ⊢
  constructor <;> linarith [ha.1, ha.2, h1.1, h1.2, h2.1, h2.2]

private lemma split_int {ν : Measure Level} [IsFiniteMeasure ν] {f : Level → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {l' l : Level} (hl : l' ≤ l) :
    ∫ x in Ioc l' 1, f x ∂ν = ∫ x in Ioc l' l, f x ∂ν + ∫ x in Ioc l 1, f x ∂ν := by
  rw [← Ioc_union_Ioc_eq_Ioc hl l.2.2]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (intOn hf hB _) (intOn hf hB _)

private lemma E4_lower {ν : Measure Level} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {l' l : Level} (hl : l' ≤ l) {a B : ℝ} {b c : Level → ℝ} {e : Level → Level → ℝ}
    (hB0 : 0 ≤ B) (hb : Measurable b) (hc : Measurable c)
    (he : Measurable (Function.uncurry e))
    (hbB : ∀ s, |b s| ≤ B) (hcB : ∀ s, |c s| ≤ B) (heB : ∀ r s, |e r s| ≤ B) :
    |E4 ν l a b c e - E4 ν l' a b c e| ≤ 4 * B * ν.real (Ioc l' l) := by
  set δ := ν.real (Ioc l' l)
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hm := real_le_one hν (Ioc l 1)
  have hm0 : 0 ≤ ν.real (Ioc l 1) := measureReal_nonneg
  have hrow (r : Level) : Measurable (fun s => e r s) := he.comp (measurable_const.prodMk measurable_id)
  have hsplit_e (r : Level) := split_int (ν := ν) (hrow r) (heB r) hl
  let g (r : Level) := ∫ s in Ioc l 1, e r s ∂ν
  let g' (r : Level) := ∫ s in Ioc l' 1, e r s ∂ν
  have hg : Measurable g := inner_meas he _
  have hg' : Measurable g' := inner_meas he _
  have hgB : ∀ r, |g r| ≤ B := inner_bound hB0 hν heB _
  have hgB' : ∀ r, |g' r| ≤ B := inner_bound hB0 hν heB _
  have hk : ∀ r, |c r - g' r| ≤ B + B := fun r => (abs_sub _ _).trans (add_le_add (hcB r) (hgB' r))
  have hk2 : ∀ r, |c r - g r| ≤ B + B := fun r => (abs_sub _ _).trans (add_le_add (hcB r) (hgB r))
  have hsplit_k := split_int (ν := ν) (f := fun r => c r - g' r) (hc.sub hg') hk hl
  have hsplit_b := split_int (ν := ν) hb hbB hl
  have hdb := absInt_le (ν := ν) (Ioc l' l) (fun s _ => hbB s)
  have hdk := absInt_le (ν := ν) (Ioc l' l) (fun s _ => hk s)
  have hgg : ∀ r ∈ Ioc l 1, |(c r - g' r) - (c r - g r)| ≤ B * δ := by
    intro r _
    have h := absInt_le (ν := ν) (Ioc l' l) (fun s _ => heB r s)
    have : (c r - g' r) - (c r - g r) = -∫ s in Ioc l' l, e r s ∂ν := by
      simp only [g, g', hsplit_e r]; ring
    rw [this, abs_neg]; exact h
  have h3 := diff_int_le (ν := ν) (f := fun r => c r - g' r) (g := fun r => c r - g r)
    (intOn (f := fun r => c r - g' r) (hc.sub hg') hk _)
    (intOn (f := fun r => c r - g r) (hc.sub hg) hk2 _) hgg
  unfold E4
  change |a - ∫ s in Ioc l 1, b s ∂ν - ∫ r in Ioc l 1, (c r - g r) ∂ν -
    (a - ∫ s in Ioc l' 1, b s ∂ν - ∫ r in Ioc l' 1, (c r - g' r) ∂ν)| ≤ 4 * B * δ
  rw [hsplit_b, hsplit_k]
  have e3 : B * δ * ν.real (Ioc l 1) ≤ B * δ := by
    have := mul_nonneg hB0 hδ0; nlinarith
  rw [abs_le] at hdb hdk h3 ⊢
  constructor <;> nlinarith [hdb.1, hdb.2, hdk.1, hdk.2, h3.1, h3.2]

private abbrev SF (d : Row) (f : Panel) (T : Tree) : ℝ :=
  scalarFactor d.Q d.D.profile.val (pair a b) {f.i,f.j} T

private abbrev armV (f : Panel) (u : Choice) (r : Level) : Tree :=
  CompactTree.branchAt r (xMate f u) (CompactTree.twig (hName u))
private abbrev armW (f : Panel) (u : Choice) (r : Level) : Tree :=
  CompactTree.branchAt r (yMate f u) (CompactTree.twig (kName u))

private abbrev Fm (d : Row) (f : Panel) (u : Choice) (m q : Level) (U V W : Tree) : ℝ :=
  SF d f (pack m q u U V W)

private abbrev E4F (d : Row) (f : Panel) (u : Choice) (l m q : Level) (U : Tree) : ℝ :=
  E4 (freeMeasure d.D) l
    (Fm d f u m q U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u)))
    (fun s => Fm d f u m q U (leaf (hName u) (xMate f u)) (armW f u s))
    (fun r => Fm d f u m q U (armV f u r) (leaf (kName u) (yMate f u)))
    (fun r s => Fm d f u m q U (armV f u r) (armW f u s))

private lemma connected_eq (d : Row) (f : Panel) (u : Choice) (z : LongList) (U : Tree) :
    connected d f u z U = E4F d f u z.1 z.1 z.2 U := rfl

open CompactShape in
private def TM {E : Type} [MeasurableSpace E] (F : E → Tree) : Prop :=
  ∃ t : CompactShape X, ∃ c : E → clocks t, Measurable c ∧ ∀ e, F e = CompactShape.realize t (c e)

open CompactShape in
private def FM {E : Type} [MeasurableSpace E] (F : E → CompactForest X) : Prop :=
  ∃ ts : CompactForestShape X, ∃ c : E → forestClocks ts, Measurable c ∧
    ∀ e, F e = realizeForest ts (c e)

section
variable {E : Type} [MeasurableSpace E]
open CompactShape

private lemma TM_const (T : Tree) : TM (fun _ : E => T) :=
  ⟨(shapeOf T).1, fun _ => (shapeOf T).2, measurable_const, fun _ => (realize_shapeOf T).symm⟩

private lemma FM_nil : FM (fun _ : E => (CompactForest.nil : CompactForest X)) :=
  ⟨.nil, fun _ => (), measurable_const, fun _ => rfl⟩

private lemma FM_cons {F : E → Tree} {G : E → CompactForest X} (hF : TM F) (hG : FM G) :
    FM (fun e => .cons (F e) (G e)) := by
  obtain ⟨t, c, hc, hF⟩ := hF
  obtain ⟨ts, c', hc', hG⟩ := hG
  exact ⟨.cons t ts, fun e => (c e, c' e), hc.prodMk hc', fun e => by
    simp only [realizeForest, hF, hG]⟩

private lemma TM_fork {l : E → Level} {G : E → CompactForest X} (hl : Measurable l) (hG : FM G) :
    TM (fun e => .fork (l e) (G e)) := by
  obtain ⟨ts, c, hc, hG⟩ := hG
  exact ⟨.fork ts, fun e => (l e, c e), hl.prodMk hc, fun e => by simp only [CompactShape.realize, hG]⟩

private lemma TM_meas {φ : Tree → ℝ} (hφ : ∀ t, Measurable (fun q : clocks t => φ (CompactShape.realize t q)))
    {F : E → Tree} (hF : TM F) : Measurable (fun e => φ (F e)) := by
  obtain ⟨t, c, hc, hF⟩ := hF
  simp_rw [hF]
  exact (hφ t).comp hc

private lemma TM_branch {l : E → Level} (hl : Measurable l) (x y : X) :
    TM (fun e => CompactTree.branchAt (l e) y (CompactTree.twig x)) := by
  unfold CompactTree.branchAt
  exact TM_fork hl (FM_cons (TM_const _) (FM_cons (TM_const _) FM_nil))

private lemma TM_pack {m : E → Level} (hm : Measurable m) (q : Level) (u : Choice) (U : Tree)
    {V W : E → Tree} (_hV : TM V) (_hW : TM W) :
    TM (fun e => pack (m e) q u U (V e) (W e)) := by
  obtain ⟨c, h, x, y⟩ := u
  have hU := TM_const (E := E) U
  have hs0 := TM_const (E := E) (CompactTree.twig (.inl (side false)))
  have hs1 := TM_const (E := E) (CompactTree.twig (.inl (side true)))
  cases c <;> cases h <;>
    simp only [pack, Bool.false_eq_true, ↓reduceIte] <;>
    exact TM_fork measurable_const (FM_cons (by assumption) (FM_cons (by assumption)
      (FM_cons (TM_fork hm (FM_cons (by assumption) (FM_cons (by assumption) FM_nil))) FM_nil)))

end

private lemma SF_shape (d : Row) (f : Panel) :
    ∀ t, Measurable (fun q : CompactShape.clocks t => SF d f (CompactShape.realize t q)) :=
  (scalar_admissible d.Q d.D.profile.val (pair a b) (fun w => (pair_abs a b w).le) {f.i,f.j}).meas

private lemma SF_bound (d : Row) (f : Panel) (T : Tree) :
    |SF d f T| ≤ cumulantBound {f.i,f.j} :=
  abs_scalarFactor d.Q d.D.profile.val (pair a b) (fun w => (pair_abs a b w).le) {f.i,f.j} T

private instance freeFinite (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite _ _

private lemma free_univ (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  change ((freeMeasure D) univ).toReal ≤ 1
  rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

section
variable (d : Row) (f : Panel) (u : Choice) (m q : Level) (U : Tree)

private lemma meas_b : Measurable (fun s =>
    Fm d f u m q U (leaf (hName u) (xMate f u)) (armW f u s)) :=
  TM_meas (SF_shape d f) (TM_pack measurable_const q u U (TM_const _)
    (TM_branch measurable_id _ _))

private lemma meas_c : Measurable (fun r =>
    Fm d f u m q U (armV f u r) (leaf (kName u) (yMate f u))) :=
  TM_meas (SF_shape d f) (TM_pack measurable_const q u U
    (TM_branch measurable_id _ _) (TM_const _))

private lemma meas_e : Measurable (Function.uncurry fun r s =>
    Fm d f u m q U (armV f u r) (armW f u s)) :=
  TM_meas (E := Level × Level) (F := fun x => pack m q u U (armV f u x.1) (armW f u x.2))
    (SF_shape d f) (TM_pack measurable_const q u U
    (TM_branch measurable_fst _ _) (TM_branch measurable_snd _ _))

end

private lemma lower_part (d : Row) (f : Panel) (u : Choice) {q p : Level} (hqp : q ≤ p)
    (U : Tree) :
    |E4F d f u p q q U - E4F d f u q q q U| ≤
      4 * cumulantBound {f.i,f.j} * (freeMeasure d.D).real (Ioc q p) :=
  E4_lower (free_univ d.D) hqp (by positivity) (meas_b d f u q q U) (meas_c d f u q q U)
    (meas_e d f u q q U) (fun _ => SF_bound d f _) (fun _ => SF_bound d f _)
    (fun _ _ => SF_bound d f _)

mutual
private theorem fresh_tree {v : Level} (m : Level) : ∀ (T : Tree), v ∉ T.windowForks univ →
    T.windowForks {v} = 0 ∧ T.retimeClocks (Function.update id v m) = T
  | .leaf _, _ => ⟨rfl, rfl⟩
  | .fork r cs, h => by
      simp only [CompactTree.windowForks, mem_univ, ite_true, Multiset.mem_cons, not_or] at h
      have ih := fresh_forest m cs h.2
      have hr : r ∉ ({v} : Set Level) := fun h' => h.1 (Set.mem_singleton_iff.mp h').symm
      refine ⟨?_, ?_⟩
      · simp only [CompactTree.windowForks, hr, ite_false, ih.1]
      · simp only [CompactTree.retimeClocks, ih.2,
          Function.update_of_ne (Ne.symm h.1), id]

private theorem fresh_forest {v : Level} (m : Level) : ∀ (cs : CompactForest X),
    v ∉ cs.windowForks univ →
    cs.windowForks {v} = 0 ∧ cs.retimeClocks (Function.update id v m) = cs
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons T ts, h => by
      simp only [CompactForest.windowForks, Multiset.mem_add, not_or] at h
      have h1 := fresh_tree m T h.1
      have h2 := fresh_forest m ts h.2
      exact ⟨by simp only [CompactForest.windowForks, h1.1, h2.1, add_zero],
        by simp only [CompactForest.retimeClocks, h1.2, h2.2]⟩
end

private lemma exists_fresh (s : Multiset Level) : ∃ v : Level, v ∉ s := by
  have : Infinite Level := (Set.Icc_infinite (zero_lt_one' ℝ)).to_subtype
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset s.toFinset
  exact ⟨v, fun h => hv (Multiset.mem_toFinset.mpr h)⟩

private lemma arm_labels {p : Level} {x y : X} {V : Tree} (hV : Arm p x y V) :
    V.labels = x ::ₘ y ::ₘ 0 := by
  rcases hV with rfl | ⟨r, _, rfl⟩
  · exact Multiset.cons_swap y x 0
  · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.labels, CompactTree.forestLabels]

private lemma pack_labels (f : Panel) (u : Choice) (m q : Level) (U V W : Tree)
    (hU : U.labels = cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)
    (hV : V.labels = hName u ::ₘ xMate f u ::ₘ 0)
    (hW : W.labels = kName u ::ₘ yMate f u ::ₘ 0) :
    (pack m q u U V W).labels = (active (O := O) {f.i,f.j}).val := by
  have hij := f.ne
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;>
    simp only [pack, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, hU, hV, hW,
        cName, xName, yName, hName, kName, xMate, yMate, side, current, Bool.false_eq_true,
        ↓reduceIte, add_zero, Multiset.add_cons, Bool.not_false, Bool.not_true]
  all_goals
    refine (Multiset.Nodup.ext ?_ (Finset.nodup _)).mpr ?_
    · cases e <;> cases g <;> simp [mark, hij, hij.symm]
    · intro x
      rcases x with ⟨o1, o2⟩ | ⟨k, b⟩
      · simp only [Finset.mem_val, active_original, iff_true]
        rcases o1 with _ | ⟨z⟩ <;> cases o2 <;> simp [Fin.fin_one_eq_zero]
      · change _ ↔ mark k b ∈ active (O := O) {f.i, f.j}
        rw [active_mark]
        cases b <;> cases e <;> cases g <;> simp [mark] <;> tauto

private lemma pack_retime {v x q : Level} (hq : q ≠ v) (u : Choice) {U V W : Tree}
    (hU : U.retimeClocks (Function.update id v x) = U)
    (hV : V.retimeClocks (Function.update id v x) = V)
    (hW : W.retimeClocks (Function.update id v x) = W) :
    (pack v q u U V W).retimeClocks (Function.update id v x) = pack x q u U V W := by
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;>
    simp only [pack, CompactTree.retimeClocks, CompactForest.retimeClocks, Bool.false_eq_true,
      ↓reduceIte, CompactTree.retimeTwig, hU, hV, hW, Function.update_self,
      Function.update_of_ne hq, id]

private lemma pack_window {v q : Level} (hq : q ≠ v) (u : Choice) {U V W : Tree}
    (hU : U.windowForks {v} = 0) (hV : V.windowForks {v} = 0) (hW : W.windowForks {v} = 0) :
    (pack v q u U V W).windowForks {v} = v ::ₘ 0 := by
  have hq' : q ∉ ({v} : Set Level) := hq
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;>
    simp only [pack, CompactTree.windowForks, CompactForest.windowForks, Bool.false_eq_true,
      ↓reduceIte, CompactTree.windowForks_twig, hU, hV, hW, hq', Set.mem_singleton_iff,
      add_zero, zero_add]

private lemma pack_size (m q : Level) (u : Choice) (U V W : Tree) :
    (pack m q u U V W).size = 3 + U.size + V.size + W.size := by
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;>
    simp only [pack, CompactTree.size, CompactForest.size, Bool.false_eq_true,
      ↓reduceIte, CompactTree.twig] <;> omega

private lemma arm_size {p : Level} {x y : X} {V : Tree} (hV : Arm p x y V) : V.size ≤ 3 := by
  rcases hV with rfl | ⟨r, _, rfl⟩
  · simp [leaf, CompactTree.size]
  · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.size, CompactForest.size]

private lemma arm_ordered {p x' : Level} {x y : X} {V : Tree} (hV : Arm p x y V) (hx : x' ≤ p) :
    Deletion.Ordered x' V := by
  rcases hV with rfl | ⟨r, hr, rfl⟩
  · trivial
  · exact ⟨hx.trans hr.le, trivial, trivial, trivial⟩

private lemma legal_ordered {q : Level} {U : Tree} (h1 : U.orderedForks) (h2 : Before q U) :
    Deletion.Ordered q U := by
  have h := Deletion.from_strict h1
  cases U with
  | leaf => trivial
  | fork r cs => exact ⟨(h2 r cs rfl).le, h.2⟩

private lemma pack_ordered {x q : Level} (hqx : q ≤ x) (u : Choice) {U V W : Tree}
    (hU : Deletion.Ordered q U) (hV : Deletion.Ordered x V) (hW : Deletion.Ordered x W) :
    Deletion.Ordered 0 (pack x q u U V W) := by
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;> simp only [pack, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨q.2.1, by first | assumption | trivial, by first | assumption | trivial,
      ⟨hqx, by assumption, by assumption, trivial⟩, trivial⟩

private abbrev lipCap (d : Row) (p q : Level) : ℝ :=
  cumulantMoveCap 2 * (Scalar.scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 *
    |(d.Q.levelClock p : ℝ) - d.Q.levelClock q|)

private lemma point_lip (d : Row) (f : Panel) (u : Choice) {q p : Level} (hqp : q ≤ p)
    (U : Tree) (hU : Legal f u q U) {V W : Tree} (hV : Arm p (hName u) (xMate f u) V)
    (hW : Arm p (kName u) (yMate f u) W) :
    |Fm d f u p q U V W - Fm d f u q q U V W| ≤ lipCap d p q := by
  obtain ⟨v, hv⟩ := exists_fresh (q ::ₘ (U.windowForks univ + V.windowForks univ +
    W.windowForks univ))
  simp only [Multiset.mem_cons, Multiset.mem_add, not_or] at hv
  have hqv : q ≠ v := fun h => hv.1 h.symm
  have fU (x : Level) := fresh_tree x U hv.2.1.1
  have fV (x : Level) := fresh_tree x V hv.2.1.2
  have fW (x : Level) := fresh_tree x W hv.2.2
  have hab : a ≠ b := by decide
  have key := scalarFactor_symbolicSlot_lipschitz d.Q d.D.profile.val a b hab {f.i,f.j}
    (pack v q u U V W) id v q p (pack_window hqv u (fU p).1 (fV p).1 (fW p).1)
    (pack_labels f u v q U V W hU.2.2.2 (arm_labels hV) (arm_labels hW))
    (by rw [pack_retime hqv u (fU q).2 (fV q).2 (fW q).2]
        exact pack_ordered le_rfl u (legal_ordered hU.1 hU.2.1) (arm_ordered hV hqp)
          (arm_ordered hW hqp))
    (by rw [pack_retime hqv u (fU p).2 (fV p).2 (fW p).2]
        exact pack_ordered hqp u (legal_ordered hU.1 hU.2.1) (arm_ordered hV le_rfl)
          (arm_ordered hW le_rfl))
  simp only [pack_retime hqv u (fU q).2 (fV q).2 (fW q).2,
    pack_retime hqv u (fU p).2 (fV p).2 (fW p).2, Finset.card_pair f.ne] at key
  refine key.trans ?_
  have hs : (pack v q u U V W).size ≤ 14 := by
    rw [pack_size]; have := hU.2.2.1; have := arm_size hV; have := arm_size hW; omega
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Scalar.scalarMovingSlopeCap_mono _ hs hs) (abs_nonneg _)) (cumulantMoveCap_nonneg 2)

private lemma lip_part (d : Row) (f : Panel) (u : Choice) {q p : Level} (hqp : q ≤ p)
    (U : Tree) (hU : Legal f u q U) :
    |E4F d f u p p q U - E4F d f u p q q U| ≤ 4 * lipCap d p q := by
  have hL0 : 0 ≤ lipCap d p q := mul_nonneg (cumulantMoveCap_nonneg 2)
    (mul_nonneg (Scalar.scalarMovingSlopeCap_nonneg _ _ _) (abs_nonneg _))
  have hV0 : Arm p (hName u) (xMate f u) (leaf (hName u) (xMate f u)) := Or.inl rfl
  have hW0 : Arm p (kName u) (yMate f u) (leaf (kName u) (yMate f u)) := Or.inl rfl
  have hVr (r : Level) (hr : r ∈ Ioc p 1) : Arm p (hName u) (xMate f u) (armV f u r) :=
    Or.inr ⟨r, hr.1, rfl⟩
  have hWr (r : Level) (hr : r ∈ Ioc p 1) : Arm p (kName u) (yMate f u) (armW f u r) :=
    Or.inr ⟨r, hr.1, rfl⟩
  exact E4_lip (free_univ d.D) p (by positivity) hL0
    (meas_b d f u p q U) (meas_b d f u q q U) (meas_c d f u p q U) (meas_c d f u q q U)
    (meas_e d f u p q U) (meas_e d f u q q U)
    (fun _ => SF_bound d f _) (fun _ => SF_bound d f _) (fun _ => SF_bound d f _)
    (fun _ => SF_bound d f _) (fun _ _ => SF_bound d f _) (fun _ _ => SF_bound d f _)
    (point_lip d f u hqp U hU hV0 hW0)
    (fun s hs => point_lip d f u hqp U hU hV0 (hWr s hs))
    (fun r hr => point_lip d f u hqp U hU (hVr r hr) hW0)
    (fun r hr s hs => point_lip d f u hqp U hU (hVr r hr) (hWr s hs))

private lemma moveCap_two : cumulantMoveCap 2 = 93 := by
  norm_num [cumulantMoveCap]

public theorem ExteriorTwigFreeze : SKSharp.Long.Exterior.TwigFreezeStatement := by
  intro d t hd f u z hz U hU
  have hqp : z.2 ≤ z.1 := hz.1.2.1.le
  have h1 := lip_part d f u hqp U hU
  have h2 := lower_part d f u hqp U
  have hcl : d.Q.levelClock = varianceMap d.D := CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  have hφ : |(d.Q.levelClock z.1 : ℝ) - d.Q.levelClock z.2| ≤ d.H := by
    have hmono : (d.Q.levelClock z.2 : ℝ) ≤ d.Q.levelClock z.1 := d.Q.levelClock_mono hqp
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), hcl]
    exact hz.2.2.2.2.2.2.1
  have hν : (freeMeasure d.D).real (Ioc z.2 z.1) ≤ d.H :=
    (measureReal_mono Ioc_subset_Icc_self).trans hz.2.2.2.2.2.2.2.2
  have hslope := hd.cap.slope
  have ht := hd.scale.large
  have hH := hd.scale.pos.2.2.1
  have hB : cumulantBound {f.i, f.j} = 512 := by
    simp only [cumulantBound, Finset.card_pair f.ne]; norm_num
  have hs0 := Scalar.scalarMovingSlopeCap_nonneg (Real.sqrt d.Q.scalarRate) 14 14
  have hcap : lipCap d z.1 z.2 ≤ 93 * (t * d.H) := by
    simp only [lipCap, moveCap_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hslope hφ (abs_nonneg _) (by linarith)) (by norm_num)
  rw [hB] at h2
  change |E4F d f u z.1 z.1 z.2 U - E4F d f u z.2 z.2 z.2 U| ≤ t ^ 2 * d.H
  have hν0 := measureReal_nonneg (μ := freeMeasure d.D) (s := Ioc z.2 z.1)
  have e1 : |E4F d f u z.1 z.1 z.2 U - E4F d f u z.2 z.2 z.2 U| ≤
      4 * (93 * (t * d.H)) + 4 * 512 * d.H := by
    have := abs_sub_le (E4F d f u z.1 z.1 z.2 U) (E4F d f u z.1 z.2 z.2 U)
      (E4F d f u z.2 z.2 z.2 U)
    nlinarith
  refine e1.trans ?_
  have : 372 * t + 2048 ≤ t ^ 2 := by nlinarith
  nlinarith

end
end SKSharp.Long.Proofs
