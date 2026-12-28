module
public import SX.Short.Statements.PrimitiveBV

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology SKUpper SKSharp SKSharp.Primitive Heat.Sites
open scoped Classical

noncomputable section

private def clampR (v : ℝ) : ℝ := max 0 (min 1 v)

private lemma clampR_mem (v : ℝ) : clampR v ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

private lemma clampR_measurable : Measurable clampR :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma clampR_cont : Continuous clampR :=
  continuous_const.max (continuous_const.min continuous_id)

private def toLevel (v : ℝ) : Paper.Overlap := ⟨clampR v, clampR_mem v⟩

private lemma toLevel_measurable : Measurable toLevel :=
  clampR_measurable.subtype_mk (h := clampR_mem)

private lemma toLevel_cont : Continuous toLevel := by
  apply Continuous.subtype_mk
  exact clampR_cont

private lemma coe_toLevel (v : ℝ) : ((toLevel v : Paper.Overlap) : ℝ) = clampR v := rfl

private lemma coe_toLevel_of_mem {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ((toLevel v : Paper.Overlap) : ℝ) = v := by
  rw [coe_toLevel]
  unfold clampR
  rw [min_eq_right hv.2, max_eq_right hv.1]

private lemma level_mem_Ioo (q : Paper.Overlap) :
    q ∈ Ioo (0 : Paper.Overlap) 1 ↔ 0 < (q : ℝ) ∧ (q : ℝ) < 1 := by
  rw [Set.mem_Ioo]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private def gridR (h : ℕ) (lo t : ℝ) (j : ℕ) : ℝ :=
  lo + (t-lo) * (((j:ℝ)+1) / ((h:ℝ)+2))

private lemma grid_fraction_pos (h j : ℕ) :
    0 < (((j:ℝ)+1) / ((h:ℝ)+2)) := by positivity

private lemma grid_fraction_lt_one {h j : ℕ} (hj : j ≤ h) :
    (((j:ℝ)+1) / ((h:ℝ)+2)) < 1 := by
  have hj' : (j:ℝ) ≤ h := by exact_mod_cast hj
  have hd : (0:ℝ) < (h:ℝ)+2 := by positivity
  rw [div_lt_one hd]
  linarith

private lemma gridR_bounds {h j : ℕ} {lo t : ℝ} (hlt : lo < t) (hj : j ≤ h) :
    lo < gridR h lo t j ∧ gridR h lo t j < t := by
  have hq0 := grid_fraction_pos h j
  have hq1 := grid_fraction_lt_one hj
  have hgap : 0 < t-lo := by linarith
  unfold gridR
  constructor <;> nlinarith [mul_pos hgap hq0,
    mul_lt_mul_of_pos_left hq1 hgap]

private lemma gridR_strict {h i j : ℕ} {lo t : ℝ} (hlt : lo < t) (hij : i < j) :
    gridR h lo t i < gridR h lo t j := by
  have hden : (0:ℝ) < (h:ℝ)+2 := by positivity
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  have hnum : (i:ℝ)+1 < (j:ℝ)+1 := by linarith
  have hfrac : (((i:ℝ)+1)/((h:ℝ)+2)) < (((j:ℝ)+1)/((h:ℝ)+2)) := by
    apply (div_lt_div_iff₀ hden hden).2
    exact mul_lt_mul_of_pos_right hnum hden
  have hgap : 0 < t-lo := by linarith
  unfold gridR
  exact (add_lt_add_iff_left lo).2 (mul_lt_mul_of_pos_left hfrac hgap)

private def gridLevel (h : ℕ) (lo t : Paper.Overlap) (j : ℕ) : Paper.Overlap :=
  toLevel (gridR h (lo:ℝ) (t:ℝ) j)

private lemma gridLevel_coe {h j : ℕ} {lo t : Paper.Overlap} (hlt : lo < t)
    (hj : j ≤ h) : ((gridLevel h lo t j : Paper.Overlap) : ℝ) = gridR h lo t j := by
  apply coe_toLevel_of_mem
  have hb := gridR_bounds (by exact_mod_cast hlt) hj
  constructor
  · have hlo : (0:ℝ) ≤ (lo:ℝ) := lo.property.1
    linarith
  · have ht : (t:ℝ) ≤ 1 := t.property.2
    linarith

private def chartWeight (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

private lemma chartWeight_pos (i : ℕ) : 0 < chartWeight i := by
  unfold chartWeight
  positivity

private lemma chartWeight_le_one (i : ℕ) : chartWeight i ≤ 1 := by
  unfold chartWeight
  rw [div_le_one (by positivity)]
  have hi : (0:ℝ) ≤ i := by positivity
  linarith

private def blendR (i : ℕ) (a c : ℝ) : ℝ :=
  (1-chartWeight i)*a + chartWeight i*c

private lemma blendR_bounds {i : ℕ} {a c lo t : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hloA : lo ≤ a) (hloC : lo ≤ c) (haT : a ≤ t) (hcT : c < t) :
    0 < blendR i a c ∧ blendR i a c < 1 ∧ lo ≤ blendR i a c ∧ blendR i a c ≤ t := by
  have hw0 := chartWeight_pos i
  have hw1 := chartWeight_le_one i
  have hw' : 0 ≤ 1-chartWeight i := by linarith
  unfold blendR
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hw' ha0.le, mul_pos hw0 hc0]
  · nlinarith [mul_nonneg hw' (show 0 ≤ 1-a by linarith),
      mul_pos hw0 (show 0 < 1-c by linarith)]
  · nlinarith [mul_nonneg hw' (show 0 ≤ a-lo by linarith),
      mul_nonneg hw0.le (show 0 ≤ c-lo by linarith)]
  · nlinarith [mul_nonneg hw' (show 0 ≤ t-a by linarith),
      mul_nonneg hw0.le (show 0 ≤ t-c by linarith)]

private lemma blendR_strict {i : ℕ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c < d) : blendR i a c < blendR i b d := by
  have hw0 := chartWeight_pos i
  have hw1 := chartWeight_le_one i
  have hw' : 0 ≤ 1-chartWeight i := by linarith
  unfold blendR
  nlinarith [mul_nonneg hw' (sub_nonneg.mpr hab), mul_pos hw0 (sub_pos.mpr hcd)]

private lemma pairwise_stamps_iff {α : Type} (R : α → α → Prop) {n : ℕ}
    (f : Fin n → α) (a : α) :
    (List.ofFn f ++ [a]).Pairwise R ↔
      (∀ i j : Fin n, i < j → R (f i) (f j)) ∧ ∀ i : Fin n, R (f i) a := by
  rw [List.pairwise_append, List.pairwise_ofFn]
  constructor
  · rintro ⟨h1, _, h3⟩
    refine ⟨h1, fun i => h3 (f i) ?_ a (by simp)⟩
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by simp, ?_⟩
    intro x hx b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h2 i

private def coordR {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) (j : Fin o.h) : ℝ :=
  ((d.x z).1 j : ℝ)

private def pivotR {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : ℝ := ((d.x z).2 : ℝ)

private def loR {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : ℝ := (d.lo z : ℝ)

private def timeR {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : ℝ := (d.t z : ℝ)

private def hiR {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : ℝ := (d.hi z : ℝ)

private def chartOK {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : Prop :=
  (∀ i j : Fin o.h, i < j → coordR d z i ≤ coordR d z j) ∧
  (∀ i : Fin o.h, coordR d z i ≤ pivotR d z) ∧
  (∀ i : Fin o.h, 0 < coordR d z i ∧ coordR d z i < 1 ∧ loR d z ≤ coordR d z i) ∧
  0 < pivotR d z ∧ pivotR d z < 1 ∧ loR d z ≤ pivotR d z ∧
  pivotR d z < timeR d z ∧ 0 < timeR d z ∧ timeR d z < 1 ∧ timeR d z ≤ hiR d z

private lemma coordR_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (j : Fin o.h) : Measurable (fun z => coordR d z j) := by
  exact (continuous_subtype_val.comp (continuous_apply j)).measurable.comp
    ((measurable_fst.comp d.mx))

private lemma pivotR_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : Measurable (fun z => pivotR d z) := by
  exact continuous_subtype_val.measurable.comp (measurable_snd.comp d.mx)

private lemma loR_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : Measurable (fun z => loR d z) :=
  continuous_subtype_val.measurable.comp d.ml

private lemma timeR_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : Measurable (fun z => timeR d z) :=
  continuous_subtype_val.measurable.comp d.mt

private lemma hiR_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : Measurable (fun z => hiR d z) :=
  continuous_subtype_val.measurable.comp d.mh

private lemma chartOK_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : MeasurableSet {z | chartOK d z} := by
  have hc (j : Fin o.h) := coordR_measurable d j
  have hp := pivotR_measurable d
  have hl := loR_measurable d
  have ht := timeR_measurable d
  have hh := hiR_measurable d
  have hpair : MeasurableSet {z | ∀ i j : Fin o.h, i < j → coordR d z i ≤ coordR d z j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
      by_cases hij : i < j
      · simpa [hij] using (measurableSet_le (hc i) (hc j))
      · simp [hij]
  have hpiv : MeasurableSet {z | ∀ i : Fin o.h, coordR d z i ≤ pivotR d z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hc i) hp
  have hinterior : MeasurableSet {z | ∀ i : Fin o.h,
      0 < coordR d z i ∧ coordR d z i < 1 ∧ loR d z ≤ coordR d z i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (hc i)).inter
      ((measurableSet_lt (hc i) measurable_const).inter (measurableSet_le hl (hc i)))
  have hp0 : MeasurableSet {z | 0 < pivotR d z} := measurableSet_lt measurable_const hp
  have hp1 : MeasurableSet {z | pivotR d z < 1} := measurableSet_lt hp measurable_const
  have hpl : MeasurableSet {z | loR d z ≤ pivotR d z} := measurableSet_le hl hp
  have hpt : MeasurableSet {z | pivotR d z < timeR d z} := measurableSet_lt hp ht
  have ht0 : MeasurableSet {z | 0 < timeR d z} := measurableSet_lt measurable_const ht
  have ht1 : MeasurableSet {z | timeR d z < 1} := measurableSet_lt ht measurable_const
  have hthi : MeasurableSet {z | timeR d z ≤ hiR d z} := measurableSet_le ht hh
  simp only [chartOK, Set.ofPred_and]
  exact hpair.inter (hpiv.inter (hinterior.inter (hp0.inter
    (hp1.inter (hpl.inter (hpt.inter (ht0.inter (ht1.inter hthi))))))))

private def chartTimes {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z) : JointTimes o.h :=
  ((fun j => if chartOK d z then toLevel (blendR i (coordR d z j)
      (gridR o.h (loR d z) (timeR d z) j.val))
    else gridLevel o.h (0:Paper.Overlap) 1 j.val),
    if chartOK d z then toLevel (blendR i (pivotR d z)
      (gridR o.h (loR d z) (timeR d z) o.h))
    else gridLevel o.h (0:Paper.Overlap) 1 o.h)

private def testsOK {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : Prop :=
  IgnoresMovingPair (D := r.D) (d.G z) (none,false) (none,true) ∧
    ∀ y, |d.G z y| ≤ o.C

private def agreesOffPair {O S : Type} (a b : O → S) (p q : O) : Prop :=
  ∀ x, x ≠ p → x ≠ q → a x = b x

private lemma testsOK_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : MeasurableSet {z | testsOK d z} := by
  have hignore : MeasurableSet {z | IgnoresMovingPair (D := r.D) (d.G z)
      (none,false) (none,true)} := by
    change MeasurableSet {z | ∀ (a b : JointName o.h → QuantitativePaper.Configuration r.D.N),
      agreesOffPair a b (none,false) (none,true) → d.G z a = d.G z b}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => by
      by_cases hab : agreesOffPair a b (none,false) (none,true)
      · simpa [hab] using measurableSet_eq_fun (d.mG a) (d.mG b)
      · simp [hab]
  have hbound : MeasurableSet {z | ∀ y, |d.G z y| ≤ o.C} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y => measurableSet_le ((d.mG y).abs) measurable_const
  simpa [testsOK, Set.ofPred_and] using hignore.inter hbound

private lemma gridLevel_interior {h j : ℕ} {lo t : Paper.Overlap} (hlt : lo < t)
    (hj : j ≤ h) : gridLevel h lo t j ∈ Ioo (0:Paper.Overlap) 1 := by
  rw [level_mem_Ioo]
  have hb := gridR_bounds (by exact_mod_cast hlt) hj
  rw [gridLevel_coe hlt hj]
  have hlo : (0:ℝ) ≤ (lo:ℝ) := lo.property.1
  have ht : (t:ℝ) ≤ 1 := t.property.2
  exact ⟨lt_of_le_of_lt hlo hb.1, lt_of_lt_of_le hb.2 ht⟩

private lemma gridLevel_strict {h i j : ℕ} {lo t : Paper.Overlap} (hlt : lo < t)
    (hi : i ≤ h) (hj : j ≤ h) (hij : i < j) : gridLevel h lo t i < gridLevel h lo t j := by
  change ((gridLevel h lo t i : Paper.Overlap) : ℝ) < ((gridLevel h lo t j : Paper.Overlap) : ℝ)
  rw [gridLevel_coe hlt hi, gridLevel_coe hlt hj]
  exact gridR_strict (by exact_mod_cast hlt) hij

private lemma gridR_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (j : ℕ) :
    Measurable (fun z => gridR o.h (loR d z) (timeR d z) j) := by
  unfold gridR
  exact (loR_measurable d).add
    (((timeR_measurable d).sub (loR_measurable d)).mul measurable_const)

private lemma blendCoord_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (i : ℕ) (j : Fin o.h) :
    Measurable (fun z => toLevel (blendR i (coordR d z j)
      (gridR o.h (loR d z) (timeR d z) j.val))) := by
  apply toLevel_measurable.comp
  unfold blendR
  exact (measurable_const.mul (coordR_measurable d j)).add
    (measurable_const.mul (gridR_measurable d j.val))

private lemma blendPivot_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (i : ℕ) :
    Measurable (fun z => toLevel (blendR i (pivotR d z)
      (gridR o.h (loR d z) (timeR d z) o.h))) := by
  apply toLevel_measurable.comp
  unfold blendR
  exact (measurable_const.mul (pivotR_measurable d)).add
    (measurable_const.mul (gridR_measurable d o.h))

private lemma chartTimes_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) : Measurable (chartTimes i d) := by
  have hset := chartOK_measurable d
  have hfst : Measurable (fun z => (chartTimes i d z).1) := by
    apply Measurable.of_eval
    intro j
    dsimp [chartTimes]
    change Measurable (fun z => if chartOK d z then
      toLevel (blendR i (coordR d z j) (gridR o.h (loR d z) (timeR d z) j.val))
      else gridLevel o.h (0:Paper.Overlap) 1 j.val)
    exact Measurable.ite hset (blendCoord_measurable d i j) measurable_const
  have hpiv : Measurable (fun z => (chartTimes i d z).2) := by
    dsimp [chartTimes]
    change Measurable (fun z => if chartOK d z then
      toLevel (blendR i (pivotR d z) (gridR o.h (loR d z) (timeR d z) o.h))
      else gridLevel o.h (0:Paper.Overlap) 1 o.h)
    exact Measurable.ite hset (blendPivot_measurable d i) measurable_const
  change Measurable (fun z => ((chartTimes i d z).1, (chartTimes i d z).2))
  exact Measurable.prodMk hfst hpiv

private lemma chartOld_bounds {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z)
    (hok : chartOK d z) (j : Fin o.h) :
    0 < blendR i (coordR d z j) (gridR o.h (loR d z) (timeR d z) j.val) ∧
      blendR i (coordR d z j) (gridR o.h (loR d z) (timeR d z) j.val) < 1 ∧
      loR d z ≤ blendR i (coordR d z j) (gridR o.h (loR d z) (timeR d z) j.val) ∧
      blendR i (coordR d z j) (gridR o.h (loR d z) (timeR d z) j.val) ≤ timeR d z := by
  rcases hok with ⟨hord, hpivOrder, hcoord, hp0, hp1, hpl, hpt, ht0, ht1, hthi⟩
  have hlt : loR d z < timeR d z := lt_of_le_of_lt hpl hpt
  have hgrid := gridR_bounds hlt (Nat.le_of_lt j.isLt)
  have hlo : (0:ℝ) ≤ loR d z := (d.lo z).property.1
  have htime : timeR d z ≤ 1 := (d.t z).property.2
  rcases hcoord j with ⟨ha0, ha1, hloA⟩
  have haT : coordR d z j ≤ timeR d z := le_trans (hpivOrder j) hpt.le
  exact blendR_bounds ha0 ha1 (lt_of_le_of_lt hlo hgrid.1)
    (lt_of_lt_of_le hgrid.2 htime) hloA hgrid.1.le haT hgrid.2

private lemma chartPivot_bounds {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z)
    (hok : chartOK d z) :
    0 < blendR i (pivotR d z) (gridR o.h (loR d z) (timeR d z) o.h) ∧
      blendR i (pivotR d z) (gridR o.h (loR d z) (timeR d z) o.h) < 1 ∧
      loR d z ≤ blendR i (pivotR d z) (gridR o.h (loR d z) (timeR d z) o.h) ∧
      blendR i (pivotR d z) (gridR o.h (loR d z) (timeR d z) o.h) ≤ timeR d z := by
  rcases hok with ⟨_, _, _, hp0, hp1, hpl, hpt, ht0, ht1, hthi⟩
  have hgrid := gridR_bounds (lt_of_le_of_lt hpl hpt) (Nat.le_refl o.h)
  have htime : timeR d z ≤ 1 := (d.t z).property.2
  exact blendR_bounds hp0 hp1 (lt_of_le_of_lt (d.lo z).property.1 hgrid.1)
    (lt_of_lt_of_le hgrid.2 htime) hpl hgrid.1.le hpt.le hgrid.2

private lemma chartOld_coe {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z)
    (hok : chartOK d z) (j : Fin o.h) :
    ((toLevel (blendR i (coordR d z j)
      (gridR o.h (loR d z) (timeR d z) j.val)) : Paper.Overlap) : ℝ) =
      blendR i (coordR d z j) (gridR o.h (loR d z) (timeR d z) j.val) := by
  apply coe_toLevel_of_mem
  have hb := chartOld_bounds i d z hok j
  exact ⟨hb.1.le, hb.2.1.le⟩

private lemma chartPivot_coe {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z)
    (hok : chartOK d z) :
    ((toLevel (blendR i (pivotR d z)
      (gridR o.h (loR d z) (timeR d z) o.h)) : Paper.Overlap) : ℝ) =
      blendR i (pivotR d z) (gridR o.h (loR d z) (timeR d z) o.h) := by
  apply coe_toLevel_of_mem
  have hb := chartPivot_bounds i d z hok
  exact ⟨hb.1.le, hb.2.1.le⟩

private lemma chartTimes_strict {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z) : strict o (chartTimes i d z) := by
  by_cases hok : chartOK d z
  · have hchart : chartTimes i d z =
        ((fun j => toLevel (blendR i (coordR d z j)
          (gridR o.h (loR d z) (timeR d z) j.val))),
          toLevel (blendR i (pivotR d z)
            (gridR o.h (loR d z) (timeR d z) o.h))) := by
      simp [chartTimes, hok]
    rw [hchart]
    unfold strict
    constructor
    · apply (pairwise_stamps_iff (· < ·) _ _).2
      constructor
      · intro j k hjk
        apply Subtype.coe_lt_coe.mp
        rw [chartOld_coe i d z hok j, chartOld_coe i d z hok k]
        rcases hok with ⟨hord, hpivOrder, _, _, _, hpl, hpt, _, _, _⟩
        exact blendR_strict (hord j k hjk) (gridR_strict
          (lt_of_le_of_lt hpl hpt) hjk)
      · intro j
        apply Subtype.coe_lt_coe.mp
        rw [chartOld_coe i d z hok j, chartPivot_coe i d z hok]
        rcases hok with ⟨_, hpivOrder, _, _, _, hpl, hpt, _, _, _⟩
        exact blendR_strict (hpivOrder j) (gridR_strict
          (lt_of_le_of_lt hpl hpt) j.isLt)
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
        rw [level_mem_Ioo]
        rw [chartOld_coe i d z hok j]
        exact ⟨(chartOld_bounds i d z hok j).1, (chartOld_bounds i d z hok j).2.1⟩
      · rw [List.mem_singleton] at hq
        subst q
        rw [level_mem_Ioo]
        rw [chartPivot_coe i d z hok]
        exact ⟨(chartPivot_bounds i d z hok).1, (chartPivot_bounds i d z hok).2.1⟩
  · have hchart : chartTimes i d z =
        ((fun j => gridLevel o.h (0:Paper.Overlap) 1 j.val),
          gridLevel o.h (0:Paper.Overlap) 1 o.h) := by
      simp [chartTimes, hok]
    rw [hchart]
    unfold strict
    constructor
    · apply (pairwise_stamps_iff (· < ·) _ _).2
      constructor
      · intro j k hjk
        exact gridLevel_strict (by norm_num) (Nat.le_of_lt j.isLt)
          (Nat.le_of_lt k.isLt) hjk
      · intro j
        exact gridLevel_strict (by norm_num) (Nat.le_of_lt j.isLt)
          (Nat.le_refl _) j.isLt
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
        exact gridLevel_interior (by norm_num) (Nat.le_of_lt j.isLt)
      · rw [List.mem_singleton] at hq
        subst q
        exact gridLevel_interior (by norm_num) (Nat.le_refl _)

private lemma chartOK_of_window_moving {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z)
    (hw : shortFreshWindow (d.x z) (d.t z) (d.lo z) (d.hi z))
    (hm : z ∈ moving d) : chartOK d z := by
  rcases hw with ⟨hpw, hmem, hpT, htI, htHi⟩
  have hpair := (pairwise_stamps_iff (· ≤ ·) (d.x z).1 (d.x z).2).mp hpw
  have hmove : (d.x z).2 ≠ d.t z := hm
  have hpT' : (d.x z).2 < d.t z := lt_of_le_of_ne hpT hmove
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact_mod_cast hpair.1 i j hij
  · intro i
    exact_mod_cast hpair.2 i
  · intro i
    have hiMem := hmem ((d.x z).1 i)
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hInside := hiMem.1
    rw [level_mem_Ioo] at hInside
    exact ⟨by exact_mod_cast hInside.1, by exact_mod_cast hInside.2,
      by exact_mod_cast hiMem.2⟩
  · have hpMem := hmem (d.x z).2
      (List.mem_append_right _ (List.mem_singleton_self _))
    have hInside := hpMem.1
    rw [level_mem_Ioo] at hInside
    exact_mod_cast hInside.1
  · have hpMem := hmem (d.x z).2
      (List.mem_append_right _ (List.mem_singleton_self _))
    have hInside := hpMem.1
    rw [level_mem_Ioo] at hInside
    exact_mod_cast hInside.2
  · have hpMem := hmem (d.x z).2
      (List.mem_append_right _ (List.mem_singleton_self _))
    exact_mod_cast hpMem.2
  · exact_mod_cast hpT'
  · rw [level_mem_Ioo] at htI
    exact_mod_cast htI.1
  · rw [level_mem_Ioo] at htI
    exact_mod_cast htI.2
  · exact_mod_cast htHi

private lemma chartTimes_window {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) (z : Z)
    (hok : chartOK d z) :
    shortFreshWindow (chartTimes i d z) (d.t z) (d.lo z) (d.hi z) := by
  have hchart : chartTimes i d z =
        ((fun j => toLevel (blendR i (coordR d z j)
          (gridR o.h (loR d z) (timeR d z) j.val))),
          toLevel (blendR i (pivotR d z)
            (gridR o.h (loR d z) (timeR d z) o.h))) := by
    simp [chartTimes, hok]
  have hs := chartTimes_strict i d z
  have hpLT := (pairwise_stamps_iff (· < ·) (chartTimes i d z).1
    (chartTimes i d z).2).mp hs.1
  rcases hok with ⟨hord, hpivOrder, hcoords, hp0, hp1, hpl, hpt, ht0, ht1, hthi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (pairwise_stamps_iff (· ≤ ·) (chartTimes i d z).1
      (chartTimes i d z).2).2
    exact ⟨fun j k hjk => (hpLT.1 j k hjk).le, fun j => (hpLT.2 j).le⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      refine ⟨hs.2 _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)), ?_⟩
      have hb := chartOld_bounds i d z ⟨hord, hpivOrder, hcoords, hp0, hp1,
        hpl, hpt, ht0, ht1, hthi⟩ j
      apply Subtype.coe_le_coe.mp
      rw [hchart]
      rw [chartOld_coe i d z ⟨hord, hpivOrder, hcoords, hp0, hp1,
        hpl, hpt, ht0, ht1, hthi⟩ j]
      exact hb.2.2.1
    · rw [List.mem_singleton] at hq
      subst q
      refine ⟨hs.2 _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
      have hb := chartPivot_bounds i d z ⟨hord, hpivOrder, hcoords, hp0, hp1,
        hpl, hpt, ht0, ht1, hthi⟩
      apply Subtype.coe_le_coe.mp
      rw [hchart]
      rw [chartPivot_coe i d z ⟨hord, hpivOrder, hcoords, hp0, hp1,
        hpl, hpt, ht0, ht1, hthi⟩]
      exact hb.2.2.1
  · have hb := chartPivot_bounds i d z ⟨hord, hpivOrder, hcoords, hp0, hp1,
      hpl, hpt, ht0, ht1, hthi⟩
    apply Subtype.coe_le_coe.mp
    rw [hchart]
    rw [chartPivot_coe i d z ⟨hord, hpivOrder, hcoords, hp0, hp1,
      hpl, hpt, ht0, ht1, hthi⟩]
    exact hb.2.2.2
  · rw [level_mem_Ioo]
    exact ⟨by exact_mod_cast ht0, by exact_mod_cast ht1⟩
  · exact_mod_cast hthi

private lemma moving_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) : MeasurableSet (moving d) := by
  have hx := measurable_snd.comp d.mx
  have hsplit : moving d = {z | (d.x z).2 < d.t z} ∪ {z | d.t z < (d.x z).2} := by
    ext z
    simp only [moving, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      exact lt_or_gt_of_ne h
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
  rw [hsplit]
  exact (measurableSet_lt hx d.mt).union (measurableSet_lt d.mt hx)

private lemma chartOK_ae {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) :
    ∀ᵐ z ∂(d.χ.restrict (moving d)), chartOK d z := by
  have hwin : ∀ᵐ z ∂d.χ, shortFreshWindow (d.x z) (d.t z) (d.lo z) (d.hi z) :=
    d.good.mono fun z hz => hz.1
  filter_upwards [ae_restrict_of_ae hwin, ae_restrict_mem (moving_measurable d)]
    with z hw hm
  exact chartOK_of_window_moving d z hw hm

private def maskedTest {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) : test o :=
  fun y => if testsOK d z then d.G z y else 0

private lemma maskedTest_measurable {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z)
    (y : JointName o.h → QuantitativePaper.Configuration r.D.N)
    : Measurable (fun z => maskedTest d z y) := by
  exact Measurable.ite (testsOK_measurable d) (d.mG y) measurable_const

private lemma maskedTest_ignores {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) :
    IgnoresMovingPair (D := r.D) (maskedTest d z) (none,false) (none,true) := by
  unfold IgnoresMovingPair
  intro a b hab
  by_cases hv : testsOK d z
  · simpa [maskedTest, hv] using hv.1 a b hab
  · simp [maskedTest, hv]

private lemma maskedTest_bounded {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z)
    (y : JointName o.h → QuantitativePaper.Configuration r.D.N) :
    |maskedTest d z y| ≤ o.C := by
  by_cases hv : testsOK d z
  · simpa [maskedTest, hv] using hv.2 y
  · simp [maskedTest, hv, o.nonneg]

private lemma maskedTest_eq_ae {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) :
    ∀ᵐ z ∂(d.χ.restrict (moving d)), ∀ y, maskedTest d z y = d.G z y := by
  have hgood : ∀ᵐ z ∂d.χ, testsOK d z :=
    d.good.mono fun z hz => ⟨hz.2.1, hz.2.2⟩
  filter_upwards [ae_restrict_of_ae hgood] with z hz y
  simp [maskedTest, hz]

private lemma real_restrict_mono {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (hμ : IsFiniteMeasure μ) (s t : Set Z) : (μ.restrict s).real t ≤ μ.real t := by
  rw [measureReal_def, measureReal_def]
  have htop : μ t < ⊤ := (measure_mono (subset_univ t)).trans_lt hμ.measure_univ_lt_top
  exact ENNReal.toReal_mono htop.ne (Measure.restrict_le_self t)

private lemma restrict_finite {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (hμ : IsFiniteMeasure μ) (s : Set Z) : IsFiniteMeasure (μ.restrict s) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (subset_univ s)).trans_lt hμ.measure_univ_lt_top

private def approxFamily {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (i : ℕ) (d : Family o Z) : Family o Z where
  χ := d.χ.restrict (moving d)
  fin := restrict_finite d.χ d.fin (moving d)
  x := chartTimes i d
  t := d.t
  lo := d.lo
  hi := d.hi
  G := maskedTest d
  e := d.e
  he := d.he
  mx := chartTimes_measurable i d
  mt := d.mt
  ml := d.ml
  mh := d.mh
  mG := fun y => maskedTest_measurable d y
  good := by
    filter_upwards [chartOK_ae d] with z hz
    exact ⟨chartTimes_window i d z hz, maskedTest_ignores d z,
      maskedTest_bounded d z⟩
  occ := by
    intro q
    exact (real_restrict_mono d.fin (moving d)
      {z | q ∈ Icc (d.lo z) (d.hi z)}).trans (d.occ q)

private lemma chartWeight_tendsto : Tendsto chartWeight atTop (𝓝 0) := by
  unfold chartWeight
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma blendR_tendsto (a c : ℝ) : Tendsto (fun i => blendR i a c) atTop (𝓝 a) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub chartWeight_tendsto).mul
    (tendsto_const_nhds (x := a))).add (chartWeight_tendsto.mul (tendsto_const_nhds (x := c)))
  simpa [blendR] using h

private lemma level_tendsto (q : Paper.Overlap) (c : ℝ) :
    Tendsto (fun i => toLevel (blendR i (q:ℝ) c)) atTop (𝓝 q) := by
  have h := (toLevel_cont.tendsto _).comp (blendR_tendsto (q:ℝ) c)
  have hq : toLevel (q:ℝ) = q := Subtype.ext (coe_toLevel_of_mem q.2)
  rw [hq] at h
  exact h

private lemma chartFst_tendsto {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) (hok : chartOK d z) :
    Tendsto (fun i => (chartTimes i d z).1) atTop (𝓝 (d.x z).1) := by
  apply tendsto_pi_nhds.2
  intro j
  simp only [chartTimes, hok, ite_true]
  exact level_tendsto ((d.x z).1 j) _

private lemma chart_tendsto {β : ℝ} {r : Row β} {o : Order r} {Z : Type}
    [MeasurableSpace Z] (d : Family o Z) (z : Z) (hok : chartOK d z) :
    Tendsto (fun i => chartTimes i d z) atTop (𝓝 (d.x z)) := by
  have h2 : Tendsto (fun i => (chartTimes i d z).2) atTop (𝓝 (d.x z).2) := by
    simp only [chartTimes, hok, ite_true]
    exact level_tendsto ((d.x z).2) _
  exact (chartFst_tendsto d z hok).prodMk_nhds h2

end

public theorem PrimitiveApproximation : SKSharp.Primitive.ApproximationStatement := by
  intro β r o Z _ d
  refine ⟨fun i => approxFamily i d, fun i => ⟨⟨ae_of_all _ (chartTimes_strict i d),
    fun z => ⟨maskedTest_ignores d z, maskedTest_bounded d z⟩⟩, rfl, rfl⟩, ?_⟩
  filter_upwards [chartOK_ae d, maskedTest_eq_ae d] with z hok hG
  refine ⟨fun i => funext hG, chart_tendsto d z hok, ?_⟩
  show Tendsto (fun i => ((chartTimes i d z).1, d.t z)) atTop (𝓝 ((d.x z).1, d.t z))
  exact (chartFst_tendsto d z hok).prodMk_nhds tendsto_const_nhds

end SKSharp.Short.Proofs
