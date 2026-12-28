module
public import SKUpper.Route.TaggedFourSpin
public import SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Marked.GenealogyCharges
import SKUpper.Marked.GenealogyRanks
import SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.SubdivisionAncestry
import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open private charge_add_incoming atom_add_open from SKUpper.Marked.GenealogyCharges
open private ancestor_eq_of_level_eq ancestryLevel_le from SKUpper.Assemblies.III.TaggedEarlierV3

set_option maxHeartbeats 600000 in

private theorem signedAddress_telescope {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : TreeAddress v → ℝ) (hF : Integrable F (addressMeasure D T)) :
    (∑ j : Fin k, F (T.terminal j, 1)) -
        (∫ a, F a ∂addressMeasure D T) =
      D.s * F (0, 0) +
        (∑ i : Fin (v + 1), if i = 0 then 0 else
          cdf D (T.level (T.parent i)) *
            (F (i, T.level i) - F (T.parent i, T.level (T.parent i)))) +
        ∑ i : Fin (v + 1), ∫ t in Ioo (T.level (T.parent i)) (T.level i),
          F (i, T.level i) - F (i, t) ∂freeMeasure D := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  let E (i : Fin (v + 1)) : Set Level := Ioo (T.level (T.parent i)) (T.level i)
  let f (i : Fin (v + 1)) := F (i, T.level i)
  let V (i : Fin (v + 1)) : Measure (TreeAddress v) :=
    ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i, T.level i)
  let M (i : Fin (v + 1)) : Measure (TreeAddress v) :=
    (ν.restrict (E i)).map (fun t => (i, t))
  have hsum : Integrable F (∑ i, (V i + M i)) := hF
  have hpart (i : Fin (v + 1)) : Integrable F (V i + M i) :=
    integrable_finsetSum_measure.mp hsum i (Finset.mem_univ i)
  have hV (i : Fin (v + 1)) : (∫ a, F a ∂V i) = vertexCharge D T i * f i := by
    dsimp only [V]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (vertexCharge_nonneg D T i),
      integral_dirac, smul_eq_mul]
  have hparts (i : Fin (v + 1)) : Integrable F (V i) ∧ Integrable F (M i) :=
    integrable_add_measure.mp (hpart i)
  have hi (i : Fin (v + 1)) : IntegrableOn (fun t => F (i, t)) (E i) ν :=
    (hparts i).2.comp_measurable (measurable_const.prodMk measurable_id)
  have hM (i : Fin (v + 1)) : (∫ a, F a ∂M i) = ∫ t in E i, F (i, t) ∂ν :=
    integral_map (measurable_const.prodMk measurable_id).aemeasurable
      (hparts i).2.aestronglyMeasurable
  have hIntegral : (∫ a, F a ∂addressMeasure D T) =
      ∑ i, (vertexCharge D T i * f i + ∫ t in E i, F (i, t) ∂ν) := by
    change (∫ a, F a ∂(∑ i, (V i + M i))) = _
    rw [integral_finsetSum_measure (fun i _ => hpart i)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_add_measure (hparts i).1 (hparts i).2, hV, hM]
  have hterm : (∑ j : Fin k, (cdf D (T.level (T.terminal j))) * f (T.terminal j)) =
      ∑ j : Fin k, F (T.terminal j, 1) := by
    simp [f, T.ends, cdf, Paper.parisiCDF_eq_one_of_one_le]
  have hcount := sum_outgoingCount_weight T (fun i => cdf D (T.level i) * f i)
  rw [hterm] at hcount
  let entry (i : Fin (v + 1)) := if i = 0 then D.s else cdf D (T.level (T.parent i))
  let gain (i : Fin (v + 1)) := if i = 0 then 0 else cdf D (T.level (T.parent i)) * f (T.parent i)
  have hcharge (i : Fin (v + 1)) :
      (outgoingCount T i : ℝ) * (cdf D (T.level i) * f i) -
          (vertexCharge D T i * f i + ∫ t in E i, F (i, t) ∂ν) =
        entry i * f i + ∫ t in E i, f i - F (i, t) ∂ν := by
    rw [integral_sub (integrable_const _).integrableOn (hi i),
      setIntegral_const, smul_eq_mul]
    change _ = entry i * f i + (ν.real (E i) * f i - _)
    have hh := charge_add_incoming D T i
    change vertexCharge D T i + ν.real (E i) =
      (outgoingCount T i : ℝ) * cdf D (T.level i) - entry i at hh
    linear_combination -f i * hh
  have hentry :
      (∑ i, (entry i * f i - gain i)) =
        D.s * f 0 + ∑ i : Fin (v + 1), if i = 0 then 0 else
          cdf D (T.level (T.parent i)) * (f i - f (T.parent i)) := by
    calc
      _ = ∑ i : Fin (v + 1), ((if i = 0 then D.s * f 0 else 0) +
          (if i = 0 then 0 else cdf D (T.level (T.parent i)) * (f i - f (T.parent i)))) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = 0 <;> simp [h, entry, gain, mul_sub]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hold : (∑ j : Fin k, F (T.terminal j, 1)) =
      (∑ i, (outgoingCount T i : ℝ) * (cdf D (T.level i) * f i)) - ∑ i, gain i := by
    change _ = _ - (∑ i, if i = 0 then 0 else
      cdf D (T.level (T.parent i)) * f (T.parent i))
    linarith only [hcount]
  rw [hIntegral, hold, sub_right_comm, ← Finset.sum_sub_distrib]
  simp_rw [hcharge, Finset.sum_add_distrib]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, hentry]
  simp [f, T.rootLevel, E, ν]

theorem taggedChildAddressDifference {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v + 1)) (hne : child ≠ 0) :
    let F := fun a : TreeAddress v => if onAncestry T child a.1 then (1 : ℝ) else 0
    (∑ j : Fin k, F (T.terminal j, 1)) -
      (∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T) =
      cdf D (T.level (T.parent child)) := by
  intro F
  let _ := Marked.finite_addressRankMeasure D T
  let _ : IsFiniteMeasure (addressMeasure D T) := by
    rw [← addressRankMeasure_map D T]
    exact Measure.isFiniteMeasure_map _ _
  have hset : MeasurableSet {a : TreeAddress v | onAncestry T child a.1} :=
    measurable_fst (Set.to_countable {i : Fin (v + 1) | onAncestry T child i}).measurableSet
  have hi : Integrable F (addressMeasure D T) :=
    (integrable_const (1 : ℝ)).indicator hset
  have hmap := integral_map (μ := addressRankMeasure D T)
    (measurable_choiceAddress D T).aemeasurable (f := F)
    (by rw [addressRankMeasure_map]; exact hi.aestronglyMeasurable)
  rw [← hmap, addressRankMeasure_map, signedAddress_telescope D T F hi]
  have hroot : F (0, 0) = 0 := by
    have hn : ¬onAncestry T child 0 := by
      rintro ⟨n, _, h⟩
      exact hne (h.symm.trans (T.ascend_eq_root 0 n (by simp)))
    exact ite_eq_right hn
  have hstep (i : Fin (v + 1)) :
      (if i = 0 then 0 else cdf D (T.level (T.parent i)) *
        (F (i, T.level i) - F (T.parent i, T.level (T.parent i)))) =
      if i = child then cdf D (T.level (T.parent child)) else 0 := by
    by_cases he : i = child
    · subst i
      have hno : ¬onAncestry T child (T.parent child) := fun h =>
        (T.parentEarlier child hne).2.not_ge (ancestryLevel_le h)
      simp [F, hne, Subdivision.ancestry_refl, hno]
    · by_cases hzero : i = 0
      · simp [hzero, hne.symm]
      · have hiff : onAncestry T child i ↔ onAncestry T child (T.parent i) :=
          ⟨fun h => Subdivision.ancestry_parent_of_ne T h (Ne.symm he),
            fun h => Subdivision.ancestry_trans T h (Subdivision.ancestry_parent T i)⟩
        simp [F, he, hzero, hiff]
  have hdiff (i : Fin (v + 1)) (t : Level) : F (i, T.level i) - F (i, t) = 0 := sub_self _
  simp [hroot, hstep, hdiff]

private theorem meet_on_ancestor {v k : ℕ} (T : MarkedSkeleton v k) (j : Fin k)
    {i : Fin (v + 1)} (hi : onAncestry T i (T.terminal j)) (t : Level) :
    addressMeet T (i, t) (T.terminal j, 1) = t := by
  by_cases h : i = T.terminal j
  · simpa [addressMeet, h] using (show t ≤ (1 : Level) from t.property.2)
  · simp [addressMeet, h, hi]

private theorem meet_from_parent {v k : ℕ} (T : MarkedSkeleton v k) (j : Fin k)
    {i : Fin (v + 1)} (hi : ¬onAncestry T i (T.terminal j)) (hi0 : i ≠ 0) (t : Level) :
    addressMeet T (i, t) (T.terminal j, 1) =
      addressMeet T (T.parent i, T.level (T.parent i)) (T.terminal j, 1) := by
  let b := T.terminal j
  let p := T.parent i
  have hp : T.level p < 1 := (T.parentEarlier i hi0).2.trans_le (T.level i).property.2
  have hb : T.level b = 1 := T.ends j
  have hib : i ≠ b := fun e => hi (e ▸ Subdivision.ancestry_refl T i)
  have hpb : p ≠ b := fun e => hp.ne (e ▸ hb)
  have hbp : ¬onAncestry T b p := fun h => hp.not_ge (hb ▸ ancestryLevel_le h)
  have hbi : ¬onAncestry T b i :=
    fun h => hbp (Subdivision.ancestry_parent_of_ne T h hib.symm)
  let levels (x : Fin (v + 1)) : Set ℝ :=
    {r | ∃ a, onAncestry T a x ∧ onAncestry T a b ∧ r = (T.level a : ℝ)}
  have hlevels : levels i = levels p := by
    ext r
    constructor
    · rintro ⟨a, hai, hab, rfl⟩
      exact ⟨a, Subdivision.ancestry_parent_of_ne T hai (fun e => hi (e ▸ hab)), hab, rfl⟩
    · rintro ⟨a, hap, hab, rfl⟩
      exact ⟨a, Subdivision.ancestry_trans T hap (Subdivision.ancestry_parent T i), hab, rfl⟩
  change addressMeet T (i, t) (b, 1) = addressMeet T (p, T.level p) (b, 1)
  have hib' : ¬onAncestry T i b := hi
  unfold addressMeet
  simp only [hib, hib', hbi, hpb, hbp, ite_false]
  change projIcc 0 1 _ (sSup (levels i)) =
    if onAncestry T p b then T.level p else projIcc 0 1 _ (sSup (levels p))
  rw [hlevels]
  split
  · rename_i ha
    have hmem : (T.level p : ℝ) ∈ levels p := ⟨p, Subdivision.ancestry_refl T p, ha, rfl⟩
    have hupper : ∀ r ∈ levels p, r ≤ (T.level p : ℝ) := by
      rintro _ ⟨a, hap, hab, rfl⟩
      exact ancestryLevel_le hap
    rw [le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem),
      projIcc_of_mem _ (T.level p).property]
  · rfl

private def spine {v k : ℕ} (T : MarkedSkeleton v k) (head tip : Fin (v + 1)) :
    Finset (Fin (v + 1)) :=
  Finset.univ.filter (fun i => onAncestry T head i ∧ onAncestry T i tip)

private theorem spine_erase {v k : ℕ} (T : MarkedSkeleton v k) {head tip : Fin (v + 1)}
    (hn : tip ≠ head) :
    (spine T head tip).erase tip = spine T head (T.parent tip) := by
  by_cases ht0 : tip = 0
  · subst tip
    have hEmpty : spine T head 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      obtain ⟨n, _, he⟩ := Subdivision.ancestry_trans T h.1 h.2
      exact hn ((T.ascend_eq_root 0 n (by simp)).symm.trans he)
    simp [T.rootParent, hEmpty]
  ext i
  simp only [spine, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hit, hhi, hti⟩
    exact ⟨hhi, Subdivision.ancestry_parent_of_ne T hti hit⟩
  · rintro ⟨hhi, hip⟩
    have hit : i ≠ tip := fun e =>
      (T.parentEarlier tip ht0).2.not_ge (ancestryLevel_le (e ▸ hip))
    exact ⟨hit, hhi, Subdivision.ancestry_trans T hip (Subdivision.ancestry_parent T tip)⟩

private theorem spine_telescope {v k : ℕ} (T : MarkedSkeleton v k)
    (head : Fin (v + 1)) (hhead : head ≠ 0)
    (g : Fin (v + 1) → ℝ) (f : Level → ℝ) (ν : Measure Level)
    (hf : Integrable f ν) {tip : Fin (v + 1)} (htip : onAncestry T head tip) :
    (∑ i ∈ spine T head tip, (g i - (if i = head then 0 else g (T.parent i)) -
        ∫ t in Ioc (T.level (T.parent i)) (T.level i), f t ∂ν)) =
      g tip - ∫ t in Ioc (T.level (T.parent head)) (T.level tip), f t ∂ν := by
  let value (i : Fin (v + 1)) := g i - (if i = head then 0 else g (T.parent i)) -
    ∫ t in Ioc (T.level (T.parent i)) (T.level i), f t ∂ν
  let p := T.level (T.parent head)
  change ∑ i ∈ spine T head tip, value i = g tip - ∫ t in Ioc p (T.level tip), f t ∂ν
  have run (n : ℕ) :
      ∀ tip : Fin (v + 1), tip.val = n → onAncestry T head tip →
        ∑ i ∈ spine T head tip, value i = g tip - ∫ t in Ioc p (T.level tip), f t ∂ν := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj ha
      have hm : j ∈ spine T head j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, Subdivision.ancestry_refl T j⟩
      by_cases he : j = head
      · subst j
        have hs : spine T head head = {head} := by
          ext i
          simp only [spine, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun ⟨h, hi⟩ => ancestor_eq_of_level_eq hi (Subdivision.ancestry_refl T head)
              (le_antisymm (ancestryLevel_le hi) (ancestryLevel_le h))
          · rintro rfl
            exact ⟨Subdivision.ancestry_refl T _, Subdivision.ancestry_refl T _⟩
        simp [hs, value, p]
      · have hj0 : j ≠ 0 := by
          rintro rfl
          have hle := ancestryLevel_le ha
          rw [T.rootLevel] at hle
          have hh := (T.parentEarlier head hhead).2
          have hz : (0 : Level) ≤ T.level (T.parent head) := (T.level (T.parent head)).property.1
          exact hh.not_ge (hle.trans hz)
        have hprev : onAncestry T head (T.parent j) :=
          Subdivision.ancestry_parent_of_ne T ha (Ne.symm he)
        have hpar := T.parentEarlier j hj0
        have hlt : (T.parent j).val < n := by
          rw [← hj]
          exact hpar.1
        rw [← Finset.sum_erase_add _ _ hm, spine_erase T he, ih _ hlt _ rfl hprev]
        have hp : p ≤ T.level (T.parent j) :=
          (T.parentEarlier head hhead).2.le.trans (ancestryLevel_le hprev)
        have hI :
            (∫ t in Ioc p (T.level (T.parent j)), f t ∂ν) +
              (∫ t in Ioc (T.level (T.parent j)) (T.level j), f t ∂ν) =
            ∫ t in Ioc p (T.level j), f t ∂ν := by
          rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            hf.integrableOn hf.integrableOn, Set.Ioc_union_Ioc_eq_Ioc hp hpar.2.le]
        dsimp only [value]
        rw [ite_eq_right he, ← hI]
        ring
  exact run tip.val tip rfl htip

set_option maxHeartbeats 800000 in

theorem taggedRetainedChildAddressDifference {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v + 1)) (hchild : child ≠ 0) (j : Fin k)
    (hj : onAncestry T child (T.terminal j))
    (f : Level → ℝ) (hf : Integrable f (freeMeasure D)) :
    let F := fun a : TreeAddress v => if onAncestry T child a.1 then
      f (addressMeet T a (T.terminal j, 1)) else 0
    Integrable F (addressMeasure D T) →
      (∑ i : Fin k, F (T.terminal i, 1)) -
        (∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T) =
        f 1 - ∫ t in Ioi (T.level (T.parent child)), f t ∂freeMeasure D := by
  intro F hi
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  have hmap := integral_map (μ := addressRankMeasure D T)
    (measurable_choiceAddress D T).aemeasurable (f := F)
    (by rw [addressRankMeasure_map]; exact hi.aestronglyMeasurable)
  rw [← hmap, addressRankMeasure_map, signedAddress_telescope D T F hi]
  have hroot : ¬onAncestry T child 0 := by
    rintro ⟨n, _, e⟩
    exact hchild (e.symm.trans (T.ascend_eq_root 0 n (by simp)))
  rw [show F (0, 0) = 0 from ite_eq_right hroot, mul_zero, zero_add, ← Finset.sum_add_distrib]
  let g := fun i : Fin (v + 1) => cdf D (T.level i) * f (T.level i)
  have hsum := spine_telescope T child hchild g f ν hf hj
  have ht : Ioc (T.level (T.parent child)) (T.level (T.terminal j)) =
      Ioi (T.level (T.parent child)) := by
    rw [T.ends]
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, t.property.2⟩⟩
  have hg : g (T.terminal j) = f 1 := by
    simp [g, T.ends, cdf, Paper.parisiCDF_eq_one_of_one_le]
  rw [ht, hg] at hsum
  rw [← hsum, spine, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  let a := T.level (T.parent i)
  let b := T.level i
  by_cases h : onAncestry T child i
  · have hi0 : i ≠ 0 := fun e => hroot (e ▸ h)
    by_cases hm : onAncestry T i (T.terminal j)
    · simp only [h, hm, and_self, ite_true, hi0, ite_false]
      have hF (t : Level) : F (i, t) = f t := by
        simp [F, h, meet_on_ancestor T j hm t]
      have hP : cdf D a * F (T.parent i, a) =
          (if i = child then 0 else cdf D a * f a) := by
        by_cases he : i = child
        · subst i
          have hn : ¬onAncestry T child (T.parent child) := fun hc =>
            (T.parentEarlier child hchild).2.not_ge (ancestryLevel_le hc)
          simp [F, hn]
        · have hw := Subdivision.ancestry_parent_of_ne T h (Ne.symm he)
          have hmp := Subdivision.ancestry_trans T (Subdivision.ancestry_parent T i) hm
          simp [F, hw, he, meet_on_ancestor T j hmp a]
      have hab : a < b := (T.parentEarlier i hi0).2
      have hcut : (∫ t in Ioc a b, f t ∂ν) =
          (∫ t in Ioo a b, f t ∂ν) + ν.real {b} * f b := by
        rw [← Set.Ioo_union_right hab, setIntegral_union (by simp [disjoint_singleton_right])
          (measurableSet_singleton b) hf.integrableOn hf.integrableOn,
          integral_singleton, smul_eq_mul]
      have hmasses := atom_add_open D a b hab
      change cdf D a * (F (i, b) - F (T.parent i, a)) +
        (∫ t in Ioo a b, (F (i, b) - F (i, t)) ∂ν) =
        cdf D b * f b - (if i = child then 0 else cdf D a * f a) -
          (∫ t in Ioc a b, f t ∂ν)
      simp_rw [hF]
      rw [mul_sub, hP, integral_sub (integrable_const _).integrableOn hf.integrableOn,
        setIntegral_const, smul_eq_mul, hcut]
      linear_combination f b * hmasses
    · have he : i ≠ child := fun e => hm (e.symm ▸ hj)
      have hw := Subdivision.ancestry_parent_of_ne T h (Ne.symm he)
      have hF (t : Level) : F (i, t) = F (T.parent i, a) := by
        simp [F, h, hw, meet_from_parent T j hm hi0 t, a]
      simp [hi0, hm, hF, a]
  · have hnot : ¬onAncestry T child (T.parent i) :=
      fun hp => h (Subdivision.ancestry_trans T hp (Subdivision.ancestry_parent T i))
    simp [F, h, hnot]

def taggedChildPairSum {ι : Type} [DecidableEq ι] (children : Finset ι)
    (e left right : ι → ℝ) : ℝ :=
  ∑ i ∈ children, ∑ j ∈ children.erase i,
    left i * right j * ∏ k ∈ (children.erase i).erase j, e k

private theorem childPairSum_symm {ι : Type} [DecidableEq ι] (children : Finset ι)
    (e left right : ι → ℝ) :
    taggedChildPairSum children e left right = taggedChildPairSum children e right left := by
  have erase_filter (i : ι) : children.erase i = children.filter (fun j => j ≠ i) := by
    ext j
    simp [and_comm]
  unfold taggedChildPairSum
  simp_rw [erase_filter _, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · have hji : j ≠ i := Ne.symm h
    have hswap : (children.erase i).erase j = (children.erase j).erase i := by
      ext k
      simp only [Finset.mem_erase]
      exact and_left_comm
    simp only [h, hji, ne_eq, not_false_eq_true, ite_true]
    rw [← erase_filter i, ← erase_filter j, hswap]
    ring

private theorem childPairSum_with_base {ι : Type} [DecidableEq ι] (children : Finset ι)
    (e f : ι → ℝ) :
    taggedChildPairSum children e f e =
      ((children.card : ℝ) - 1) * ∑ i ∈ children, f i * ∏ k ∈ children.erase i, e k := by
  unfold taggedChildPairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : (children.erase i).card + 1 = children.card := by
    rw [Finset.card_erase_of_mem hi]
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hc' : ((children.erase i).card : ℝ) = (children.card : ℝ) - 1 := by
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast hc
  calc
    _ = ∑ j ∈ children.erase i, f i * ∏ k ∈ children.erase i, e k := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_assoc, Finset.mul_prod_erase _ _ hj]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, hc']

private theorem childPairSum_shift {ι : Type} [DecidableEq ι] (children : Finset ι)
    (e f : ι → ℝ) (c m : ℝ) :
    let v := ((children.card : ℝ) - 1) * c
    taggedChildPairSum children e f f -
        2 * v * m * (∑ i ∈ children, f i * ∏ k ∈ children.erase i, e k) +
        (v ^ 2 + c * v) * m ^ 2 * (∏ i ∈ children, e i) =
      taggedChildPairSum children e (fun i => f i - c * m * e i) (fun i => f i - c * m * e i) := by
  dsimp only
  let x := c * m
  have hee : taggedChildPairSum children e e e =
      ((children.card : ℝ) - 1) * (children.card : ℝ) * ∏ k ∈ children, e k := by
    rw [childPairSum_with_base]
    have hf : (∑ i ∈ children, e i * ∏ k ∈ children.erase i, e k) =
        (children.card : ℝ) * ∏ k ∈ children, e k := by
      calc
        _ = ∑ i ∈ children, (∏ k ∈ children, e k) :=
          Finset.sum_congr rfl fun i hi => Finset.mul_prod_erase _ _ hi
        _ = _ := by simp [nsmul_eq_mul]
    rw [hf, mul_assoc]
  have hdist :
      taggedChildPairSum children e (fun i => f i - x * e i) (fun i => f i - x * e i) =
        taggedChildPairSum children e f f - x * taggedChildPairSum children e f e -
          x * taggedChildPairSum children e e f + x ^ 2 * taggedChildPairSum children e e e := by
    unfold taggedChildPairSum
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change _ = taggedChildPairSum children e (fun i => f i - x * e i) (fun i => f i - x * e i)
  rw [hdist, childPairSum_symm children e e f, childPairSum_with_base, hee]
  dsimp [x]
  ring

theorem taggedRetainedChildRankWithReuse {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (hchild : child ≠ 0) (j : Fin k)
    (hj : onAncestry T child (T.terminal j))
    (f : Level → ℝ) (hf : Integrable f (freeMeasure D)) :
    let F := fun a : TreeAddress v => if onAncestry T child a.1 then
      f (addressMeet T a (T.terminal j,1)) else 0
    Integrable F (addressMeasure D T) →
      (∑ i : Fin k, if i = j then 1 else F (T.terminal i,1)) -
        (∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T) =
        1 - ∫ t in Ioi (T.level (T.parent child)), f t ∂freeMeasure D := by
  intro F hF
  have hAt : F (T.terminal j,1) = f 1 := by
    dsimp only [F]
    rw [ite_eq_left hj, meet_on_ancestor T j (Subdivision.ancestry_refl T _) 1]
  have hReplace (i : Fin k) :
      (if i = j then 1 else F (T.terminal i,1)) =
        F (T.terminal i,1) + (if i = j then 1 - f 1 else 0) := by
    by_cases h : i = j
    · subst i
      simp only [ite_true, hAt]
      ring
    · simp only [h, ite_false, add_zero]
  simp_rw [hReplace, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := taggedRetainedChildAddressDifference D T child hchild j hj f hf hF
  linarith only [h]

def taggedVertexChildren {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1)) : Finset (Fin (v+1)) :=
  Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = q)

theorem taggedWeightedVertexCentering {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (hInterior : T.level q < 1) (hAtom : (freeMeasure D) {T.level q} = 0)
    (e f : Fin (v+1) → ℝ) (m : ℝ) :
    let C := taggedVertexChildren T q
    let c := cdf D (T.level q)
    let charge := vertexCharge D T q
    taggedChildPairSum C e f f -
        2 * charge * m * (∑ i ∈ C, f i * ∏ k ∈ C.erase i, e k) +
        (charge ^ 2 + c * charge) * m ^ 2 * (∏ i ∈ C, e i) =
      taggedChildPairSum C e (fun i => f i - c * m * e i) (fun i => f i - c * m * e i) := by
  let C := taggedVertexChildren T q
  let c := cdf D (T.level q)
  have hTerminal : Finset.univ.filter (fun i : Fin k => T.terminal i = q) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    exact hInterior.ne (hi ▸ T.ends i)
  have hDegree : outgoingCount T q = C.card := by
    simp [outgoingCount, hTerminal, C, taggedVertexChildren]
  have hCharge : vertexCharge D T q = ((C.card : ℝ) - 1) * c := by
    rw [vertexCharge, hDegree]
    simp [Measure.real, hAtom, c]
  dsimp only
  rw [hCharge]
  exact childPairSum_shift C e f c m

theorem taggedCenteredChildren_one {ι : Type} [DecidableEq ι] (C : Finset ι) (e d : ι → ℝ)
    (a : ι) (hZero : ∀ i ∈ C, i ≠ a → d i = 0) :
    taggedChildPairSum C e d d = 0 := by
  unfold taggedChildPairSum
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hia : i = a
  · have hja : j ≠ a := (Finset.mem_erase.mp hj).1.trans_eq hia
    rw [hZero j (Finset.mem_of_mem_erase hj) hja, mul_zero, zero_mul]
  · rw [hZero i hi hia, zero_mul, zero_mul]

theorem taggedCenteredChildren_two {ι : Type} [DecidableEq ι] (C : Finset ι) (e d : ι → ℝ)
    {a b : ι} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (hZero : ∀ i ∈ C, i ≠ a → i ≠ b → d i = 0) :
    taggedChildPairSum C e d d =
      2 * (d a * d b * ∏ k ∈ (C.erase a).erase b, e k) := by
  let term (i j : ι) := d i * d j * ∏ k ∈ (C.erase i).erase j, e k
  have hsub : ({a,b} : Finset ι) ⊆ C := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  have hOuter :
      (∑ i ∈ C, ∑ j ∈ C.erase i, term i j) =
        ∑ i ∈ ({a,b} : Finset ι), ∑ j ∈ C.erase i, term i j := by
    symm
    apply Finset.sum_subset hsub
    intro i hi hn
    have h : i ≠ a ∧ i ≠ b := by simpa using hn
    apply Finset.sum_eq_zero
    intro j _
    simp [term, hZero i hi h.1 h.2]
  have hAtA : (∑ j ∈ C.erase a, term a j) = term a b := by
    apply Finset.sum_eq_single_of_mem b (Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩)
    intro i hi hin
    simp [term, hZero i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1 hin]
  have hAtB : (∑ j ∈ C.erase b, term b j) = term b a := by
    apply Finset.sum_eq_single_of_mem a (Finset.mem_erase.mpr ⟨hab,ha⟩)
    intro i hi hin
    simp [term, hZero i (Finset.mem_of_mem_erase hi) hin (Finset.mem_erase.mp hi).1]
  have herase : (C.erase b).erase a = (C.erase a).erase b := by
    ext i
    simp only [Finset.mem_erase]
    exact and_left_comm
  change (∑ i ∈ C, ∑ j ∈ C.erase i, term i j) = 2 * term a b
  rw [hOuter, Finset.sum_insert (by simpa using hab), Finset.sum_singleton, hAtA, hAtB]
  simp only [term, herase]
  ring

end SKUpper.Route
