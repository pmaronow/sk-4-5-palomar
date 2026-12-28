module
public import SKUpper.Route.TaggedMixedChildOccupiedReceiver
public import SKUpper.Route.TaggedMixedChildOccupied
public import SKUpper.Route.TaggedMixedChildChildRows
public import SKUpper.Route.TaggedMixedChildJointPrefix
public import SKUpper.Route.TaggedMixedChildRankSections
public import SKUpper.MarkedAdapters.RankedRecordFubiniV5
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildOccupied
import all SKUpper.Route.TaggedMixedChildGrouping
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Route.TaggedMixedChildChildRows
import all SKUpper.Route.TaggedMixedChildCenterNative
import all SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set FourPapersCommon QuantitativePaper ProbabilityTheory
open scoped Classical BigOperators

open private taggedMixedChildMeetValue_bound from SKUpper.Route.TaggedMixedChildNative
open private children child_spec child_unique from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private responseScalarRow_admissible varianceMap_order from SKUpper.Assemblies.III.TaggedDisconnectedV3

noncomputable section

namespace SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.Aux

def cutF (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1)) (i : Fin k)
    (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (a : TreeAddress v) : ℝ :=
  if onAncestry T c a.1 then
    SKUpper.Route.taggedMixedChildMeetValue D z.1 s z.2 (addressMeet T a (T.terminal i, 1)) else 0

def oldF (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1)) (i : Fin k)
    (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (l : Fin k) : ℝ :=
  if l = i then 1 else cutF D T c i s z (T.terminal l, 1)

def recTests (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (s : Level) (c d : Fin (v+1))
    (i j : Fin k) (z : Couplings 1 × (Fin 1 → ℝ)) : SKUpper.RankedSourceTests v k where
  oldPair l m := oldF D T c i s z l * oldF D T d j s z m
  oldFresh l a := (oldF D T c i s z l * cutF D T d j s z (choiceAddress D T a) +
    oldF D T d j s z l * cutF D T c i s z (choiceAddress D T a)) / 2
  separate a b := cutF D T c i s z (choiceAddress D T a) * cutF D T d j s z (choiceAddress D T b)
  same _ := 0
  branch _ _ := 0
  independent _ := 0

theorem abs_cutF_le {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : Fin (v+1)) (i : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (a : TreeAddress v) :
    |cutF D T c i s z a| ≤ 1 := by
  unfold cutF
  split_ifs
  · exact taggedMixedChildMeetValue_bound D hρ z.1 s z.2 _
  · simp

theorem abs_oldF_le {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : Fin (v+1)) (i : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (l : Fin k) :
    |oldF D T c i s z l| ≤ 1 := by
  unfold oldF
  split_ifs
  · simp
  · exact abs_cutF_le hρ T c i s z _

theorem measurable_cutF {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : Fin (v+1)) (i : Fin k) (s : Level) :
    Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × TreeAddress v => cutF D T c i s p.1 p.2) := by
  have hG : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × TreeAddress v =>
      SKUpper.Route.taggedMixedChildMeetValue D p.1.1 s p.1.2 (addressMeet T p.2 (T.terminal i, 1))) := by
    have h1 := SKUpper.Route.taggedMixedChildMeetValue_measurable_all (D := D) hρ s
    have h2 : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × TreeAddress v =>
        (p.1.1, p.1.2, addressMeet T p.2 (T.terminal i, 1))) := by
      refine (measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk ?_)
      exact (SKUpper.Marked.FiveScore.measurable_addressMeetV4 T).comp
        (measurable_snd.prodMk measurable_const)
    exact h1.comp h2
  have hS : MeasurableSet {p : (Couplings 1 × (Fin 1 → ℝ)) × TreeAddress v |
      onAncestry T c p.2.1} :=
    measurable_snd.fst (Set.toFinite {x : Fin (v+1) | onAncestry T c x}).measurableSet
  exact Measurable.ite hS hG measurable_const

theorem measurable_oldF {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : Fin (v+1)) (i : Fin k) (s : Level) (l : Fin k) :
    Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) => oldF D T c i s z l) := by
  unfold oldF
  by_cases h : l = i
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact (measurable_cutF hρ T c i s).comp (measurable_id.prodMk measurable_const)

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

noncomputable def endKernel {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Kernel (Couplings 1) (Fin 1 → ℝ) :=
  let R := SKUpper.responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  ⟨fun g => SKUpper.edgeEndpoint R g 0 (SKUpper.varianceMap D s) 0,
    (SKUpper.Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
      (measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))⟩

theorem varianceMap_nonneg {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    (0 : Level) ≤ SKUpper.varianceMap D s := by
  exact zero_le

theorem rowRoot_prob {D : Trial} (hρ : 0 < D.ρ) :
    IsProbabilityMeasure (SKUpper.rowRoot (SKUpper.responseScalarRow D)) :=
  (SKUpper.Marked.normalizedRowLawsV3.1 1 (SKUpper.responseScalarRow D)
    (responseScalarRow_admissible D hρ)).1

theorem endKernel_markov {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    IsMarkovKernel (endKernel hρ s) :=
  ⟨fun g => ((SKUpper.Marked.normalizedRowLawsV3.2.2 1 (SKUpper.responseScalarRow D)
    (responseScalarRow_admissible D hρ)).2 g 0 (SKUpper.varianceMap D s) 0
      (varianceMap_nonneg hρ s)).1⟩

noncomputable def jointKernel {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Kernel (Couplings 1) (Couplings 1 × (Fin 1 → ℝ)) :=
  Kernel.id ×ₖ endKernel hρ s

noncomputable def jointPrefix {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Measure (Couplings 1 × (Fin 1 → ℝ)) :=
  ((jointKernel hρ s).comp (Kernel.const Unit (SKUpper.rowRoot (SKUpper.responseScalarRow D)))) ()

theorem jointPrefix_prob {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    IsProbabilityMeasure (jointPrefix hρ s) := by
  haveI := rowRoot_prob (D := D) hρ
  haveI := endKernel_markov hρ s
  haveI : IsMarkovKernel (jointKernel hρ s) := by
    unfold jointKernel
    infer_instance
  unfold jointPrefix
  infer_instance

theorem integral_jointPrefix {D : Trial} (hρ : 0 < D.ρ) (s : Level)
    (f : Couplings 1 × (Fin 1 → ℝ) → ℝ) (hf : Measurable f)
    (hint : Integrable f (jointPrefix hρ s)) :
    ∫ z, f z ∂(jointPrefix hρ s) =
      ∫ g, ∫ x, f (g, x) ∂(SKUpper.edgeEndpoint (SKUpper.responseScalarRow D) g 0
        (SKUpper.varianceMap D s) 0) ∂SKUpper.rowRoot (SKUpper.responseScalarRow D) := by
  haveI := rowRoot_prob (D := D) hρ
  haveI := endKernel_markov hρ s
  have hstep : ∀ g : Couplings 1, ∫ y, f y ∂(jointKernel hρ s g) =
      ∫ x, f (g, x) ∂(endKernel hρ s g) := by
    intro g
    unfold jointKernel
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]
  unfold jointPrefix
  haveI : IsMarkovKernel (jointKernel hρ s) := by
    unfold jointKernel
    infer_instance
  have hint' : Integrable f (((jointKernel hρ s).comp
      (Kernel.const Unit (SKUpper.rowRoot (SKUpper.responseScalarRow D)))) ()) := hint
  rw [Kernel.integral_comp hint']
  simp_rw [hstep, Kernel.const_apply]
  rfl

theorem mem_children_of_tagged {v k : ℕ} (T : MarkedSkeleton v k) (q c : Fin (v+1))
    (hc : c ∈ SKUpper.Route.taggedVertexChildren T q) : c ∈ children T q :=
  (child_spec T).mpr (Finset.mem_filter.mp hc).2

theorem not_both_children {v k : ℕ} (T : MarkedSkeleton v k) (q c d : Fin (v+1))
    (hc : c ∈ SKUpper.Route.taggedVertexChildren T q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren T q)
    (hne : c ≠ d) (x : Fin (v+1)) : ¬ (onAncestry T c x ∧ onAncestry T d x) := by
  rintro ⟨h1, h2⟩
  exact hne (child_unique T (mem_children_of_tagged T q c hc) (mem_children_of_tagged T q d hd) h1 h2)

theorem oldF_eq_zero_of_not {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1))
    (i : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (l : Fin k)
    (hi : onAncestry T c (T.terminal i)) (hP : ¬ onAncestry T c (T.terminal l)) :
    oldF D T c i s z l = 0 := by
  have hli : l ≠ i := fun h => hP (by rw [h]; exact hi)
  simp [oldF, cutF, hli, hP]

theorem oldF_mul_eq_zero {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (c d : Fin (v+1))
    (i j : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (l : Fin k)
    (hi : onAncestry T c (T.terminal i)) (hj : onAncestry T d (T.terminal j))
    (hdisj : ¬ (onAncestry T c (T.terminal l) ∧ onAncestry T d (T.terminal l))) :
    oldF D T c i s z l * oldF D T d j s z l = 0 := by
  by_cases hP : onAncestry T c (T.terminal l)
  · have hQ : ¬ onAncestry T d (T.terminal l) := fun hQ => hdisj ⟨hP, hQ⟩
    rw [oldF_eq_zero_of_not T d j s z l hj hQ, mul_zero]
  · rw [oldF_eq_zero_of_not T c i s z l hi hP, zero_mul]

theorem oldF_eq_arm {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1))
    (i : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (l : Fin k)
    (hP : onAncestry T c (T.terminal l)) :
    oldF D T c i s z l = if i = l then 1 else
      SKUpper.Route.taggedMixedChildMeetValue D z.1 s z.2
        (addressMeet T (T.terminal i, 1) (T.terminal l, 1)) := by
  by_cases h : l = i
  · subst h
    simp [oldF]
  · have h' : i ≠ l := fun e => h e.symm
    simp [oldF, cutF, h, h', hP, SKUpper.Route.addressMeet_comm T (T.terminal l, 1) (T.terminal i, 1)]

theorem cutF_eq_arm {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1))
    (i : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (a : TreeAddress v)
    (hP : onAncestry T c a.1) :
    cutF D T c i s z a = SKUpper.Route.taggedMixedChildMeetValue D z.1 s z.2
      (addressMeet T (T.terminal i, 1) a) := by
  simp [cutF, hP, SKUpper.Route.addressMeet_comm T a (T.terminal i, 1)]

theorem oldF_eq_zero_of_not_right {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (c : Fin (v+1))
    (i : Fin k) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) (a : TreeAddress v)
    (hP : ¬ onAncestry T c a.1) : cutF D T c i s z a = 0 := by
  simp [cutF, hP]

theorem abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem abs_half_add_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |(a + b) / 2| ≤ 1 := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem jointPrefix_integrable_bdd {D : Trial} (hρ : 0 < D.ρ) (s : Level)
    (f : Couplings 1 × (Fin 1 → ℝ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Integrable f (jointPrefix hρ s) := by
  haveI := jointPrefix_prob hρ s
  exact integrable_of_bdd hf hC

theorem recTests_joint {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (s : Level) (c d : Fin (v+1)) (i j : Fin k) :
    SKUpper.Marked.IncidentSpatial.JointRankIntegrableV5 (jointPrefix hρ s) D T
      (recTests D T s c d i j) := by
  haveI := jointPrefix_prob hρ s
  haveI := SKUpper.Marked.finite_addressRankMeasure D T
  haveI := SKUpper.Marked.freeRanks_finite D
  have hChoice : Measurable (SKUpper.choiceAddress D T) :=
    SKUpper.measurable_choiceAddress D T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l m
    refine integrable_of_bdd ((measurable_oldF hρ T c i s l).mul
      (measurable_oldF hρ T d j s m)) (C := 1) ?_
    intro z
    exact abs_mul_le_one' (abs_oldF_le hρ T c i s z l) (abs_oldF_le hρ T d j s z m)
  · intro l
    have hA : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × AddressChoice v =>
        oldF D T c i s p.1 l) := (measurable_oldF hρ T c i s l).comp measurable_fst
    have hB : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × AddressChoice v =>
        cutF D T d j s p.1 (SKUpper.choiceAddress D T p.2)) :=
      (measurable_cutF hρ T d j s).comp (measurable_fst.prodMk (hChoice.comp measurable_snd))
    have hC : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × AddressChoice v =>
        oldF D T d j s p.1 l) := (measurable_oldF hρ T d j s l).comp measurable_fst
    have hD : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × AddressChoice v =>
        cutF D T c i s p.1 (SKUpper.choiceAddress D T p.2)) :=
      (measurable_cutF hρ T c i s).comp (measurable_fst.prodMk (hChoice.comp measurable_snd))
    refine integrable_of_bdd (C := 1) (((hA.mul hB).add (hC.mul hD)).div_const 2) ?_
    intro p
    have h1 := abs_mul_le_one' (abs_oldF_le hρ T c i s p.1 l)
      (abs_cutF_le hρ T d j s p.1 (SKUpper.choiceAddress D T p.2))
    have h2 := abs_mul_le_one' (abs_oldF_le hρ T d j s p.1 l)
      (abs_cutF_le hρ T c i s p.1 (SKUpper.choiceAddress D T p.2))
    show |(oldF D T c i s p.1 l * cutF D T d j s p.1 (SKUpper.choiceAddress D T p.2) +
      oldF D T d j s p.1 l * cutF D T c i s p.1 (SKUpper.choiceAddress D T p.2)) / 2| ≤ 1
    exact abs_half_add_le h1 h2
  · have hA : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × (AddressChoice v × AddressChoice v) =>
        cutF D T c i s p.1 (SKUpper.choiceAddress D T p.2.1)) :=
      (measurable_cutF hρ T c i s).comp (measurable_fst.prodMk (hChoice.comp measurable_snd.fst))
    have hB : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × (AddressChoice v × AddressChoice v) =>
        cutF D T d j s p.1 (SKUpper.choiceAddress D T p.2.2)) :=
      (measurable_cutF hρ T d j s).comp (measurable_fst.prodMk (hChoice.comp measurable_snd.snd))
    refine integrable_of_bdd (C := 1) (hA.mul hB) ?_
    intro p
    show |cutF D T c i s p.1 (SKUpper.choiceAddress D T p.2.1) *
      cutF D T d j s p.1 (SKUpper.choiceAddress D T p.2.2)| ≤ 1
    exact abs_mul_le_one' (abs_cutF_le hρ T c i s p.1 _) (abs_cutF_le hρ T d j s p.1 _)
  · simp only [recTests, mul_zero]
    exact integrable_const 0
  · simp only [recTests, ite_self]
    exact integrable_const 0
  · simp only [recTests]
    exact integrable_const 0

theorem native_product_eq {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (s : Level) (c d : Fin (v+1)) (i j : Fin k) (z : Couplings 1 × (Fin 1 → ℝ))
    (hdiag : ∀ l, oldF D T c i s z l * oldF D T d j s z l = 0) :
    ((∑ l, oldF D T c i s z l) -
        ∫ b, cutF D T c i s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T) *
      ((∑ m, oldF D T d j s z m) -
        ∫ b, cutF D T d j s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T) =
    SKUpper.rankedSourceEvaluation D T (recTests D T s c d i j z) := by
  haveI := SKUpper.Marked.finite_addressRankMeasure D T
  have hChoice : Measurable (SKUpper.choiceAddress D T) :=
    SKUpper.measurable_choiceAddress D T
  have hLr : Integrable (fun b => cutF D T c i s z (SKUpper.choiceAddress D T b))
      (SKUpper.addressRankMeasure D T) :=
    integrable_of_bdd ((measurable_cutF hρ T c i s).comp (measurable_const.prodMk hChoice))
      (fun b => abs_cutF_le hρ T c i s z _)
  have hRr : Integrable (fun b => cutF D T d j s z (SKUpper.choiceAddress D T b))
      (SKUpper.addressRankMeasure D T) :=
    integrable_of_bdd ((measurable_cutF hρ T d j s).comp (measurable_const.prodMk hChoice))
      (fun b => abs_cutF_le hρ T d j s z _)
  have h1 : ∀ i' : Fin k,
      ∫ a, (oldF D T c i s z i' * cutF D T d j s z (SKUpper.choiceAddress D T a) +
        oldF D T d j s z i' * cutF D T c i s z (SKUpper.choiceAddress D T a)) / 2
          ∂SKUpper.addressRankMeasure D T =
      (oldF D T c i s z i' * ∫ a, cutF D T d j s z (SKUpper.choiceAddress D T a)
          ∂SKUpper.addressRankMeasure D T +
        oldF D T d j s z i' * ∫ a, cutF D T c i s z (SKUpper.choiceAddress D T a)
          ∂SKUpper.addressRankMeasure D T) / 2 := by
    intro i'
    rw [integral_div, integral_add (hRr.const_mul _) (hLr.const_mul _),
      integral_const_mul, integral_const_mul]
  have h2 : ∫ a, ∫ b, cutF D T c i s z (SKUpper.choiceAddress D T a) *
      cutF D T d j s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T
        ∂SKUpper.addressRankMeasure D T =
      (∫ a, cutF D T c i s z (SKUpper.choiceAddress D T a) ∂SKUpper.addressRankMeasure D T) *
        ∫ b, cutF D T d j s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T := by
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  have h3 : (∑ i' : Fin k, ∑ j' : Fin k,
      (if i' = j' then 0 else oldF D T c i s z i' * oldF D T d j s z j')) =
      (∑ i' : Fin k, oldF D T c i s z i') * (∑ j' : Fin k, oldF D T d j s z j') := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp [hdiag a]
    · simp [hab]
  have h4 : 2 * (∑ i' : Fin k, ∫ a, (oldF D T c i s z i' *
        cutF D T d j s z (SKUpper.choiceAddress D T a) +
      oldF D T d j s z i' * cutF D T c i s z (SKUpper.choiceAddress D T a)) / 2
          ∂SKUpper.addressRankMeasure D T) =
      ∑ i' : Fin k, (oldF D T c i s z i' * ∫ a, cutF D T d j s z (SKUpper.choiceAddress D T a)
          ∂SKUpper.addressRankMeasure D T +
        oldF D T d j s z i' * ∫ a, cutF D T c i s z (SKUpper.choiceAddress D T a)
          ∂SKUpper.addressRankMeasure D T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1 a]
    ring
  unfold SKUpper.rankedSourceEvaluation
  simp only [recTests, mul_zero, integral_zero, add_zero, zero_add]
  rw [h4, h2, h3, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

theorem integral_joint_bdd {D : Trial} (hρ : 0 < D.ρ) (s : Level)
    (f : Couplings 1 × (Fin 1 → ℝ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂(jointPrefix hρ s) =
      ∫ g, ∫ x, f (g, x) ∂(SKUpper.edgeEndpoint (SKUpper.responseScalarRow D) g 0
        (SKUpper.varianceMap D s) 0) ∂SKUpper.rowRoot (SKUpper.responseScalarRow D) :=
  integral_jointPrefix hρ s f hf (jointPrefix_integrable_bdd hρ s f hf hC)

theorem taggedRawFour_comm' {D : Trial} {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) :
    SKUpper.Route.taggedRawFour D B i j = SKUpper.Route.taggedRawFour D B j i := by
  unfold SKUpper.Route.taggedRawFour
  congr 1
  funext σ
  ring

theorem integral_oldPair_eq {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k)
    (q c d : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hc : c ∈ SKUpper.Route.taggedVertexChildren H.skeleton q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) (l m : Fin k) (h : l ≠ m) :
    ∫ z, (recTests D H.skeleton (H.skeleton.level q) c d i j z).oldPair l m
        ∂(jointPrefix hρ (H.skeleton.level q)) =
      SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.oldPair l m h) := by
  by_cases hP : onAncestry H.skeleton c (H.skeleton.terminal l)
  · by_cases hQ : onAncestry H.skeleton d (H.skeleton.terminal m)
    · have hrow := SKUpper.Route.taggedRawFour_oldPair_oneInEachArm hρ A hGeom i j q c d hs hc hd
        hne hi hj l m h (Or.inr hP) (Or.inr hQ)
      dsimp only at hrow
      have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldPair l m h) = SKUpper.Route.taggedRawFour D (A.oldPair l m h) i j := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP, hQ,
          WithinMove.apply]
      rw [hL, hrow]
      have hf : Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
          oldF D H.skeleton c i (H.skeleton.level q) z l *
            oldF D H.skeleton d j (H.skeleton.level q) z m) :=
        (measurable_oldF hρ H.skeleton c i _ l).mul (measurable_oldF hρ H.skeleton d j _ m)
      have hC : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          |oldF D H.skeleton c i (H.skeleton.level q) z l *
            oldF D H.skeleton d j (H.skeleton.level q) z m| ≤ 1 := fun z =>
        abs_mul_le_one' (abs_oldF_le hρ _ c i _ z l) (abs_oldF_le hρ _ d j _ z m)
      simp only [recTests]
      rw [integral_joint_bdd hρ _ _ hf hC]
      unfold SKUpper.Route.taggedArmMomentValue
      refine integral_congr_ae (Filter.Eventually.of_forall fun g =>
        integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      simp only [recTests]
      rw [oldF_eq_arm H.skeleton c i _ (g, x) l hP, oldF_eq_arm H.skeleton d j _ (g, x) m hQ]
    · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldPair l m h) = 0 := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hQ]
      rw [hL]
      have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          (recTests D H.skeleton (H.skeleton.level q) c d i j z).oldPair l m = 0 := by
        intro z
        simp only [recTests]
        rw [oldF_eq_zero_of_not H.skeleton d j _ z m hj hQ, mul_zero]
      simp [hz]
  · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.oldPair l m h) = 0 := by
      simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP]
    rw [hL]
    have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
        (recTests D H.skeleton (H.skeleton.level q) c d i j z).oldPair l m = 0 := by
      intro z
      simp only [recTests]
      rw [oldF_eq_zero_of_not H.skeleton c i _ z l hi hP, zero_mul]
    simp [hz]

theorem integral_oldFresh_left_eq {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k)
    (q c d : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hc : c ∈ SKUpper.Route.taggedVertexChildren H.skeleton q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) (l : Fin k)
    (a : AddressChoice H.vertices) (ha : SKUpper.legalChoice D H.skeleton a) :
    ∫ z, oldF D H.skeleton c i (H.skeleton.level q) z l *
        cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a)
        ∂(jointPrefix hρ (H.skeleton.level q)) =
      SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.oldFresh l a) := by
  by_cases hP : onAncestry H.skeleton c (H.skeleton.terminal l)
  · by_cases hQ : onAncestry H.skeleton d (SKUpper.choiceAddress D H.skeleton a).1
    · have hrow := SKUpper.Route.taggedRawFour_oldFresh_oneInEachArm hρ A hGeom i j q c d hs hc hd
        hne hi hj l a ha (Or.inr hP) (Or.inr hQ)
      dsimp only at hrow
      have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldFresh l a) = SKUpper.Route.taggedRawFour D (A.oldFresh l a) i j := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP, hQ,
          WithinMove.apply]
      rw [hL, hrow]
      have hf : Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
          oldF D H.skeleton c i (H.skeleton.level q) z l *
            cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a)) :=
        (measurable_oldF hρ H.skeleton c i _ l).mul
          ((measurable_cutF hρ H.skeleton d j _).comp
            (measurable_id.prodMk (measurable_const)))
      have hC : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          |oldF D H.skeleton c i (H.skeleton.level q) z l *
            cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a)|
              ≤ 1 := fun z =>
        abs_mul_le_one' (abs_oldF_le hρ _ c i _ z l)
          (abs_cutF_le hρ _ d j _ z _)
      rw [integral_joint_bdd hρ _ _ hf hC]
      unfold SKUpper.Route.taggedArmMomentValue
      refine integral_congr_ae (Filter.Eventually.of_forall fun g =>
        integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      dsimp only
      rw [oldF_eq_arm H.skeleton c i _ (g, x) l hP, cutF_eq_arm H.skeleton d j _ (g, x) _ hQ]
      simp
    · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldFresh l a) = 0 := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hQ]
      rw [hL]
      have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          oldF D H.skeleton c i (H.skeleton.level q) z l *
            cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) = 0 := by
        intro z
        rw [oldF_eq_zero_of_not_right H.skeleton d j _ z _ hQ, mul_zero]
      simp [hz]
  · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.oldFresh l a) = 0 := by
      simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP]
    rw [hL]
    have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
        oldF D H.skeleton c i (H.skeleton.level q) z l *
          cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) = 0 := by
      intro z
      rw [oldF_eq_zero_of_not H.skeleton c i _ z l hi hP, zero_mul]
    simp [hz]

theorem integral_oldFresh_right_eq {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k)
    (q c d : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hc : c ∈ SKUpper.Route.taggedVertexChildren H.skeleton q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) (m : Fin k)
    (a : AddressChoice H.vertices) (ha : SKUpper.legalChoice D H.skeleton a) :
    ∫ z, oldF D H.skeleton d j (H.skeleton.level q) z m *
        cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a)
        ∂(jointPrefix hρ (H.skeleton.level q)) =
      SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
        (WithinMove.oldFresh m a) := by
  by_cases hP : onAncestry H.skeleton d (H.skeleton.terminal m)
  · by_cases hQ : onAncestry H.skeleton c (SKUpper.choiceAddress D H.skeleton a).1
    · have hrow := SKUpper.Route.taggedRawFour_oldFresh_oneInEachArm hρ A hGeom j i q d c hs hd hc
        (Ne.symm hne) hj hi m a ha (Or.inr hP) (Or.inr hQ)
      dsimp only at hrow
      have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
          (WithinMove.oldFresh m a) = SKUpper.Route.taggedRawFour D (A.oldFresh m a) i j := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP, hQ,
          WithinMove.apply]
      rw [hL, taggedRawFour_comm' (A.oldFresh m a) i j, hrow]
      have hf : Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
          oldF D H.skeleton d j (H.skeleton.level q) z m *
            cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a)) :=
        (measurable_oldF hρ H.skeleton d j _ m).mul
          ((measurable_cutF hρ H.skeleton c i _).comp
            (measurable_id.prodMk (measurable_const)))
      have hC : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          |oldF D H.skeleton d j (H.skeleton.level q) z m *
            cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a)|
              ≤ 1 := fun z =>
        abs_mul_le_one' (abs_oldF_le hρ _ d j _ z m)
          (abs_cutF_le hρ _ c i _ z _)
      rw [integral_joint_bdd hρ _ _ hf hC]
      unfold SKUpper.Route.taggedArmMomentValue
      refine integral_congr_ae (Filter.Eventually.of_forall fun g =>
        integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      dsimp only
      rw [oldF_eq_arm H.skeleton d j _ (g, x) m hP, cutF_eq_arm H.skeleton c i _ (g, x) _ hQ]
      simp
    · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
          (WithinMove.oldFresh m a) = 0 := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hQ]
      rw [hL]
      have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          oldF D H.skeleton d j (H.skeleton.level q) z m *
            cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) = 0 := by
        intro z
        rw [oldF_eq_zero_of_not_right H.skeleton c i _ z _ hQ, mul_zero]
      simp [hz]
  · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
        (WithinMove.oldFresh m a) = 0 := by
      simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP]
    rw [hL]
    have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
        oldF D H.skeleton d j (H.skeleton.level q) z m *
          cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) = 0 := by
      intro z
      rw [oldF_eq_zero_of_not H.skeleton d j _ z m hj hP, zero_mul]
    simp [hz]

theorem integral_separate_eq {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k)
    (q c d : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hc : c ∈ SKUpper.Route.taggedVertexChildren H.skeleton q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j))
    (a b : AddressChoice H.vertices) (ha : SKUpper.legalChoice D H.skeleton a)
    (hb : SKUpper.legalChoice D H.skeleton b) :
    ∫ z, cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) *
        cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton b)
        ∂(jointPrefix hρ (H.skeleton.level q)) =
      SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.separate a b) := by
  by_cases hP : onAncestry H.skeleton c (SKUpper.choiceAddress D H.skeleton a).1
  · by_cases hQ : onAncestry H.skeleton d (SKUpper.choiceAddress D H.skeleton b).1
    · have hrow := SKUpper.Route.taggedRawFour_separate_oneInEachArm hρ A hGeom i j q c d hs hc hd
        hne hi hj a b ha hb (Or.inr hP) (Or.inr hQ)
      dsimp only at hrow
      have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.separate a b) = SKUpper.Route.taggedRawFour D (A.separate a b) i j := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP, hQ,
          WithinMove.apply]
      rw [hL, hrow]
      have hf : Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
          cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) *
            cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton b)) :=
        ((measurable_cutF hρ H.skeleton c i _).comp
            (measurable_id.prodMk measurable_const)).mul
          ((measurable_cutF hρ H.skeleton d j _).comp
            (measurable_id.prodMk measurable_const))
      have hC : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          |cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) *
            cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton b)|
              ≤ 1 := fun z =>
        abs_mul_le_one' (abs_cutF_le hρ _ c i _ z _) (abs_cutF_le hρ _ d j _ z _)
      rw [integral_joint_bdd hρ _ _ hf hC]
      unfold SKUpper.Route.taggedArmMomentValue
      refine integral_congr_ae (Filter.Eventually.of_forall fun g =>
        integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      dsimp only
      rw [cutF_eq_arm H.skeleton c i _ (g, x) _ hP, cutF_eq_arm H.skeleton d j _ (g, x) _ hQ]
      simp
    · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.separate a b) = 0 := by
        simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hQ]
      rw [hL]
      have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
          cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) *
            cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton b) = 0 := by
        intro z
        rw [oldF_eq_zero_of_not_right H.skeleton d j _ z _ hQ, mul_zero]
      simp [hz]
  · have hL : SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.separate a b) = 0 := by
      simp [SKUpper.Route.taggedCurrentCutComponent, SKUpper.Route.taggedInCutPart, hP]
    rw [hL]
    have hz : ∀ z : Couplings 1 × (Fin 1 → ℝ),
        cutF D H.skeleton c i (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton a) *
          cutF D H.skeleton d j (H.skeleton.level q) z (SKUpper.choiceAddress D H.skeleton b) = 0 := by
      intro z
      rw [oldF_eq_zero_of_not_right H.skeleton c i _ z _ hP, zero_mul]
    simp [hz]

theorem halfsum_integral {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (ω : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ω]
    (A B : β → Ω → ℝ) (hA : ∀ a, Integrable (A a) μ) (hB : ∀ a, Integrable (B a) μ)
    (hA' : Integrable (fun a => ∫ z, A a z ∂μ) ω) (hB' : Integrable (fun a => ∫ z, B a z ∂μ) ω) :
    2 * ∫ a, ∫ z, (A a z + B a z) / 2 ∂μ ∂ω =
      (∫ a, ∫ z, A a z ∂μ ∂ω) + ∫ a, ∫ z, B a z ∂μ ∂ω := by
  have h1 : ∀ a, ∫ z, (A a z + B a z) / 2 ∂μ = ((∫ z, A a z ∂μ) + (∫ z, B a z ∂μ)) / 2 :=
    fun a => by
      rw [integral_div, integral_add (hA a) (hB a)]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_div,
    integral_add hA' hB']
  ring

theorem measurable_cut_integral {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : Fin (v+1)) (i : Fin k) (s : Level) :
    Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
      ∫ b, cutF D T c i s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T) := by
  have hG : Measurable (fun p : (Couplings 1 × (Fin 1 → ℝ)) × AddressChoice v =>
      cutF D T c i s p.1 (SKUpper.choiceAddress D T p.2)) :=
    (measurable_cutF hρ T c i s).comp
      (measurable_fst.prodMk ((SKUpper.measurable_choiceAddress D T).comp measurable_snd))
  haveI := SKUpper.Marked.finite_addressRankMeasure D T
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

theorem measurable_native_factor {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : Fin (v+1)) (i : Fin k) (s : Level) (hs : ∀ z : Couplings 1 × (Fin 1 → ℝ),
      SKUpper.Route.taggedNativeRetainedChildFactor D T c i z.1 z.2 =
        (∑ l, oldF D T c i s z l) -
          ∫ b, cutF D T c i s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T) :
    Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
      SKUpper.Route.taggedNativeRetainedChildFactor D T c i z.1 z.2) := by
  have hfun : (fun z : Couplings 1 × (Fin 1 → ℝ) =>
      SKUpper.Route.taggedNativeRetainedChildFactor D T c i z.1 z.2) =
      fun z => (∑ l, oldF D T c i s z l) -
        ∫ b, cutF D T c i s z (SKUpper.choiceAddress D T b) ∂SKUpper.addressRankMeasure D T :=
    funext hs
  rw [hfun]
  exact (Finset.measurable_sum _ fun l _ => measurable_oldF hρ T c i s l).sub
    (measurable_cut_integral hρ T c i s)

theorem expect_pair_eq {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k)
    (q c d : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hc : c ∈ SKUpper.Route.taggedVertexChildren H.skeleton q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) :
    SKUpper.rankedSourceEvaluation D H.skeleton
        (SKUpper.Marked.IncidentSpatial.expectRankedV5 (jointPrefix hρ (H.skeleton.level q))
          (recTests D H.skeleton (H.skeleton.level q) c d i j)) =
      SKUpper.Route.taggedChildPairFour A i j q c d := by
  haveI := jointPrefix_prob hρ (H.skeleton.level q)
  haveI := SKUpper.Marked.finite_addressRankMeasure D H.skeleton
  haveI := SKUpper.Marked.freeRanks_finite D
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hlegal : ∀ᵐ a ∂(SKUpper.addressRankMeasure D H.skeleton),
      SKUpper.legalChoice D H.skeleton a :=
    (SKUpper.addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  set s := H.skeleton.level q with hsdef
  set μ := jointPrefix hρ s with hμ
  set ω := SKUpper.addressRankMeasure D H.skeleton with hω

  have hsplit : ∀ l : Fin k,
      2 * ∫ a, (SKUpper.Marked.IncidentSpatial.expectRankedV5 μ
          (recTests D H.skeleton s c d i j)).oldFresh l a ∂ω =
        (∫ a, SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
            (WithinMove.oldFresh l a) ∂ω) +
          ∫ a, SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
            (WithinMove.oldFresh l a) ∂ω := by
    intro l
    have hAm : ∀ a : AddressChoice H.vertices, Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
        oldF D H.skeleton c i s z l * cutF D H.skeleton d j s z (SKUpper.choiceAddress D H.skeleton a)) :=
      fun a => (measurable_oldF hρ H.skeleton c i s l).mul
        ((measurable_cutF hρ H.skeleton d j s).comp (measurable_id.prodMk measurable_const))
    have hBm : ∀ a : AddressChoice H.vertices, Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
        oldF D H.skeleton d j s z l * cutF D H.skeleton c i s z (SKUpper.choiceAddress D H.skeleton a)) :=
      fun a => (measurable_oldF hρ H.skeleton d j s l).mul
        ((measurable_cutF hρ H.skeleton c i s).comp (measurable_id.prodMk measurable_const))
    have hAb : ∀ a : AddressChoice H.vertices, ∀ z : Couplings 1 × (Fin 1 → ℝ),
        |oldF D H.skeleton c i s z l * cutF D H.skeleton d j s z (SKUpper.choiceAddress D H.skeleton a)| ≤ 1 :=
      fun a z => abs_mul_le_one' (abs_oldF_le hρ _ c i _ z l) (abs_cutF_le hρ _ d j _ z _)
    have hBb : ∀ a : AddressChoice H.vertices, ∀ z : Couplings 1 × (Fin 1 → ℝ),
        |oldF D H.skeleton d j s z l * cutF D H.skeleton c i s z (SKUpper.choiceAddress D H.skeleton a)| ≤ 1 :=
      fun a z => abs_mul_le_one' (abs_oldF_le hρ _ d j _ z l) (abs_cutF_le hρ _ c i _ z _)
    have hAjoint : Integrable (fun p : AddressChoice H.vertices × (Couplings 1 × (Fin 1 → ℝ)) =>
        oldF D H.skeleton c i s p.2 l * cutF D H.skeleton d j s p.2
          (SKUpper.choiceAddress D H.skeleton p.1)) (ω.prod μ) := by
      refine integrable_of_bdd ((((measurable_oldF hρ H.skeleton c i s l).comp measurable_snd)).mul
        ((measurable_cutF hρ H.skeleton d j s).comp (measurable_snd.prodMk
          ((SKUpper.measurable_choiceAddress D H.skeleton).comp measurable_fst)))) (C := 1) ?_
      intro p
      exact abs_mul_le_one' (abs_oldF_le hρ _ c i _ p.2 l)
        (abs_cutF_le hρ _ d j _ p.2 _)
    have hBjoint : Integrable (fun p : AddressChoice H.vertices × (Couplings 1 × (Fin 1 → ℝ)) =>
        oldF D H.skeleton d j s p.2 l * cutF D H.skeleton c i s p.2
          (SKUpper.choiceAddress D H.skeleton p.1)) (ω.prod μ) := by
      refine integrable_of_bdd ((((measurable_oldF hρ H.skeleton d j s l).comp measurable_snd)).mul
        ((measurable_cutF hρ H.skeleton c i s).comp (measurable_snd.prodMk
          ((SKUpper.measurable_choiceAddress D H.skeleton).comp measurable_fst)))) (C := 1) ?_
      intro p
      exact abs_mul_le_one' (abs_oldF_le hρ _ d j _ p.2 l)
        (abs_cutF_le hρ _ c i _ p.2 _)
    have hA_slice : ∀ a : AddressChoice H.vertices, Integrable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
        oldF D H.skeleton c i s z l * cutF D H.skeleton d j s z (SKUpper.choiceAddress D H.skeleton a)) μ :=
      fun a => integrable_of_bdd (hAm a) (hAb a)
    have hB_slice : ∀ a : AddressChoice H.vertices, Integrable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
        oldF D H.skeleton d j s z l * cutF D H.skeleton c i s z (SKUpper.choiceAddress D H.skeleton a)) μ :=
      fun a => integrable_of_bdd (hBm a) (hBb a)
    have key := halfsum_integral μ ω
      (fun a z => oldF D H.skeleton c i s z l * cutF D H.skeleton d j s z (SKUpper.choiceAddress D H.skeleton a))
      (fun a z => oldF D H.skeleton d j s z l * cutF D H.skeleton c i s z (SKUpper.choiceAddress D H.skeleton a))
      hA_slice hB_slice hAjoint.integral_prod_left hBjoint.integral_prod_left
    have hleftEq : (∫ a, ∫ z, oldF D H.skeleton c i s z l *
          cutF D H.skeleton d j s z (SKUpper.choiceAddress D H.skeleton a) ∂μ ∂ω) =
        ∫ a, SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldFresh l a) ∂ω :=
      integral_congr_ae (by
        filter_upwards [hlegal] with a ha
        exact integral_oldFresh_left_eq hρ A hGeom i j q c d hs hc hd hne hi hj l a ha)
    have hrightEq : (∫ a, ∫ z, oldF D H.skeleton d j s z l *
          cutF D H.skeleton c i s z (SKUpper.choiceAddress D H.skeleton a) ∂μ ∂ω) =
        ∫ a, SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
          (WithinMove.oldFresh l a) ∂ω :=
      integral_congr_ae (by
        filter_upwards [hlegal] with a ha
        exact integral_oldFresh_right_eq hρ A hGeom i j q c d hs hc hd hne hi hj l a ha)
    rw [← hleftEq, ← hrightEq]
    exact key
  have hpairs : (∑ i' : Fin k, ∑ j' : Fin k, if i' = j' then 0 else
      ∫ z, (recTests D H.skeleton s c d i j z).oldPair i' j' ∂μ) =
      ∑ l : Fin k, ∑ m : Fin k, (if h : l ≠ m then
        SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldPair l m h) else 0) := by
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases h : l = m
    · subst h
      simp
    · rw [if_neg h, dif_pos h]
      exact integral_oldPair_eq hρ A hGeom i j q c d hs hc hd hne hi hj l m h
  have hsep : ∫ a, ∫ b, ∫ z, (recTests D H.skeleton s c d i j z).separate a b ∂μ ∂ω ∂ω =
      ∫ a, ∫ b, SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
        (WithinMove.separate a b) ∂ω ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlegal] with a ha
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    exact integral_separate_eq hρ A hGeom i j q c d hs hc hd hne hi hj a b ha hb
  have hsumF : 2 * (∑ l : Fin k, ∫ a, (SKUpper.Marked.IncidentSpatial.expectRankedV5 μ
        (recTests D H.skeleton s c d i j)).oldFresh l a ∂ω) =
      (∑ l : Fin k, ∫ a, SKUpper.Route.taggedCurrentCutComponent A i j q (some c, some d)
          (WithinMove.oldFresh l a) ∂ω) +
        ∑ l : Fin k, ∫ a, SKUpper.Route.taggedCurrentCutComponent A i j q (some d, some c)
          (WithinMove.oldFresh l a) ∂ω := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hsplit l
  have hsame : ∀ a : AddressChoice H.vertices,
      ∫ z, (recTests D H.skeleton s c d i j z).same a ∂μ = 0 := fun a => by
    simp [recTests]
  have hbranch : ∀ (a : AddressChoice H.vertices) (w : ℝ),
      ∫ z, (recTests D H.skeleton s c d i j z).branch a w ∂μ = 0 := fun a w => by
    simp [recTests]
  have hind : ∀ w : ℝ, ∫ z, (recTests D H.skeleton s c d i j z).independent w ∂μ = 0 :=
    fun w => by simp [recTests]
  unfold SKUpper.rankedSourceEvaluation SKUpper.Route.taggedChildPairFour
  dsimp only
  simp only [SKUpper.Marked.IncidentSpatial.expectRankedV5, hsame, hbranch, hind, integral_zero,
    mul_zero, add_zero]
  simp only [SKUpper.Marked.IncidentSpatial.expectRankedV5] at hsumF
  linarith [hpairs, hsumF, hsep]

theorem key_pair {D : Trial} (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (i j : Fin k)
    (q c d : Fin (H.vertices+1)) (hs : H.skeleton.level q < 1)
    (hc : c ∈ SKUpper.Route.taggedVertexChildren H.skeleton q)
    (hd : d ∈ SKUpper.Route.taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j)) :
    SKUpper.Route.taggedChildPairFour A i j q c d =
      ∫ g, ∫ x, SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton c i g x *
          SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton d j g x
        ∂(SKUpper.edgeEndpoint (SKUpper.responseScalarRow D) g 0
          (SKUpper.varianceMap D (H.skeleton.level q)) 0)
        ∂SKUpper.rowRoot (SKUpper.responseScalarRow D) := by
  have hpc : H.skeleton.parent c = q := (Finset.mem_filter.mp hc).2.2
  have hpd : H.skeleton.parent d = q := (Finset.mem_filter.mp hd).2.2
  have hNat : ∀ z : Couplings 1 × (Fin 1 → ℝ),
      SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton c i z.1 z.2 =
        (∑ l, oldF D H.skeleton c i (H.skeleton.level q) z l) -
          ∫ b, cutF D H.skeleton c i (H.skeleton.level q) z
            (SKUpper.choiceAddress D H.skeleton b) ∂SKUpper.addressRankMeasure D H.skeleton :=
    fun z => by
      unfold SKUpper.Route.taggedNativeRetainedChildFactor
      simp only [hpc]
      rfl
  have hNat' : ∀ z : Couplings 1 × (Fin 1 → ℝ),
      SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton d j z.1 z.2 =
        (∑ l, oldF D H.skeleton d j (H.skeleton.level q) z l) -
          ∫ b, cutF D H.skeleton d j (H.skeleton.level q) z
            (SKUpper.choiceAddress D H.skeleton b) ∂SKUpper.addressRankMeasure D H.skeleton :=
    fun z => by
      unfold SKUpper.Route.taggedNativeRetainedChildFactor
      simp only [hpd]
      rfl
  have hdiag : ∀ (z : Couplings 1 × (Fin 1 → ℝ)) (l : Fin k),
      oldF D H.skeleton c i (H.skeleton.level q) z l *
        oldF D H.skeleton d j (H.skeleton.level q) z l = 0 := fun z l =>
    oldF_mul_eq_zero H.skeleton c d i j (H.skeleton.level q) z l hi hj
      (not_both_children H.skeleton q c d hc hd hne (H.skeleton.terminal l))
  have hJ := recTests_joint hρ H.skeleton (H.skeleton.level q) c d i j
  haveI := jointPrefix_prob hρ (H.skeleton.level q)
  have hV5 := SKUpper.Marked.IncidentSpatial.integral_rankedSourceEvaluationV5
    (jointPrefix hρ (H.skeleton.level q)) D H.skeleton
    (recTests D H.skeleton (H.skeleton.level q) c d i j) hJ
  have hf : Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
      SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton c i z.1 z.2 *
        SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton d j z.1 z.2) :=
    (measurable_native_factor hρ H.skeleton c i _ hNat).mul
      (measurable_native_factor hρ H.skeleton d j _ hNat')
  have hfeq : ∀ z : Couplings 1 × (Fin 1 → ℝ),
      SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton c i z.1 z.2 *
        SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton d j z.1 z.2 =
      SKUpper.rankedSourceEvaluation D H.skeleton
        (recTests D H.skeleton (H.skeleton.level q) c d i j z) := fun z => by
    rw [hNat z, hNat' z]
    exact native_product_eq hρ H.skeleton (H.skeleton.level q) c d i j z (hdiag z)
  have hint : Integrable (fun z : Couplings 1 × (Fin 1 → ℝ) =>
      SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton c i z.1 z.2 *
        SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton d j z.1 z.2)
      (jointPrefix hρ (H.skeleton.level q)) :=
    hV5.1.congr (Filter.Eventually.of_forall fun z => (hfeq z).symm)
  have hJoint := integral_jointPrefix hρ (H.skeleton.level q) _ hf hint
  have hfun : (fun z : Couplings 1 × (Fin 1 → ℝ) =>
      SKUpper.rankedSourceEvaluation D H.skeleton
        (recTests D H.skeleton (H.skeleton.level q) c d i j z)) =
      fun z => SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton c i z.1 z.2 *
        SKUpper.Route.taggedNativeRetainedChildFactor D H.skeleton d j z.1 z.2 :=
    funext fun z => (hfeq z).symm
  rw [← expect_pair_eq hρ A hGeom i j q c d hs hc hd hne hi hj, ← hV5.2, hfun]
  exact hJoint

end SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.Aux

public theorem SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.main :
    SKUpper.Route.TaggedTwoOccupiedChildScoreStatement := by
  intro D hρ k H A hGeom i j q c d hs hc hd hne hi hj
  intro T R
  exact SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.Aux.key_pair
    hρ A hGeom i j q c d hs hc hd hne hi hj

end
