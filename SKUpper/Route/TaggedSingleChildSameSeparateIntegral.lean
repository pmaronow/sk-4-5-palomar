module
public import SKUpper.Route.TaggedSingleChildSameSeparateReadout
public import SKUpper.Route.TaggedSingleChildSameOldFreshIntegral
import all SKUpper.Route.TaggedSingleChildSameOldFreshIntegral
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical Topology

namespace SKUpper.Route
open private scalarTransition_at_levels from SKUpper.Assemblies.III.TaggedLaterV3
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private addressRankMeasure_structural_singleton measurableSet_structural from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private child_unique from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

private theorem boundedIntegral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) : Integrable f ν :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul,← one_mul (1 : ℝ)]
  exact mul_le_mul ha hb (abs_nonneg _) zero_le_one

private theorem fixed_arms_integral {j : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (R : Fin j → Y → ℝ) (C : Y → ℝ)
    (hR : ∀ i, Measurable (R i)) (hB : ∀ i y, |R i y| ≤ 1)
    (hC : Measurable C) (hBC : ∀ y, |C y| ≤ 1)
    (S M m : ℝ) (hS : ∀ i, ∫ y, R i y ∂μ = S) (hM : ∫ y, C y ∂μ = M) :
    (∫ z : Y × Y, m^2 * (∑ i, ∑ l ∈ Finset.univ.erase i, R i z.1 * R l z.2) +
      m^4 * (C z.1 * (∑ l, R l z.2) + C z.2 * (∑ i, R i z.1)) ∂μ.prod μ) =
      m ^ 2 * (j * ((j - 1 : ℕ) : ℝ) * S^2) + m^4 * (2 * M * j * S) := by
  let F (i l : Fin j) := fun z : Y × Y => R i z.1 * R l z.2
  let G (l : Fin j) := fun z : Y × Y => C z.1 * R l z.2
  let H (i : Fin j) := fun z : Y × Y => R i z.1 * C z.2
  have hF (i l : Fin j) : Integrable (F i l) (μ.prod μ) :=
    boundedIntegral (((hR i).comp measurable_fst).mul ((hR l).comp measurable_snd))
      (fun z => abs_mul_le_one (hB i z.1) (hB l z.2))
  have hG (l : Fin j) : Integrable (G l) (μ.prod μ) :=
    boundedIntegral ((hC.comp measurable_fst).mul ((hR l).comp measurable_snd))
      (fun z => abs_mul_le_one (hBC z.1) (hB l z.2))
  have hH (i : Fin j) : Integrable (H i) (μ.prod μ) :=
    boundedIntegral (((hR i).comp measurable_fst).mul (hC.comp measurable_snd))
      (fun z => abs_mul_le_one (hB i z.1) (hBC z.2))
  have old :
      (fun z : Y × Y => m^2 * (∑ i, ∑ l ∈ Finset.univ.erase i, R i z.1 * R l z.2) +
        m^4 * (C z.1 * (∑ l, R l z.2) + C z.2 * (∑ i, R i z.1))) =
      (fun z : Y × Y => m^2 * (∑ i, ∑ l ∈ Finset.univ.erase i, F i l z)) +
        (fun z => m^4 * (∑ l, G l z) + m^4 * (∑ i, H i z)) := by
    funext z
    simp only [Pi.add_apply,F,G,H,Finset.mul_sum]
    rw [mul_add]
    simp only [Finset.mul_sum]
    simp_rw [mul_comm (C z.2)]
  rw [old]
  have hf (i : Fin j) : Integrable (fun z => ∑ l ∈ Finset.univ.erase i, F i l z) (μ.prod μ) :=
    integrable_finsetSum _ fun l _ => hF i l
  have hfi := (integrable_finsetSum Finset.univ (fun i _ => hf i)).const_mul (m^2)
  have hgi := (integrable_finsetSum Finset.univ (fun l _ => hG l)).const_mul (m ^ 4)
  have hhi := (integrable_finsetSum Finset.univ (fun i _ => hH i)).const_mul (m ^ 4)
  calc
    _ = (∫ z, m^2 * (∑ i, ∑ l ∈ Finset.univ.erase i, F i l z) ∂μ.prod μ) +
        (∫ z, m^4 * (∑ l, G l z) + m^4 * (∑ i, H i z) ∂μ.prod μ) :=
      integral_add hfi (hgi.add hhi)
    _ = (∫ z, m^2 * (∑ i, ∑ l ∈ Finset.univ.erase i, F i l z) ∂μ.prod μ) +
        ((∫ z, m^4 * (∑ l, G l z) ∂μ.prod μ) + ∫ z, m^4 * (∑ i, H i z) ∂μ.prod μ) :=
      congrArg (_ + ·) (integral_add hgi hhi)
    _ = _ := by
      simp_rw [integral_const_mul]
      rw [integral_finsetSum Finset.univ (fun i _ => hf i)]
      simp_rw [fun i => integral_finsetSum (Finset.univ.erase i) (fun l _ => hF i l)]
      rw [integral_finsetSum Finset.univ (fun l _ => hG l),integral_finsetSum Finset.univ (fun i _ => hH i)]
      simp only [F,G,H,integral_prod_mul,hS,hM]
      simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring

theorem singleSameSecondSeparateOffCut_eq_transition_sum {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let ν := addressRankMeasure D U.after.skeleton
    let a := varianceMap D p
    let m := scalarColumnGradient D a
    let S := singleSameStrictTail D p
    (∫ b, ∫ c, singleSameSecondPayoff A (.separate b c) ∂ν ∂ν) -
      singleSameSecondBothCutIntegral A =
      scalarColumnTransition D 0 a (fun x =>
        12 * (m x)^2 * (S x)^2 + 24 * cdf D p * (m x)^4 * S x) 0 := by
  intro u U ν a m S
  let T := U.after.skeleton
  let t := U.keep.vertex (singleTaggedVertex A)
  let Y := AddressChoice U.after.vertices
  let W := C(Paper.Overlap,ℝ)
  let ω : Measure W := Paper.canonicalWienerMeasure
  let _ : IsProbabilityMeasure ω := inferInstanceAs (IsProbabilityMeasure Paper.canonicalWienerMeasure)
  let _ : IsFiniteMeasure ν := Marked.finite_addressRankMeasure D T
  obtain ⟨own,hAnc⟩ := singleSameFirst_childRoster A hp
  let e₀ : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
  have hcard : U.arity = 4 := by simpa using (Fintype.card_congr e₀).symm
  have ht : T.level t = p := (singleSameFirst_contact A (show p < (1 : Level) from hp.2)).level
  have h4 : outgoingCount T t = 4 :=
    (structuralSame_degree A.val.first A.val.firstGeometry (singleTaggedVertex A)
      ((singleTaggedVertex_level A).trans_lt hp.2)).trans (congrArg (· + 2) (singleTaggedVertex_degree A hp))
  let P : Y → Y → ℝ → ℝ := sameSecondSeparateOffCutReadout A own
  let R (j : Fin U.arity) (x : ℝ) (b : Y) := singleChildRankPair D T (own j).1 j 0 (fun _ => x) b
  let I (b : Y) : ℝ := if choiceAddress D T b = (t,p) then 1 else 0
  have hI : Measurable I :=
    Measurable.ite (measurableSet_eq_fun (measurable_choiceAddress D T) measurable_const)
      measurable_const measurable_const
  have hBI (b : Y) : |I b| ≤ 1 := by by_cases h : choiceAddress D T b = (t,p) <;> simp [I,h]
  have hm : Measurable m :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable
  have hmp (x : ℝ) (n : ℕ) : |m x ^ n| ≤ 1 := by
    have hh : |m x| ≤ 1 := by rw [← Real.norm_eq_abs]; exact Paper.norm_parisiGradient_le_one _ _ _
    rw [abs_pow,← one_pow n]
    exact pow_le_pow_left₀ (abs_nonneg _) hh n
  have hR (j : Fin U.arity) : Measurable (fun z : ℝ × Y => R j z.1 z.2) :=
    (singleChildRankPair_measurable_joint hρ T (own j).1 j 0).comp
      ((Measurable.of_eval fun _ => measurable_fst).prodMk measurable_snd)
  have hBR (j : Fin U.arity) (x : ℝ) (b : Y) : |R j x b| ≤ 1 :=
    singleChildRankPair_abs_le_one hρ T (own j).1 j 0 (fun _ => x) b
  have each (j : Fin U.arity) (x : ℝ) : (∫ b, R j x b ∂ν) = S x := by
    have hp' : T.parent (own j).1 = t := (Finset.mem_filter.mp (own j).2).2.2
    have hn' : (own j).1 ≠ 0 := (Finset.mem_filter.mp (own j).2).2.1
    have uniq (l : Fin U.arity) (h : l ≠ j) : ¬onAncestry T (own j).1 (T.terminal l) := by
      intro hl
      exact h (own.injective (Subtype.ext (child_unique T (own l).2 (own j).2 (hAnc l) hl)))
    have eq := singleChildRankPair_eq_future hρ T (own j).1 hn' j (hAnc j) uniq 0 (fun _ => x)
    dsimp only at eq
    rw [hp',ht] at eq
    exact eq.trans (taggedStrictPairTail_eq D clock flow hN 0 p (fun _ => x))
  have cutCharge : (∫ b, I b ∂ν) = 3 * cdf D p := by
    have h := physicalCutIndicator_integral (D := D) T t (by rwa [ht]) 1
    rw [h4,ht] at h
    norm_num at h
    exact h
  let F := fun x => 12 * (m x)^2 * (S x)^2 + 24 * cdf D p * (m x)^4 * S x
  have fixed (x : ℝ) : (∫ z : Y × Y, P z.1 z.2 x ∂ν.prod ν) = F x := by
    have h := fixed_arms_integral ν (fun i => R i x) I
      (fun i => (hR i).comp (measurable_prodMk_left (x := x))) (fun i => hBR i x)
      hI hBI (S x) (3 * cdf D p) (m x) (fun i => each i x) cutCharge
    refine h.trans ?_
    rw [hcard]
    norm_num [F] <;> ring
  have hPfun (Z : Type) [MeasurableSpace Z] (b c : Z → Y) (x : Z → ℝ)
      (hb : Measurable b) (hc : Measurable c) (hx : Measurable x) : Measurable (fun z => P (b z) (c z) (x z)) := by
    have hbR (j : Fin U.arity) := (hR j).comp (hx.prodMk hb)
    have hcR (j : Fin U.arity) := (hR j).comp (hx.prodMk hc)
    have dm := hm.comp hx
    have hDouble : Measurable (fun z => ∑ i, ∑ j ∈ Finset.univ.erase i, R i (x z) (b z) * R j (x z) (c z)) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hbR i).mul (hcR j)
    have hSumB : Measurable (fun z => ∑ i, R i (x z) (b z)) :=
      Finset.measurable_sum _ fun i _ => hbR i
    have hSumC : Measurable (fun z => ∑ j, R j (x z) (c z)) :=
      Finset.measurable_sum _ fun j _ => hcR j
    change Measurable (fun z => m (x z)^2 * _ +
      m (x z)^4 * (I (b z) * (∑ j, R j (x z) (c z)) + I (c z) * (∑ i, R i (x z) (b z))))
    exact ((dm.pow_const 2).mul hDouble).add ((dm.pow_const 4).mul
      (((hI.comp hb).mul hSumC).add ((hI.comp hc).mul hSumB)))
  have hBound (b c : Y) (x : ℝ) : |P b c x| ≤ 24 := by
    have sumBound {s : Finset (Fin U.arity)} {f : Fin U.arity → ℝ} {M : ℝ}
        (hM : 0 ≤ M) (hf : ∀ i ∈ s, |f i| ≤ M) : |∑ i ∈ s, f i| ≤ 4 * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast (Finset.card_le_univ s).trans_eq (by simpa using hcard)
    have h1 := sumBound (s := Finset.univ) (f := fun j => R j x b) zero_le_one (fun j _ => hBR j x b)
    have h2 := sumBound (s := Finset.univ) (f := fun j => R j x c) zero_le_one (fun j _ => hBR j x c)
    have h3 : |∑ i, ∑ j ∈ Finset.univ.erase i, R i x b * R j x c| ≤ 4 * 4 := by
      apply sumBound (by norm_num)
      intro i _
      simpa only [mul_one] using
        sumBound (s := Finset.univ.erase i) zero_le_one (fun j _ => abs_mul_le_one (hBR i x b) (hBR j x c))
    change |m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R i x b * R j x c) +
      m x ^ 4 * (I b * (∑ j, R j x c) + I c * (∑ i, R i x b))| ≤ 24
    have left : |m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R i x b * R j x c)| ≤ 16 := by
      rw [abs_mul]
      exact (mul_le_mul (hmp x 2) h3 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    have v1 := mul_le_mul (hBI b) h2 (abs_nonneg _) zero_le_one
    have v2 := mul_le_mul (hBI c) h1 (abs_nonneg _) zero_le_one
    have hs : |I b * (∑ j, R j x c) + I c * (∑ i, R i x b)| ≤ 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add v1 v2).trans_eq (by norm_num)
    have right : |m x ^ 4 * (I b * (∑ j, R j x c) + I c * (∑ i, R i x b))| ≤ 8 := by
      rw [abs_mul]
      exact (mul_le_mul (hmp x 4) hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans ((add_le_add left right).trans_eq (by norm_num))
  let xOf := fun w : W => parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D)
    (0 : Level) a a.property.1 (0,w)
  have hX : Measurable xOf := (measurable_parisiPhysicalRestartEndpoint _
    (Real.sqrt_pos.2 clock.1.2.2.1).ne' _ (0 : Level) a a.property.1).comp (measurable_const.prodMk measurable_id)
  have htrans (F : ℝ → ℝ) : scalarColumnTransition D 0 a F 0 = ∫ w, F (xOf w) ∂ω := by
    change scalarColumnTransition D ((0 : Level) : ℝ) a F 0 = _
    rw [scalarTransition_at_levels D (0 : Level) a a.property.1]
    rfl
  let J := fun z : Y × Y => ∫ w, P z.1 z.2 (xOf w) ∂ω
  have hJ : Measurable J :=
    (hPfun ((Y × Y) × W) _ _ _ measurable_fst.fst measurable_fst.snd
      (hX.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := ω) |>.measurable
  have hBJ (z : Y × Y) : |J z| ≤ 24 := calc
    |J z| = ‖J z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w, (24 : ℝ) ∂ω := norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact hBound z.1 z.2 (xOf w))
    _ = _ := by simp
  have hjI {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
      (f : Z → Y × Y) (hf : Measurable f) : Integrable (J ∘ f) μ :=
    (integrable_const (24 : ℝ)).mono' (hJ.comp hf).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        change |J (f z)| ≤ 24
        exact hBJ (f z))
  let Cut : Set Y := {Sum.inl t}
  let L (b c : Y) := if b ∈ Cut then
    if c ∈ Cut then singleSameSecondPayoff A (.separate (.inl t) (.inl t)) else 0 else 0
  have hmC : MeasurableSet Cut := measurableSet_structural t
  have hiL (b : Y) : Integrable (L b) ν := by
    by_cases h : b ∈ Cut
    · let value := singleSameSecondPayoff A (.separate (.inl t) (.inl t))
      simp only [L,ite_eq_left h]
      have hM : Measurable (fun c : Y => if c ∈ Cut then value else 0) :=
        Measurable.ite hmC measurable_const measurable_const
      apply (integrable_const |value|).mono' hM.aestronglyMeasurable
      exact .of_forall fun c => by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact le_rfl
        · simpa only [abs_zero] using abs_nonneg value
    · simp [L,h]
  have hLout : Integrable (fun b => ∫ c, L b c ∂ν) ν := by
    have h : (fun b => ∫ c, L b c ∂ν) = Cut.indicator (fun _ =>
        ∫ c, (Cut.indicator (fun _ => singleSameSecondPayoff A (.separate (.inl t) (.inl t)))) c ∂ν) := by
      funext b
      by_cases e : b ∈ Cut <;> simp [L,e,Set.indicator]
    rw [h]
    exact (integrable_const _).indicator hmC
  have hCut : ∀ᵐ b ∂ν, b ∈ Cut ↔ choiceAddress D T b = (t,p) :=
    (physicalCutIndicator_ae (D := D) T t (by rwa [ht])).mono fun b hb => by simpa only [Cut,mem_singleton_iff,ht] using hb.symm
  have hLegal : ∀ᵐ b ∂ν, legalChoice D T b :=
    (addressRankMeasureLaw D U.after.vertices U.arity T (Nat.zero_lt_of_lt U.first.isLt)).2.1
  have hRip (b c : Y) (hb : legalChoice D T b) (hc : legalChoice D T c)
      (hB : b ∈ Cut ↔ choiceAddress D T b = (t,p)) (hC : c ∈ Cut ↔ choiceAddress D T c = (t,p)) :
      singleSameSecondPayoff A (.separate b c) = J (b,c) + L b c := by
    have h : (if choiceAddress D T b = (t,p) ∧ choiceAddress D T c = (t,p) then 0
        else singleSameSecondPayoff A (.separate b c)) = J (b,c) :=
      (sameSecondSeparateOffCut_eq_transition_of_legal A hp hρ clock flow hN own hAnc b c hb hc).trans
        (htrans (P b c))
    by_cases q : b ∈ Cut ∧ c ∈ Cut
    · rw [ite_eq_left ⟨hB.mp q.1,hC.mp q.2⟩] at h
      have e₁ : b = .inl t := q.1
      have e₂ : c = .inl t := q.2
      rw [← h,zero_add,show L b c = singleSameSecondPayoff A (.separate (.inl t) (.inl t)) by
        simp only [L,ite_eq_left q.1,ite_eq_left q.2],e₁,e₂]
    · have hL : L b c = 0 := by
        rcases not_and_or.mp q with no | no <;> simp [L,no]
      have hn : ¬(choiceAddress D T b = (t,p) ∧ choiceAddress D T c = (t,p)) :=
        fun e => q ⟨hB.mpr e.1,hC.mpr e.2⟩
      simpa only [ite_eq_right hn,hL,add_zero] using h
  have hRows : (fun b => ∫ c, singleSameSecondPayoff A (.separate b c) ∂ν) =ᵐ[ν]
      (fun b => ∫ c, J (b,c) ∂ν) + (fun b => ∫ c, L b c ∂ν) := by
    filter_upwards [hLegal,hCut] with b hb hB
    have hs := (hLegal.and hCut).mono fun c hc => hRip b c hb hc.1 hB hc.2
    rw [Pi.add_apply,integral_congr_ae hs]
    exact integral_add (hjI _ (measurable_prodMk_left (x := b))) (hiL b)
  have hBoth : (∫ b, ∫ c, L b c ∂ν ∂ν) = singleSameSecondBothCutIntegral A := by
    change (∫ b, ∫ c, L b c ∂ν ∂ν) =
      ∫ b, if b = (.inl t : Y) then
        (∫ c, if c = (.inl t : Y) then singleSameSecondPayoff A (.separate b c) else 0 ∂ν)
        else 0 ∂ν
    apply integral_congr_ae
    exact .of_forall fun b => by
      change (∫ c, L b c ∂ν) = if b = (.inl t : Y) then
        (∫ c, if c = (.inl t : Y) then singleSameSecondPayoff A (.separate b c) else 0 ∂ν) else 0
      by_cases hb : b = (.inl t : Y)
      · rw [ite_eq_left hb]
        apply integral_congr_ae
        exact .of_forall fun c => by
          change L b c = if c = (.inl t : Y) then singleSameSecondPayoff A (.separate b c) else 0
          by_cases hc : c = (.inl t : Y)
          · have eb : b ∈ Cut := hb
            have ec : c ∈ Cut := hc
            rw [ite_eq_left hc,show L b c = singleSameSecondPayoff A (.separate (.inl t) (.inl t)) by
              simp only [L,ite_eq_left eb,ite_eq_left ec],hb,hc]
          · have ec : c ∉ Cut := hc
            simp [L,ec,hc]
      · have eb : b ∉ Cut := hb
        rw [ite_eq_right hb]
        simp [L,eb]
  have hIJ : Integrable J (ν.prod ν) := hjI id measurable_id
  have splitRows : (∫ b, ((fun a => ∫ c, J (a,c) ∂ν) + (fun a => ∫ c, L a c ∂ν)) b ∂ν) =
      (∫ b, ∫ c, J (b,c) ∂ν ∂ν) + ∫ b, ∫ c, L b c ∂ν ∂ν :=
    integral_add hIJ.integral_prod_left hLout
  rw [integral_congr_ae hRows,splitRows,hBoth,
    add_sub_cancel_right,← integral_prod J hIJ]
  change _ = scalarColumnTransition D 0 a F 0
  rw [htrans F]
  let E := fun z : (Y × Y) × W => P z.1.1 z.1.2 (xOf z.2)
  have hiE : Integrable E ((ν.prod ν).prod ω) :=
    (integrable_const (24 : ℝ)).mono'
      (hPfun ((Y × Y) × W) _ _ _ measurable_fst.fst measurable_fst.snd
        (hX.comp measurable_snd)).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hBound z.1.1 z.1.2 (xOf z.2))
  change (∫ z : Y × Y, ∫ w, P z.1 z.2 (xOf w) ∂ω ∂ν.prod ν) = _
  exact (integral_integral_swap hiE).trans (integral_congr_ae (.of_forall fun w => fixed (xOf w)))

end SKUpper.Route
