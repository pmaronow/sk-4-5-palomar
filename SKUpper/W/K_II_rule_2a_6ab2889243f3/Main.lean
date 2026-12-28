module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.DepartureProjectionParts
public import SKUpper.Statements.II.ReceivingRuleThermalParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace SKUpper

private theorem condExp_sup_of_factorization
    {Ω V : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Level mΩ)
    (R : MeasurableSpace Ω) (hR : R ≤ mΩ) (q : Level)
    (X : Ω → V) (u : V → ℝ) (hX : Measurable[mΩ] X) (hu : Measurable u)
    (huBound : ∀ y, |u y| ≤ 1)
    (hfactor : ∀ (v : Ω → ℝ), Measurable[R] v → (∀ x, |v x| ≤ 1) →
      P[(fun x => (u ∘ X) x * v x) | F q] =ᵐ[P]
        (fun x => P[(u ∘ X) | F q] x * P[v | F q] x)) :
    P[(u ∘ X) | F q ⊔ R] =ᵐ[P] P[(u ∘ X) | F q] := by
  classical
  have hjle : F q ⊔ R ≤ mΩ := sup_le (F.le q) hR
  have hfmeas : Measurable[mΩ] (u ∘ X) := hu.comp hX
  have hfint : Integrable (u ∘ X) P := by
    refine ⟨hfmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using huBound (X x)
  have hgint : Integrable (P[(u ∘ X) | F q]) P := integrable_condExp
  have hgm : AEStronglyMeasurable[F q ⊔ R] (P[(u ∘ X) | F q]) P :=
    (stronglyMeasurable_condExp.mono le_sup_left).aestronglyMeasurable
  have hgen : F q ⊔ R = MeasurableSpace.generateFrom
      {s : Set Ω | ∃ a b, MeasurableSet[F q] a ∧ MeasurableSet[R] b ∧ s = a ∩ b} := by
    apply le_antisymm
    · apply sup_le
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨s, Set.univ, hs, MeasurableSet.univ,
          by simp⟩
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, s, MeasurableSet.univ, hs,
          by simp⟩
    · apply MeasurableSpace.generateFrom_le
      intro s hs
      rcases hs with ⟨a, b, ha, hb, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : F q ≤ F q ⊔ R) _ ha)
        ((le_sup_right : R ≤ F q ⊔ R) _ hb)
  have hpi : IsPiSystem
      {s : Set Ω | ∃ a b, MeasurableSet[F q] a ∧ MeasurableSet[R] b ∧ s = a ∩ b} := by
    intro s hs t ht _
    rcases hs with ⟨a, b, ha, hb, rfl⟩
    rcases ht with ⟨c, d, hc, hd, rfl⟩
    exact ⟨a ∩ c, b ∩ d, ha.inter hc, hb.inter hd, by
      ext x
      simp only [Set.mem_inter_iff]
      tauto⟩
  have hrect : ∀ s ∈ {s : Set Ω | ∃ a b, MeasurableSet[F q] a ∧
      MeasurableSet[R] b ∧ s = a ∩ b},
      ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, P[(u ∘ X) | F q] x ∂P := by
    intro s hs
    rcases hs with ⟨a, b, ha, hb, rfl⟩
    have hbm : MeasurableSet[mΩ] b := hR _ hb
    have ham : MeasurableSet[mΩ] a := (F.le q) _ ha
    let v : Ω → ℝ := b.indicator (fun _ => 1)
    have hvmeas : Measurable[R] v := measurable_const.indicator hb
    have hvbound : ∀ x, |v x| ≤ 1 := by
      intro x
      by_cases hx : x ∈ b <;> simp [v, hx]
    have hvmeasm : Measurable[mΩ] v := hvmeas.mono hR le_rfl
    have hfvint : Integrable (fun x => (u ∘ X) x * v x) P := by
      refine hfint.mul_bdd (c := 1) hvmeasm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hvbound x
    have hgvint : Integrable (fun x => P[(u ∘ X) | F q] x * v x) P := by
      refine hgint.mul_bdd (c := 1) hvmeasm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hvbound x
    have hfac := hfactor v hvmeas hvbound
    have hvint : Integrable v P := by
      refine ⟨hvmeasm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
      filter_upwards [] with x
      simpa only [Real.norm_eq_abs] using hvbound x
    have hpull : P[(fun x => P[(u ∘ X) | F q] x * v x) | F q] =ᵐ[P]
        fun x => P[(u ∘ X) | F q] x * P[v | F q] x :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hgvint hvint
    have hleft : ∫ x in a, (u ∘ X) x * v x ∂P =
        ∫ x in a, P[(u ∘ X) | F q] x * P[v | F q] x ∂P := by
      calc
        ∫ x in a, (u ∘ X) x * v x ∂P
            = ∫ x in a, P[(fun x => (u ∘ X) x * v x) | F q] x ∂P :=
          (setIntegral_condExp (F.le q) hfvint ha).symm
        _ = ∫ x in a, P[(u ∘ X) | F q] x * P[v | F q] x ∂P :=
          setIntegral_congr_ae (F.le q _ ha) (hfac.mono fun x hx _ => hx)
    have hright : ∫ x in a, P[(u ∘ X) | F q] x * v x ∂P =
        ∫ x in a, P[(u ∘ X) | F q] x * P[v | F q] x ∂P := by
      calc
        ∫ x in a, P[(u ∘ X) | F q] x * v x ∂P
            = ∫ x in a, P[(fun x => P[(u ∘ X) | F q] x * v x) | F q] x ∂P :=
          (setIntegral_condExp (F.le q) hgvint ha).symm
        _ = ∫ x in a, P[(u ∘ X) | F q] x * P[v | F q] x ∂P :=
          setIntegral_congr_ae (F.le q _ ha) (hpull.mono fun x hx _ => hx)
    have hv_prod : (fun x => (u ∘ X) x * v x) = b.indicator (u ∘ X) := by
      funext x
      by_cases hx : x ∈ b <;> simp [v, hx]
    have hg_prod : (fun x => P[(u ∘ X) | F q] x * v x) = b.indicator (P[(u ∘ X) | F q]) := by
      funext x
      by_cases hx : x ∈ b <;> simp [v, hx]
    calc
      ∫ x in a ∩ b, (u ∘ X) x ∂P = ∫ x in a, (u ∘ X) x * v x ∂P := by
        rw [show (fun x => (u ∘ X) x * v x) = b.indicator (u ∘ X) from hv_prod]
        exact (setIntegral_indicator hbm).symm
      _ = ∫ x in a, P[(u ∘ X) | F q] x * v x ∂P := hleft.trans hright.symm
      _ = ∫ x in a ∩ b, P[(u ∘ X) | F q] x ∂P := by
        rw [show (fun x => P[(u ∘ X) | F q] x * v x) = b.indicator (P[(u ∘ X) | F q]) from hg_prod]
        exact setIntegral_indicator hbm
  have htotal : ∫ x, (u ∘ X) x ∂P = ∫ x, P[(u ∘ X) | F q] x ∂P :=
    (integral_condExp (F.le q)).symm
  have hset : ∀ s, MeasurableSet[F q ⊔ R] s →
      ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, P[(u ∘ X) | F q] x ∂P := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, P[(u ∘ X) | F q] x ∂P)
      hgen hpi ?_ ?_ ?_ ?_ s hs
    · simp
    · intro t ht
      exact hrect t ht
    · intro t htm ih
      rw [setIntegral_compl (hjle _ htm) hfint, setIntegral_compl (hjle _ htm) hgint, ih, htotal]
    · intro fs hd hfm ih
      have hfm' : ∀ i, MeasurableSet[mΩ] (fs i) := fun i => hjle _ (hfm i)
      have hI1 : IntegrableOn (u ∘ X) (⋃ i, fs i) P := hfint.integrableOn
      have hI2 : IntegrableOn (P[(u ∘ X) | F q]) (⋃ i, fs i) P := hgint.integrableOn
      rw [integral_iUnion hfm' hd hI1, integral_iUnion hfm' hd hI2]
      exact tsum_congr fun n => ih n
  have huniq := ae_eq_condExp_of_forall_setIntegral_eq hjle hfint
    (fun s _ _ => hgint.integrableOn)
    (fun s hs _ => (hset s hs).symm)
    hgm
  exact huniq.symm

private theorem condExp_const_mul_ae {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (m : MeasurableSpace Ω) (K : ℝ) (g : Ω → ℝ) :
    P[(fun x => K * g x) | m] =ᵐ[P] fun x => K * P[g | m] x :=
  condExp_smul (μ := P) K g m

private theorem earlierReveal_unit
    {Ω A V : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Level mΩ) (hUsual : UsualProjectionFiltration P F)
    (hDeparture : DepartureProjectionJointTerminalVersionStatement)
    (n : ℕ) (τ : Fin n → Level) (ξ : Fin n → Ω → A) (X : Ω → V)
    (hξ : ∀ i, Measurable (ξ i)) (hX : Measurable[mΩ] X)
    (u : V → ℝ) (hu : Measurable u) (huBound : ∀ y, |u y| ≤ 1)
    (hFactor : ∀ (q : Level) (v : Ω → ℝ),
      Measurable[sideRevealField τ ξ q] v → (∀ x, |v x| ≤ 1) →
      P[(fun x => u (X x) * v x) | F q] =ᵐ[P]
        (fun x => P[(u ∘ X) | F q] x * P[v | F q] x))
    (q : Level) :
    P[(u ∘ X) | augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q] =ᵐ[P]
      P[(u ∘ X) | F q] := by
  classical
  have hfmeas : Measurable[mΩ] (u ∘ X) := hu.comp hX
  have hfint : Integrable (u ∘ X) P := by
    refine ⟨hfmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using huBound (X x)
  have hNle (r : Level) : MeasurableSpace.generateFrom {E : Set Ω | P E = 0} ≤ F r := by
    apply MeasurableSpace.generateFrom_le
    intro E hE
    exact hUsual.2.2 r E hE
  have hcompleteAt (r : Level) :
      (F r ⊔ sideRevealField τ ξ r) ⊔ MeasurableSpace.generateFrom {E : Set Ω | P E = 0}
        = F r ⊔ sideRevealField τ ξ r :=
    sup_eq_left.mpr (le_trans (hNle r) le_sup_left)
  have hRle (r : Level) : sideRevealField τ ξ r ≤ mΩ := by
    unfold sideRevealField
    apply iSup_le
    intro i
    exact (hξ i.1).comap_le
  have hJoin (r : Level) :
      P[(u ∘ X) | F r ⊔ sideRevealField τ ξ r] =ᵐ[P] P[(u ∘ X) | F r] :=
    condExp_sup_of_factorization F (sideRevealField τ ξ r) (hRle r) r X u hX hu huBound
      (hFactor r)
  have hJP : ∃ Vproj, JointProjectionVersion (Measure.dirac ()) P F
      (fun (_ : Unit) => (u ∘ X)) 1 Vproj := by
    refine hDeparture Unit Ω (Measure.dirac ()) P F hUsual (fun _ => (u ∘ X)) 1 zero_le_one ?_ ?_
    · exact hfmeas.comp measurable_snd
    · intro i
      exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using huBound (X x)
  obtain ⟨Vproj, hV⟩ := hJP
  rcases hV with ⟨hVmeas, hVbound, hVae⟩
  have hVunit :
      (∀ r, Vproj () r =ᵐ[P] P[(u ∘ X) | F r]) ∧
      ∀ᵐ x ∂P, ∀ r, ContinuousWithinAt (fun t => Vproj () t x) (Ici r) r := by
    simpa using hVae
  rcases hVunit with ⟨hVversion, hVcontinuous⟩
  have hVmeas' (r : Level) : Measurable (fun x => Vproj () r x) := by
    exact hVmeas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  by_cases htop : q = 1
  · have hAug :
        augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q
          = F q ⊔ sideRevealField τ ξ q := by
      simp [augmentedPast, htop, hcompleteAt]
    have hAugLe :
        augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q ≤ mΩ := by
      rw [hAug]
      exact sup_le (F.le q) (hRle q)
    have hFleAug : F q ≤ augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q := by
      rw [hAug]
      exact le_sup_left
    have hset : ∀ s, MeasurableSet[augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q] s →
        ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, P[(u ∘ X) | F q] x ∂P := by
      intro s hs
      rw [hAug] at hs
      calc
        ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, P[(u ∘ X) | F q ⊔ sideRevealField τ ξ q] x ∂P :=
          (setIntegral_condExp (sup_le (F.le q) (hRle q)) hfint hs).symm
        _ = ∫ x in s, P[(u ∘ X) | F q] x ∂P :=
          setIntegral_congr_ae (sup_le (F.le q) (hRle q) _ hs) ((hJoin q).mono fun x hx _ => hx)
    have huniq := ae_eq_condExp_of_forall_setIntegral_eq hAugLe hfint
      (fun s _ _ => (integrable_condExp : Integrable (P[(u ∘ X) | F q]) P).integrableOn)
      (fun s hs _ => (hset s hs).symm)
      ((stronglyMeasurable_condExp.mono hFleAug).aestronglyMeasurable)
    exact huniq.symm
  · have hqLe : q ≤ 1 := by
      rw [← Subtype.coe_le_coe]
      exact q.2.2
    have hqLt : q < (1 : Level) := lt_of_le_of_ne hqLe htop
    have hAug :
        augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q =
          ⨅ r : {r : Level // q < r}, F r.1 ⊔ sideRevealField τ ξ r.1 := by
      simp [augmentedPast, htop, hcompleteAt]
    let r : ℕ → Level := fun k =>
      ⟨(q : ℝ) + (1 - (q : ℝ)) * (1 / ((k : ℝ) + 1)), by
        constructor
        · exact add_nonneg q.2.1
            (mul_nonneg (sub_nonneg.mpr q.2.2) (le_of_lt (one_div_pos.mpr (by positivity))))
        · have hden : 0 < (k : ℝ) + 1 := by positivity
          have hden' : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
          have hinv : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one hden).2 hden'
          have hmul := mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr q.2.2)
          calc
            (q : ℝ) + (1 - (q : ℝ)) * (1 / ((k : ℝ) + 1)) ≤
                (q : ℝ) + (1 - (q : ℝ)) * 1 := by linarith
            _ = 1 := by ring⟩
    have hrReal : Tendsto (fun k : ℕ =>
        (q : ℝ) + (1 - (q : ℝ)) * (1 / ((k : ℝ) + 1))) atTop (𝓝 (q : ℝ)) := by
      have hlim := (tendsto_const_nhds (x := (q : ℝ))).add
        ((tendsto_const_nhds (x := 1 - (q : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [mul_zero, add_zero] at hlim
      exact hlim
    have hr : Tendsto r atTop (𝓝 q) := tendsto_subtype_rng.2 hrReal
    have hrin : Tendsto r atTop (𝓝[Ici q] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr
        (Filter.Eventually.of_forall fun k => show q ≤ r k from by
          change (q : ℝ) ≤ (q : ℝ) + (1 - (q : ℝ)) * (1 / ((k : ℝ) + 1))
          exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr q.2.2)
            (le_of_lt (one_div_pos.mpr (by positivity)))))
    have hrt (k : ℕ) : q < r k := by
      change (q : ℝ) < (q : ℝ) + (1 - (q : ℝ)) * (1 / ((k : ℝ) + 1))
      exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hqLt)
        (one_div_pos.mpr (by positivity)))
    have hAugLe :
        augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q ≤ mΩ := by
      rw [hAug]
      exact le_trans (iInf_le (fun t : {r : Level // q < r} => F t.1 ⊔ sideRevealField τ ξ t.1)
        ⟨1, hqLt⟩) (sup_le (F.le 1) (hRle 1))
    have hFleAug : F q ≤ augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q := by
      rw [hAug]
      apply le_iInf
      intro t
      exact (F.mono t.2.le).trans le_sup_left
    have hset : ∀ s, MeasurableSet[augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q] s →
        ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, P[(u ∘ X) | F q] x ∂P := by
      intro s hs
      have hsA : MeasurableSet[mΩ] s := hAugLe _ hs
      have hsInf : MeasurableSet[⨅ t : {r : Level // q < r}, F t.1 ⊔ sideRevealField τ ξ t.1] s := by
        rw [← hAug]
        exact hs
      have hsAt (k : ℕ) : MeasurableSet[F (r k) ⊔ sideRevealField τ ξ (r k)] s :=
        MeasurableSpace.measurableSet_iInf.mp hsInf ⟨r k, hrt k⟩
      have hIntAt (k : ℕ) :
          ∫ x in s, (u ∘ X) x ∂P = ∫ x in s, Vproj () (r k) x ∂P := by
        have hAmbient : MeasurableSet[mΩ] s :=
          (sup_le (F.le (r k)) (hRle (r k))) _ (hsAt k)
        calc
          ∫ x in s, (u ∘ X) x ∂P
              = ∫ x in s, P[(u ∘ X) | F (r k) ⊔ sideRevealField τ ξ (r k)] x ∂P :=
            (setIntegral_condExp (sup_le (F.le (r k)) (hRle (r k))) hfint (hsAt k)).symm
          _ = ∫ x in s, P[(u ∘ X) | F (r k)] x ∂P :=
            setIntegral_congr_ae hAmbient ((hJoin (r k)).mono fun x hx _ => hx)
          _ = ∫ x in s, Vproj () (r k) x ∂P :=
            setIntegral_congr_ae hAmbient ((hVversion (r k)).symm.mono fun x hx _ => hx)
      let seqf : ℕ → Ω → ℝ := fun k x => s.indicator (fun y => Vproj () (r k) y) x
      let limf : Ω → ℝ := s.indicator (fun x => P[(u ∘ X) | F q] x)
      have hseqMeas (k : ℕ) : AEStronglyMeasurable (seqf k) P := by
        exact ((hVmeas' (r k)).indicator hsA).aestronglyMeasurable
      have hseqBound : ∃ C, ∀ᶠ k in atTop, ∀ᵐ x ∂P, ‖seqf k x‖ ≤ C := by
        refine ⟨1, Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun x => ?_⟩
        by_cases hx : x ∈ s
        · simpa [seqf, Set.indicator_of_mem hx, Real.norm_eq_abs] using hVbound () (r k) x
        · simp [seqf, Set.indicator_of_notMem hx]
      have hseqLim : ∀ᵐ x ∂P, Tendsto (fun k => seqf k x) atTop (𝓝 (limf x)) := by
        filter_upwards [hVcontinuous, (show ∀ᵐ x ∂P,
          (∀ k, Vproj () (r k) x = P[(u ∘ X) | F (r k)] x) ∧
            Vproj () q x = P[(u ∘ X) | F q] x from by
              have hseq : ∀ᵐ x ∂P, ∀ k,
                  Vproj () (r k) x = P[(u ∘ X) | F (r k)] x := by
                rw [ae_all_iff]
                intro k
                exact hVversion (r k)
              filter_upwards [hseq, hVversion q] with x hx hq
              exact ⟨hx, hq⟩)] with x hpath heq
        have ht := (hpath q).tendsto.comp hrin
        rw [heq.2] at ht
        by_cases hx : x ∈ s
        · have e1 : (fun k => seqf k x) = fun k => Vproj () (r k) x :=
            funext fun k => Set.indicator_of_mem hx _
          have e2 : limf x = P[(u ∘ X) | F q] x := Set.indicator_of_mem hx _
          rw [e1, e2]
          exact ht
        · simp [seqf, limf, Set.indicator_of_notMem hx]
      have hDCT : Tendsto (fun k => ∫ x, seqf k x ∂P) atTop (𝓝 (∫ x, limf x ∂P)) :=
        tendsto_integral_filter_of_norm_le_const (μ := P)
          (Filter.Eventually.of_forall hseqMeas)
          hseqBound hseqLim
      have hLimSet : ∫ x, limf x ∂P = ∫ x in s, P[(u ∘ X) | F q] x ∂P :=
        integral_indicator hsA
      have hConst : Tendsto (fun _ : ℕ => ∫ x in s, (u ∘ X) x ∂P) atTop
          (𝓝 (∫ x in s, (u ∘ X) x ∂P)) := tendsto_const_nhds
      have hConstSeq : Tendsto (fun k => ∫ x, seqf k x ∂P) atTop
          (𝓝 (∫ x in s, (u ∘ X) x ∂P)) := by
        apply hConst.congr'
        filter_upwards [] with k
        rw [integral_indicator hsA]
        exact hIntAt k
      have hEq := tendsto_nhds_unique hConstSeq hDCT
      exact hEq.trans hLimSet
    have huniq := ae_eq_condExp_of_forall_setIntegral_eq hAugLe hfint
      (fun s _ _ => (integrable_condExp : Integrable (P[(u ∘ X) | F q]) P).integrableOn)
      (fun s hs _ => (hset s hs).symm)
      ((stronglyMeasurable_condExp.mono hFleAug).aestronglyMeasurable)
    exact huniq.symm

public theorem W.K_II_rule_2a_6ab2889243f3.main :
    MarkedLimitStatement → DepartureProjectionJointTerminalVersionStatement →
      ReceivingRuleEarlierRevealPreservesLawStatement := by
  intro _hMarked hDeparture
  intro Ω A V mΩ mA mV P hP F hUsual n τ ξ X hξ hX
  dsimp only
  intro hFactor q u hu hBound
  classical
  rcases hBound with ⟨C, hC⟩
  let K : ℝ := |C| + 1
  let u₀ : V → ℝ := fun y => u y / K
  have hK : 0 < K := by dsimp [K]; positivity
  have hu₀ : Measurable u₀ := hu.div_const K
  have hu₀Bound : ∀ y, |u₀ y| ≤ 1 := by
    intro y
    have hle : |u y| ≤ |C| := (hC y).trans (le_abs_self C)
    dsimp [u₀]
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one hK).2 (by dsimp [K]; linarith)
  have hFactor₀ : ∀ (r : Level) (v : Ω → ℝ),
      Measurable[sideRevealField τ ξ r] v → (∀ x, |v x| ≤ 1) →
      P[(fun x => u₀ (X x) * v x) | F r] =ᵐ[P]
        (fun x => P[(u₀ ∘ X) | F r] x * P[v | F r] x) := by
    intro r v hv hvb
    exact hFactor r u₀ v hu₀ hv hu₀Bound hvb
  have hnorm := earlierReveal_unit F hUsual hDeparture n τ ξ X hξ hX
    u₀ hu₀ hu₀Bound hFactor₀ q
  have hu_eq : u ∘ X = fun x => K * (u₀ ∘ X) x := by
    funext x
    simp only [Function.comp_apply, u₀]
    field_simp
  have hcongr (m : MeasurableSpace Ω) :
      P[(u ∘ X) | m] =ᵐ[P] P[(fun x => K * (u₀ ∘ X) x) | m] :=
    condExp_congr_ae (Eventually.of_forall fun x => congrFun hu_eq x)
  have hscaled : (fun x => K * P[(u₀ ∘ X) | augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q] x)
      =ᵐ[P] (fun x => K * P[(u₀ ∘ X) | F q] x) :=
    hnorm.mono fun x hx => by simp only [hx]
  calc
    P[(u ∘ X) | augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q]
        =ᵐ[P] P[(fun x => K * (u₀ ∘ X) x) | augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q] :=
          hcongr _
    _ =ᵐ[P] fun x => K * P[(u₀ ∘ X) | augmentedPast P (fun r => F r ⊔ sideRevealField τ ξ r) q] x :=
          condExp_const_mul_ae _ K (u₀ ∘ X)
    _ =ᵐ[P] fun x => K * P[(u₀ ∘ X) | F q] x := hscaled
    _ =ᵐ[P] P[(fun x => K * (u₀ ∘ X) x) | F q] := (condExp_const_mul_ae (F q) K (u₀ ∘ X)).symm
    _ =ᵐ[P] P[(u ∘ X) | F q] := (hcongr (F q)).symm

end SKUpper
