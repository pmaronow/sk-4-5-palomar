module
public import UActualNearGeometry
public import SKUpper.Assemblies.IV.HeightBalanceProofV2
import all SKUpper.Assemblies.IV.HeightBalanceProofV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators Topology

namespace SKSharp
noncomputable section

open private var_list_le final_arith hull_length_sum_bounds from SKUpper.Assemblies.IV.HeightBalanceProofV2

set_option maxHeartbeats 1200000

theorem heightBalanceOnParts :
    ∀ (C k B : ℝ), 0 < C → 0 ≤ k → 0 < B →
      ∃ A > (0:ℝ),
        ∀ (D : Trial) (i : ℕ) (far H ξ : ℝ) (parts : List (Set Level)) (P : Level → ℝ),
          let v := bandValue D.s i
          let I := scalarNearBand D i far
          let J := ⋃ U ∈ parts, U
          let μ := scalarTestMeasure D J
          let χ := fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D
          let M := clockMass D.N D.β D.ρ
          let e := scalarPrimitiveError D P J
          0 < D.ρ → 0 < ξ → v ≤ 1 → ξ ≤ B*v → Real.sqrt ξ ≤ B*H →
          StrictMono (varianceMap D) → Continuous (varianceMap D) →
          HeightBandGeometryOn D I v B →
          (∀ U ∈ parts, MeasurableSet U ∧ IsIntervalPart U ∧ U ⊆ I) →
          parts.Pairwise (fun A B => Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, x ≤ y) →
          (parts.length : ℝ) ≤ B*(1 + v/H + v/Real.sqrt ξ) →
          (∀ U ∈ parts, ∀ x ∈ U, ∀ y ∈ U, x ≤ y →
            ξ/8*((y:ℝ)-x) ≤ |scalarDisplacement D y - scalarDisplacement D x|) →
          ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2*v →
          Integrable χ (freeMeasure D) →
          Integrable (fun q => |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)|) μ →
          BddAbove (range fun p => |P p|) → eVariationOn P univ < ⊤ →
          IntervalFamilyPriceOn D i C k →
          integratedVariance D μ ≤ A * logSize D.N ^ k *
            ((1+v/Real.sqrt ξ+v/H)/(M*v) +
              M^(-(2/3 : ℝ)) * (ξ^(-(1/3 : ℝ))*e^(2/9 : ℝ) +
                v^(-(1/3 : ℝ))*(scalarPrimitiveBV P/ξ)^(2/3 : ℝ))) := by
  intro C k B hC _hk hB
  refine ⟨C * ((B + 1) + 4 * (16 * (2 * B * (B + 1)) + 1) ^ 2 + (B + 1) ^ 2 + 16),
    by positivity, ?_⟩
  intro D i far H ξ parts P v I J μ χ M e hDρ hρ hv1 hρv hsH hmono hcont hgeo hParts hOrdered hLenParts
    hSlope hband hχ hfi hPb hPv hprice

  have hv0 : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le hρ hρv) hB.le
  have hH0 : 0 < H := pos_of_mul_pos_right (lt_of_lt_of_le (Real.sqrt_pos.2 hρ) hsH) hB.le
  have hM0 : 0 < M := by
    show 0 < clockMass D.N D.β D.ρ
    unfold clockMass fieldSpeed
    have h1 : (0 : ℝ) < D.N := Nat.cast_pos.2 D.positiveSize
    have h2 := D.positiveBeta
    positivity
  have hLk : 0 ≤ logSize D.N ^ k := by
    apply Real.rpow_nonneg
    unfold logSize
    have : 0 ≤ Real.log (2 + (D.N : ℝ)) := Real.log_nonneg (by have := D.N.cast_nonneg (α := ℝ); linarith)
    linarith
  let L := parts
  have hLmeas : ∀ A ∈ L, MeasurableSet A := fun A hA => (hParts A hA).1
  have hLint : ∀ A ∈ L, IsIntervalPart A := fun A hA => (hParts A hA).2.1
  have hLpw : L.Pairwise (fun A B => Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, x ≤ y) := hOrdered
  have hLord : L.Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ y) := hLpw.imp (fun h => h.2)
  have hJL : J = ⋃ A ∈ L, A := rfl
  have hJI : ∀ p ∈ J, p ∈ I := by
    intro p hp
    obtain ⟨A,hA,hpA⟩ := Set.mem_iUnion₂.mp hp
    exact (hParts A hA).2.2 hpA
  set n := L.length with hn

  have hφm : Measurable (varianceMap D) := hcont.measurable
  have hJmeas : MeasurableSet J := by
    rw [hJL]
    exact MeasurableSet.biUnion (s := {A | A ∈ L}) L.finite_toSet.countable
      (fun A hA => hLmeas A hA)
  set W := varianceMap D ⁻¹' J ∩ physicalInterior with hW
  have hWmeas : MeasurableSet W := by
    refine (hφm hJmeas).inter ?_
    show MeasurableSet ({q : Level | 0 < (q : ℝ)} ∩ {q : Level | (q : ℝ) < 1})
    exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hμW : μ = (freeMeasure D).restrict W := rfl
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure μ := by rw [hμW]; infer_instance
  have hWband : W ⊆ cdfBand D i := by
    intro q hq
    obtain ⟨q', hq', hqq⟩ := hJI _ hq.1
    rw [hmono.injective hqq] at hq'
    exact hq'.1
  have hμband : μ ≤ (freeMeasure D).restrict (cdfBand D i) := by
    rw [hμW]; exact Measure.restrict_mono hWband le_rfl
  have hμmass : μ.real univ ≤ 2 * v := by
    refine le_trans ?_ hband
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hμband univ)
  have hχμ : Integrable χ μ := hχ.mono_measure (by rw [hμW]; exact Measure.restrict_le_self)
  have hχ0 : ∀ q, 0 ≤ χ q := fun q => integral_nonneg (fun z => sq_nonneg _)

  have hfm := hfi.aestronglyMeasurable
  set g := hfm.mk _ with hgdef
  have hgm : Measurable g := hfm.stronglyMeasurable_mk.measurable
  have hfg := hfm.ae_eq_mk
  have he0 : 0 ≤ e := integral_nonneg (fun q => abs_nonneg _)
  have hge : ∫ q, g q ∂μ = e := (integral_congr_ae hfg).symm
  have hgi : Integrable g μ := hfi.congr hfg
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hfg] with q hq
    exact (abs_nonneg _).trans_eq hq
  set thr := ξ * e ^ (1/3 : ℝ) with hthr
  have hthr0 : 0 ≤ thr := mul_nonneg hρ.le (Real.rpow_nonneg he0 _)
  set Sle := {q | g q ≤ thr} with hSle
  have hSlem : MeasurableSet Sle := measurableSet_le hgm measurable_const

  let E : Fin n → Set Level := fun j => varianceMap D ⁻¹' L[j.1] ∩ Sle
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    (hφm (hLmeas _ (List.getElem_mem _))).inter hSlem
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    have hd : Disjoint L[a.1] L[b.1] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact (List.pairwise_iff_getElem.1 hLpw _ _ a.2 b.2 h).1
      · exact (List.pairwise_iff_getElem.1 hLpw _ _ b.2 a.2 h).1.symm
    exact Disjoint.mono inter_subset_left inter_subset_left (hd.preimage _)
  let Sset : Set Level → Set ℝ := fun A =>
    {r | ∃ p ∈ A, |scalarDisplacement D p - P p| ≤ thr ∧ (p : ℝ) = r}
  have hSbdd : ∀ A, BddAbove (Sset A) ∧ BddBelow (Sset A) := by
    intro A
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · rintro r ⟨p, -, -, rfl⟩; exact p.2.2
    · rintro r ⟨p, -, -, rfl⟩; exact p.2.1
  have hVfin : ∀ A, eVariationOn P A ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top hPv.ne (eVariationOn.mono P (subset_univ A))
  have hPdiff : ∀ A, ∀ x ∈ A, ∀ y ∈ A, |P y - P x| ≤ (eVariationOn P A).toReal := by
    intro A x hx y hy
    rw [← Real.dist_eq, dist_edist]
    exact ENNReal.toReal_mono (hVfin A) (eVariationOn.edist_le P hy hx)
  have hlen : ∀ A ∈ L, sInf (Sset A) ≤ sSup (Sset A) ∧
      sSup (Sset A) - sInf (Sset A) ≤ 8 / ξ * (2 * thr + (eVariationOn P A).toReal) := by
    intro A hA
    have hR0 : 0 ≤ 8 / ξ * (2 * thr + (eVariationOn P A).toReal) := by positivity
    rcases (Sset A).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Real.sSup_empty, Real.sInf_empty]; exact ⟨le_rfl, by simpa using hR0⟩
    refine ⟨csInf_le_csSup hne (hSbdd A).2 (hSbdd A).1, ?_⟩
    rw [sub_le_iff_le_add]
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, hyP, rfl⟩
    rw [← sub_le_iff_le_add, sub_le_comm]
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, hxP, rfl⟩
    rcases le_total x y with hxy | hxy
    · have h1 := hSlope A hA x hx y hy hxy
      have h2 := hPdiff A x hx y hy
      have h3 : |scalarDisplacement D y - scalarDisplacement D x| ≤
          2 * thr + (eVariationOn P A).toReal := by
        rw [show scalarDisplacement D y - scalarDisplacement D x =
          ((scalarDisplacement D y - P y) + (P y - P x)) -
            (scalarDisplacement D x - P x) by ring]
        exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by
          linarith only [hyP,hxP,h2]))
      have h4 : (y : ℝ) - x ≤ 8 / ξ * (2 * thr + (eVariationOn P A).toReal) := by
        calc (y : ℝ) - x = 8 / ξ * (ξ / 8 * ((y : ℝ) - x)) := by field_simp
          _ ≤ 8 / ξ * (2 * thr + (eVariationOn P A).toReal) := by gcongr; linarith
      linarith
    · have : (y : ℝ) ≤ x := hxy
      linarith

  have hdec : integratedVariance D μ =
      ∑ j, integratedVariance D (μ.restrict (E j)) + integratedVariance D (μ.restrict Sleᶜ) := by
    have h1 : integratedVariance D μ = ∫ q in Sle, χ q ∂μ + ∫ q in Sleᶜ, χ q ∂μ :=
      (integral_add_compl hSlem hχμ).symm
    have h2 : μ.restrict Sle = μ.restrict (⋃ j, E j) := by
      rw [hμW, Measure.restrict_restrict hSlem,
        Measure.restrict_restrict (MeasurableSet.iUnion hEm)]
      congr 1
      ext q
      constructor
      · rintro ⟨hq1, hq2⟩
        refine ⟨?_, hq2⟩
        have hqJ : varianceMap D q ∈ ⋃ A ∈ L, A := hJL ▸ hq2.1
        simp only [mem_iUnion] at hqJ
        obtain ⟨A, hA, hqA⟩ := hqJ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hA
        exact mem_iUnion.2 ⟨⟨j, hj⟩, hqA, hq1⟩
      · rintro ⟨hU, hq2⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hU
        exact ⟨hj.2, hq2⟩
    have h3 : ∫ q in Sle, χ q ∂μ = ∑ j, ∫ q in E j, χ q ∂μ := by
      rw [h2]
      exact integral_iUnion_fintype hEm hEdisj (fun j => hχμ.integrableOn)
    rw [h1, h3]; rfl

  have hcond1 : ∀ j : Fin n, sInf (Sset L[j.1]) ≤ sSup (Sset L[j.1]) ∧
      μ.restrict (E j) ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (μ.restrict (E j)).restrict (BandIntervalAxis.coordinate D BandIntervalAxis.scalar ⁻¹'
        Icc (sInf (Sset L[j.1])) (sSup (Sset L[j.1]))) = μ.restrict (E j) := by
    intro j
    refine ⟨(hlen _ (List.getElem_mem _)).1, Measure.restrict_le_self.trans hμband, ?_⟩
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_restrict_iff' (hEm j)]
    filter_upwards [hfg] with q hq hqE
    have hmem : (varianceMap D q : ℝ) ∈ Sset L[j.1] :=
      ⟨varianceMap D q, hqE.1, hq.trans_le hqE.2, rfl⟩
    show (varianceMap D q : ℝ) ∈ Icc _ _
    exact ⟨csInf_le (hSbdd _).2 hmem, le_csSup (hSbdd _).1 hmem⟩
  have hP1 := (hprice BandIntervalAxis.scalar n (fun j => μ.restrict (E j))
    (fun j => sInf (Sset L[j.1])) (fun j => sSup (Sset L[j.1])) hcond1).2
  dsimp only at hP1

  set I' := (fun p : Level => (p : ℝ)) '' I with hI'
  have hI'bdd : BddAbove I' ∧ BddBelow I' := by
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · rintro r ⟨p, -, rfl⟩; exact p.2.2
    · rintro r ⟨p, -, rfl⟩; exact p.2.1
  have hlohi : sInf I' ≤ sSup I' ∧ sSup I' - sInf I' ≤ B * v := by
    rcases I'.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Real.sSup_empty, Real.sInf_empty]
      exact ⟨le_rfl, by rw [sub_zero]; positivity⟩
    · refine ⟨csInf_le_csSup hne hI'bdd.2 hI'bdd.1, ?_⟩
      have := hgeo.2.2.1
      unfold cutHullWidth at this
      split_ifs at this with h
      · exact absurd h hne.ne_empty
      · exact this
  have hcond2 : ∀ _j : Fin 1, sInf I' ≤ sSup I' ∧
      μ.restrict Sleᶜ ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (μ.restrict Sleᶜ).restrict (BandIntervalAxis.coordinate D BandIntervalAxis.scalar ⁻¹'
        Icc (sInf I') (sSup I')) = μ.restrict Sleᶜ := by
    intro _
    refine ⟨hlohi.1, Measure.restrict_le_self.trans hμband, ?_⟩
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_restrict_of_ae
    have hae : ∀ᵐ q ∂μ, q ∈ W := ae_restrict_mem hWmeas
    filter_upwards [hae] with q hq
    have hmem : (varianceMap D q : ℝ) ∈ I' := ⟨varianceMap D q, hJI _ hq.1, rfl⟩
    show (varianceMap D q : ℝ) ∈ Icc _ _
    exact ⟨csInf_le hI'bdd.2 hmem, le_csSup hI'bdd.1 hmem⟩
  have hP2 := (hprice BandIntervalAxis.scalar 1 (fun _ => μ.restrict Sleᶜ)
    (fun _ => sInf I') (fun _ => sSup I') hcond2).2
  dsimp only at hP2

  have hac : (μ.restrict Sleᶜ).real univ ≤ e ^ (2/3 : ℝ) / ξ := by
    rw [measureReal_restrict_apply_univ]
    rcases he0.eq_or_lt with he | hepos
    · have hg0' : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hgi).1 (hge.trans he.symm)
      have hnull : μ {q | ¬ g q = 0} = 0 := ae_iff.1 hg0'
      have hz : μ Sleᶜ = 0 := by
        refine measure_mono_null (fun q hq => ?_) hnull
        have : thr < g q := not_le.1 (show ¬ g q ≤ thr from hq)
        show ¬ g q = 0
        intro h0
        rw [h0] at this
        exact absurd this (not_lt.2 hthr0)
      rw [Measure.real, hz, ENNReal.toReal_zero]
      positivity
    · have hthrpos : 0 < thr := mul_pos hρ (Real.rpow_pos_of_pos hepos _)
      have hmk := mul_meas_ge_le_integral_of_nonneg hg0 hgi thr
      have hsub : μ.real Sleᶜ ≤ μ.real {x | thr ≤ g x} :=
        measureReal_mono (fun q hq => le_of_lt (not_le.1 (show ¬ g q ≤ thr from hq)))
      have heq : thr * (e ^ (2/3 : ℝ) / ξ) = e := by
        calc thr * (e ^ (2/3 : ℝ) / ξ) = e ^ (1/3 : ℝ) * e ^ (2/3 : ℝ) := by
              rw [hthr]; field_simp
          _ = e := by rw [← Real.rpow_add hepos]; norm_num
      refine le_of_mul_le_mul_left ?_ hthrpos
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hsub hthr0).trans (hmk.trans hge.le)
  have hah : ∑ j : Fin n, (μ.restrict (E j)).real univ ≤ 2 * v := by
    simp_rw [measureReal_restrict_apply_univ]
    rw [← measureReal_iUnion_fintype hEdisj hEm]
    exact (measureReal_mono (subset_univ _)).trans hμmass
  have hVsum : ∑ j : Fin n, (eVariationOn P L[j.1]).toReal ≤ (eVariationOn P univ).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hVfin _)]
    apply ENNReal.toReal_mono hPv.ne
    rw [Fin.sum_univ_fun_getElem L (fun A => eVariationOn P A)]
    exact (var_list_le P L hLord).trans (eVariationOn.mono P (subset_univ _))
  let hullLength : Fin n → ℝ := fun j => sSup (Sset L[j.1]) - sInf (Sset L[j.1])
  let hullVariation : Fin n → ℝ := fun j => (eVariationOn P L[j.1]).toReal
  have hullLengthBound (j : Fin n) :
      0 ≤ hullLength j ∧ hullLength j ≤ 8 / ξ * (2 * thr + hullVariation j) := by
    obtain ⟨hlo, hhi⟩ := hlen L[j.1] (List.getElem_mem _)
    exact ⟨sub_nonneg.2 hlo, hhi⟩
  obtain ⟨hlh0, hlh⟩ := hull_length_sum_bounds hullLength hullVariation ξ thr
    (eVariationOn P univ).toReal hρ hullLengthBound hVsum
  have hah0 : 0 ≤ ∑ j : Fin n, (μ.restrict (E j)).real univ :=
    Finset.sum_nonneg (fun j _ => measureReal_nonneg)
  have hnI1 : (((Finset.univ : Finset (Fin n)).filter
      (fun j => μ.restrict (E j) ≠ 0)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hnI2 : (((Finset.univ : Finset (Fin 1)).filter
      (fun _ => μ.restrict Sleᶜ ≠ 0)).card : ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hnB : (n : ℝ) ≤ B * (1 + v / H + v / Real.sqrt ξ) :=
    hLenParts
  have hV0 : 0 ≤ (eVariationOn P univ).toReal := ENNReal.toReal_nonneg
  have hVBV : (eVariationOn P univ).toReal ≤ scalarPrimitiveBV P := by
    unfold scalarPrimitiveBV
    have : 0 ≤ sSup (range fun p => |P p|) :=
      Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact abs_nonneg _)
    exact le_add_of_nonneg_left this
  have hlc : ∑ _j : Fin 1, (sSup I' - sInf I') ≤ B * v := by
    rw [Fin.sum_univ_one]; exact hlohi.2
  have hlc0 : 0 ≤ ∑ _j : Fin 1, (sSup I' - sInf I') := by
    rw [Fin.sum_univ_one]; exact sub_nonneg.2 hlohi.1
  have hac' : ∑ _j : Fin 1, (μ.restrict Sleᶜ).real univ ≤ e ^ (2/3 : ℝ) / ξ := by
    rw [Fin.sum_univ_one]; exact hac
  have hac0 : 0 ≤ ∑ _j : Fin 1, (μ.restrict Sleᶜ).real univ :=
    Finset.sum_nonneg (fun j _ => measureReal_nonneg)
  have hIV : integratedVariance D μ ≤ ∑ j, integratedVariance D (μ.restrict (E j)) +
      ∑ _j : Fin 1, integratedVariance D (μ.restrict Sleᶜ) := by
    rw [hdec, Fin.sum_univ_one]
  exact final_arith C B (logSize D.N ^ k) M v ξ e (scalarPrimitiveBV P) H _ _ (n : ℝ)
    (eVariationOn P univ).toReal _ _ _ _ _ _ _ hC hB hLk hM0 hv0 hv1 hρ hρv hH0 hsH he0
    hV0 hVBV hnB hnI1 hnI2 hlh0 hlh hah0 hah hlc0 hlc hac0 hac' hP1 hP2 hIV

end
end SKSharp
