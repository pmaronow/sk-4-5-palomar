module
public import SX.EarlyLong.Statements.Pairing

@[expose] public section
open Filter Set MeasureTheory SKUpper
namespace SKSharp.EL
noncomputable section

theorem pairingWeighted_of_parts (version : PairingVersionStatement)
    (select : PairingSelectorStatement) (variation : PairingVariationStatement) :
    PairingWeightedStatement := by
  intro s η hη t b d hPair a ha haBV
  let ν := freeMeasure s.D
  let : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  obtain ⟨G,hG,hEq⟩ := version s η t b d hPair
  obtain ⟨S,hSi,hSb,hS⟩ := select η ν G d hG
  have hA : Integrable (fun z : Level × Level => a z.1 z.2 * G z.1 z.2) (η.prod ν) :=
    hG.2.1.bdd_mul (c := 1) ha.aestronglyMeasurable
      (.of_forall fun z => (Real.norm_eq_abs _).trans_le ((haBV z.1).2.1 z.2))
  have hTerm : Integrable (pathTerm s t b a) η := by
    apply hA.integral_prod_left.congr
    filter_upwards [hEq] with p hp
    exact integral_congr_ae (.of_forall fun z => congrArg (a p z * ·) (hp z))
  refine ⟨hTerm,?_⟩
  have hPrice : ∀ᵐ p ∂η, |pathTerm s t b a p| ≤ 2*S p := by
    filter_upwards [hS,hEq,hG.2.1.prod_right_ae] with p hSp hp hI
    unfold pathTerm
    simp_rw [← hp]
    exact variation ν (actualFree_atomless s.clock s.transport) (G p) (a p) (S p) hI (haBV p) hSp
  refine (integral_mono_ae hTerm.abs (hSi.const_mul 2) hPrice).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hSb (by norm_num)

theorem path_of_leaves (thermal : PairingThermalStatement) (score : PairingScoreStatement)
    (restore : PairingPrefixStatement) (scale : PairingScaleStatement)
    (diagonal : PairingDiagonalStatement) (version : PairingVersionStatement)
    (select : PairingSelectorStatement) (variation : PairingVariationStatement) :
    PathStatement := by
  intro β hβ R far _ _
  obtain ⟨A,k,hA,hk,hThermal⟩ := thermal β hβ
  obtain ⟨c,hc,hScale⟩ := scale β hβ A k hA hk
  refine ⟨c,hc,Eventually.of_forall fun _ x _ => ?_⟩
  obtain ⟨hT,hξ⟩ := hThermal x.s x.temp x.cmp.1
  obtain ⟨hRoot,hBudget⟩ := hScale x.s x.floor_eq
  refine ⟨⟨hT.1,hT.2.trans hRoot⟩,?_,?_⟩
  · intro a ha hab
    obtain ⟨hI,hY⟩ := score x.s a ha hab
    obtain ⟨hJ,hB⟩ := restore x.s a ha hab _ hξ hI
    exact ⟨hJ,hB.trans ((add_le_add (mul_le_mul_of_nonneg_left hY (by norm_num)) le_rfl).trans
      hBudget)⟩
  · intro C _ hFresh t b a ha hBV
    have hDom : x.η ≤ (freeMeasure x.s.D).restrict (cdfBand x.s.D x.i) :=
      x.dom.trans (Measure.restrict_mono (fun _ h => h.1.1) le_rfl)
    let : IsFiniteMeasure (freeMeasure x.s.D) := by unfold freeMeasure; infer_instance
    let : IsFiniteMeasure x.η := isFiniteMeasure_of_le _ (hDom.trans Measure.restrict_le_self)
    have hPrice := diagonal x.s.D x.i C x.η hFresh hDom x.mass (t.map fun y _ => y) (by
      cases t with
      | none => exact Or.inl rfl
      | some y => exact Or.inr (Or.inr (Or.inr ⟨y,rfl⟩)))
    have h := pairingWeighted_of_parts version select variation x.s x.η t b _ hPrice a ha hBV
    refine ⟨h.1,h.2.trans_eq ?_⟩
    unfold Site.M
    ring

end
end SKSharp.EL
