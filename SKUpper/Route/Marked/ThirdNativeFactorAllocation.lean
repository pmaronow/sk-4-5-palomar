module
public import SKUpper.Route.Marked.ThirdNativeSingleLow
public import SKUpper.Route.Marked.ThirdNativeIndependent

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def allocatedIndices {I : Type*} [DecidableEq I] (pay : Fin 3 → I) (t : I) : List (Fin 3) :=
  [0,1,2].filter fun j => decide (pay j = t)

def allocatedRoster {I A : Type*} [DecidableEq I] (pay : Fin 3 → I) (t : I)
    (p : Fin 3 → A) (color : Fin 3 → Fin 2) (high : Fin 2 → List A) (c : Fin 2) : List A :=
  ((allocatedIndices pay t).filter fun i => decide (color i = c)).map p ++ high c

private theorem indices_triple_or_single {I : Type*} [DecidableEq I] (pay : Fin 3 → I) :
    (∃ t, ∀ j, pay j = t) ∨ ∃ i, ∀ j, pay j = pay i → j = i := by
  by_cases h : pay 0 = pay 1
  · by_cases g : pay 1 = pay 2
    · exact Or.inl ⟨pay 2, fun j => by fin_cases j <;> simp [h,g]⟩
    · exact Or.inr ⟨2,fun j => by fin_cases j <;> simp [h,g]⟩
  · by_cases g : pay 0 = pay 2
    · exact Or.inr ⟨1,fun j => by fin_cases j <;> simp [← g,h]⟩
    · exact Or.inr ⟨0,fun j => by fin_cases j <;> simp [Ne.symm h,Ne.symm g]⟩

private theorem indices_singleton {I : Type*} [DecidableEq I] (pay : Fin 3 → I) (i : Fin 3)
    (h : ∀ j, pay j = pay i → j = i) : allocatedIndices pay (pay i) = [i] := by
  have hy (j : Fin 3) : decide (pay j = pay i) = decide (j = i) := by
    have he : pay j = pay i ↔ j = i := ⟨h _,fun e => congrArg pay e⟩
    simp only [he]
  simp only [allocatedIndices,hy]
  fin_cases i <;> decide

def scalarFactorValue (D : Trial) {k : ℕ} (H : HistoryTree k) (P : Fin 2 → List (Fin k × Fin k)) : ℝ :=
  originalTestValue D (sourceFace 0 0) H.original (fun σ =>
    pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))

theorem scalarFactor_abs_le_one {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} (H : HistoryTree k) (P : Fin 2 → List (Fin k × Fin k)) :
    |scalarFactorValue D H P| ≤ 1 := by
  unfold scalarFactorValue
  rw [zeroColors_product dom,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (colorMoment_pairs_abs_le_one D clock mass _ _)).trans
    (colorMoment_pairs_abs_le_one D clock mass _ _)

theorem allocatedFactors_low_or_threeChildren_of_cut {D : Trial}
    (payCut : TwoColorCutOn D)
    (unit : ∀ {k : ℕ} (H : HistoryTree k) (P : Fin 2 → List (Fin k × Fin k)),
      |scalarFactorValue D H P| ≤ 1)
    {I : Type} [Fintype I] [DecidableEq I] (k : I → ℕ) (H : ∀ t, HistoryTree (k t))
    (pay : Fin 3 → I) (p : ∀ t, Fin 3 → Fin (k t) × Fin (k t)) (color : Fin 3 → Fin 2)
    (high : ∀ t, Fin 2 → List (Fin (k t) × Fin (k t))) (z : Level)
    (distinct : ∀ i, (p (pay i) i).1 ≠ (p (pay i) i).2)
    (low : ∀ i, pairMeet (H (pay i)).original (p (pay i) i) = z)
    (higher : ∀ t c, ∀ e ∈ high t c, z < pairMeet (H t).original e)
    (size : ∀ t c, (allocatedRoster pay t (p t) color (high t) c).length ≤ 4) :
    let P := fun t => allocatedRoster pay t (p t) color (high t)
    |∏ t, scalarFactorValue D (H t) (P t)| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
      ∃ t, ThreeChildrenAt (H t).original.level (H t).original.tree z := by
  intro P
  by_cases hMany : ∃ t, ThreeChildrenAt (H t).original.level (H t).original.tree z
  · exact Or.inr hMany
  left
  have small (t : I) (hp : |scalarFactorValue D (H t) (P t)| ≤ cutCost D 8 * (varianceMap D z : ℝ)) :
      |∏ j, scalarFactorValue D (H j) (P j)| ≤ cutCost D 8 * (varianceMap D z : ℝ) := by
    rw [Finset.abs_prod,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    apply (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hp
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => unit _ _)
  rcases indices_triple_or_single pay with ⟨t,h⟩ | ⟨i,h⟩
  · have he : P t = threeColorRoster (p t) color (high t) := by
      funext c
      simp [P,allocatedRoster,threeColorRoster,allocatedIndices,h]
    refine small t ?_
    rw [he]
    apply (threeColors_or_threeChildren_of_cut payCut (H t) (p t) color (high t) z
      (fun i => h i ▸ distinct i) (fun i => h i ▸ low i) (higher t) (he ▸ size t)).resolve_right
    exact fun e => hMany ⟨t,e⟩
  · let t := pay i
    have he : P t = addColorPair (p t i) (color i) (high t) := by
      funext c
      by_cases hc : color i = c
      · subst c
        simp [P,t,allocatedRoster,indices_singleton pay i h,addColorPair]
      · simp [P,t,allocatedRoster,indices_singleton pay i h,addColorPair,hc,Ne.symm hc]
    have hs := size t (color i)
    change (P t (color i)).length ≤ 4 at hs
    rw [he] at hs
    simp [addColorPair] at hs
    have hz : pairMeet (H t).original (p t i) = z := low i
    refine small t ?_
    rw [he,← hz]
    apply (oneColor_or_threeChildren_of_cut payCut (H t) (p t i) (distinct i) (color i) (high t)
      (fun c e hr => hz ▸ higher t c e hr) (by omega)).resolve_right
    exact fun e => hMany ⟨t,hz ▸ e⟩

theorem allocatedFactors_low_or_threeChildren {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {I : Type} [Fintype I] [DecidableEq I] (k : I → ℕ) (H : ∀ t, HistoryTree (k t))
    (pay : Fin 3 → I) (p : ∀ t, Fin 3 → Fin (k t) × Fin (k t)) (color : Fin 3 → Fin 2)
    (high : ∀ t, Fin 2 → List (Fin (k t) × Fin (k t))) (z : Level)
    (distinct : ∀ i, (p (pay i) i).1 ≠ (p (pay i) i).2)
    (low : ∀ i, pairMeet (H (pay i)).original (p (pay i) i) = z)
    (higher : ∀ t c, ∀ e ∈ high t c, z < pairMeet (H t).original e)
    (size : ∀ t c, (allocatedRoster pay t (p t) color (high t) c).length ≤ 4) :
    let P := fun t => allocatedRoster pay t (p t) color (high t)
    |∏ t, scalarFactorValue D (H t) (P t)| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
      ∃ t, ThreeChildrenAt (H t).original.level (H t).original.tree z :=
  allocatedFactors_low_or_threeChildren_of_cut (zeroColors_pairs_abs_le_cut dom clock mass)
    (scalarFactor_abs_le_one dom clock mass) k H pay p color high z distinct low higher size

theorem allocatedEndpoint_low_or_threeChildren {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (endpoint : PhysicalSourceEndpointStatement) {I : Type} [Fintype I] [DecidableEq I]
    (k : I → ℕ) (H : ∀ t, HistoryTree (k t))
    (pay : Fin 3 → I) (p : ∀ t, Fin 3 → Fin (k t) × Fin (k t)) (color : Fin 3 → Fin 2)
    (high : ∀ t, Fin 2 → List (Fin (k t) × Fin (k t))) (z : Level)
    (distinct : ∀ i, (p (pay i) i).1 ≠ (p (pay i) i).2)
    (low : ∀ i, pairMeet (H (pay i)).original (p (pay i) i) = z)
    (higher : ∀ t c, ∀ e ∈ high t c, z < pairMeet (H t).original e)
    (size : ∀ t c, (allocatedRoster pay t (p t) color (high t) c).length ≤ 4)
    (f : ∀ t, SourceTest D (k t)) {R : ℝ} (hR : 0 ≤ R)
    (hread : ∀ σ : ∀ t, Fin (k t) → SourceSpin D,
      let δ := fun j => |restoredDefect D true z (σ (pay j) (p (pay j) j).1) (σ (pay j) (p (pay j) j).2)|
      |∏ t, f t (σ t)| ≤ R * (δ 0 * (δ 1 * δ 2))) :
    let P := fun t => allocatedRoster pay t (p t) color (high t)
    |∏ t, scalarFactorValue D (H t) (P t) * originalTestValue D (sourceFace 0 1) (H t).original (f t)| ≤
        (cutCost D 8 * (varianceMap D z : ℝ)) * (R * momentPower D z .overlap 3) ∨
      ∃ t, ThreeChildrenAt (H t).original.level (H t).original.tree z := by
  intro P
  apply (allocatedFactors_low_or_threeChildren dom clock mass k H pay p color high z
    distinct low higher size).imp_left
  intro hsc
  have hr := physical_product_three dom endpoint k H pay (fun j => (p (pay j) j).1)
    (fun j => (p (pay j) j).2) distinct f hR (by simpa only [Prod.mk.eta,low] using hread)
  dsimp only at hr
  simp only [Prod.mk.eta,low] at hr
  have hm : 0 ≤ momentPower D z .overlap 3 := MeasureTheory.integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  have he (a : ℝ) (ha : 0 ≤ a) : a ^ (1/3:ℝ) * (a ^ (1/3:ℝ) * a ^ (1/3:ℝ)) = a := by
    rw [← pow_three,← Real.rpow_natCast,← Real.rpow_mul ha]
    norm_num
  rw [he _ hm] at hr
  rw [Finset.prod_mul_distrib,abs_mul]
  exact mul_le_mul hsc hr (abs_nonneg _) ((abs_nonneg _).trans hsc)

end SKUpper.Route.MarkedHeat.ThirdNative
