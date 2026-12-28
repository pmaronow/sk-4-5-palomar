module
public import KScalarMovingMoments
public import SitesResponse
public import SpineWarp

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity SKRow.Schedule SKSharp.Scalar SKUpper

variable {O : Type} [Fintype O] {n : ℕ}
local instance : DecidableEq (Name O) := Classical.decEq _

def siteMarkMask (U : Labels) : Name O → Bool
  | .inl _ => false
  | .inr z => decide (z.1 ∈ U)

def siteMask (a b : O) (observe : Bool) (U : Labels) (z : Name O) : Bool :=
  (observe && keepPair (Sum.inl a) (Sum.inl b) z) || siteMarkMask U z

omit [Fintype O] in
theorem siteMarkMask_empty : siteMarkMask (O := O) ∅ = fun _ => false := by
  funext z
  cases z <;> simp [siteMarkMask]

omit [Fintype O] in
theorem siteMarkMask_singleton (i : ℕ) :
    siteMarkMask (O := O) {i} = keepPair (mark i false) (mark i true) := by
  funext z
  cases z with
  | inl a => simp [siteMarkMask,keepPair,mark]
  | inr z =>
    obtain ⟨j,c⟩ := z
    cases c <;> simp [siteMarkMask,keepPair,mark]

omit [Fintype O] in
theorem siteMarkMask_pair (i j : ℕ) :
    siteMarkMask (O := O) {i,j} = fun z => keepPair (mark i false) (mark i true) z ||
      keepPair (mark j false) (mark j true) z := by
  rw [←siteMarkMask_singleton,←siteMarkMask_singleton]
  funext z
  cases z <;> simp [siteMarkMask]

private theorem active_parts_disjoint (A : Labels) :
    Disjoint ((Finset.univ : Finset O).map ⟨Sum.inl,Sum.inl_injective⟩)
      (A.map ⟨(mark (O := O) · false),mark_injective false⟩) ∧
    Disjoint (((Finset.univ : Finset O).map ⟨Sum.inl,Sum.inl_injective⟩) ∪
      A.map ⟨(mark (O := O) · false),mark_injective false⟩)
      (A.map ⟨(mark (O := O) · true),mark_injective true⟩) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h₂
    cases hi
  · apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h₂
    rcases Finset.mem_union.mp h₁ with h|h
    · obtain ⟨a,_,ha⟩ := Finset.mem_map.mp h
      cases ha
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      exact Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj hj))

set_option maxHeartbeats 1100000 in
theorem active_product_siteMask (a b : O) (hab : a≠b) (observe : Bool) {A U : Labels} (hU : U⊆A)
    (z : Name O → Configuration 1) :
    ∏ x∈active A, selectedScalarFeature (siteMask a b observe U) x (z x) =
      lastPart (pair a b) observe U (fun x => z x 0) := by
  let F (x : Name O) := selectedScalarFeature (siteMask a b observe U) x (z x)
  change ∏ x∈active A,F x = _
  have hOld (o : O) : F (.inl o) =
      if observe && decide (o=a ∨ o=b) then Paper.spinSign (z (.inl o) 0) else 1 := by
    simp [F,selectedScalarFeature,siteMask,siteMarkMask,keepPair]
  have hMark (i : ℕ) (c : Bool) :
      F (mark i c) = if i∈U then Paper.spinSign (z (mark i c) 0) else 1 := by
    simp [F,selectedScalarFeature,siteMask,siteMarkMask,keepPair,mark]
  have hOldProd : (∏ o : O, F (.inl o)) =
      if observe then pair a b (fun o => z (.inl o) 0) else 1 := by
    cases observe with
    | false => simp [hOld]
    | true =>
      rw [show (∏ o : O,F (.inl o)) = ∏ o∈({a,b}:Finset O),F (.inl o) from
        (Finset.prod_subset (Finset.subset_univ _) (fun o _ ho => by
          have h : ¬(o=a ∨ o=b) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using ho
          simp [hOld,h])).symm]
      simp [Finset.prod_insert,hab,hOld,pair]
  have hMarkProd (c : Bool) : (∏ i∈A,F (mark i c)) = ∏ i∈U,Paper.spinSign (z (mark i c) 0) := by
    rw [← Finset.prod_subset hU (fun i _ hi => by simp [hMark,hi])]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hMark,ite_eq_left hi]
  unfold active
  rw [Finset.prod_union (active_parts_disjoint A).2,Finset.prod_union (active_parts_disjoint A).1]
  simp only [Finset.prod_map,Function.Embedding.coeFn_mk,hOldProd,hMarkProd,lastPart,lastPair]
  rw [mul_assoc,←Finset.prod_mul_distrib]

set_option maxHeartbeats 1200000 in
theorem m_pair_selected (Q : CompactRow n) (μ : Paper.ParisiMeasure) (a b : O) (hab : a≠b)
    (observe : Bool) {A U : Labels} (hU : U⊆A) (T : CompactTree (Name O))
    (ht : T.forward 0) (hl : T.labels=(active A).val) :
    Q.m μ (pair a b) observe U T =
      scalarSelected (Real.sqrt Q.scalarRate) (μ.map Q.levelClock) (siteMask a b observe U)
        (T.retimeClocks Q.levelClock) := by
  let β := Real.sqrt Q.scalarRate
  have hβ : 0<β := Real.sqrt_pos.mpr Q.scalarRate_pos
  let K := siteMask a b observe U
  let S := (shapeOf T).1
  let p := (shapeOf T).2
  have hModel : Q.scalarModel = scalarRestartSpinModel β hβ :=
    nativeScalar_model_eq β hβ Q.scalarModel (fun _ => (Real.sq_sqrt Q.scalarRate_pos.le).symm) (fun _ => rfl)
  have hS : (shapeLabels S).toFinset=active A := by
    have he := labels_realize S p
    rw [realize_shapeOf,hl] at he
    rw [← he,Finset.val_toFinset]
  have hN : (shapeLabels S).Nodup := by
    rw [←labels_realize S p,realize_shapeOf,hl]
    exact (active A).nodup
  have hP (σ : Outcome (Configuration 1) S) :
      scalarObservable (pair a b) observe U S p σ = tensor (selectedScalarFeature K) S σ := by
    rw [SKSharp.Scalar.tensor_eq_named_product _ _ _ hN,hS,active_product_siteMask a b hab observe hU]
    rfl
  change endpointValue Q.scalarModel (μ.map Q.levelClock) Q.floor Q.levelClock
    (scalarObservable (pair a b) observe U) T =
      scalarSelected β (μ.map Q.levelClock) K (T.retimeClocks Q.levelClock)
  rw [hModel]
  have he : CompactShape.realize S p = T := realize_shapeOf T
  have hpOrd : clockOrdered 0 S p := ht
  rw [←he,endpointValue_realize]
  calc
    _ = ∫ σ, tensor (selectedScalarFeature K) S σ
        ∂spinLaw (scalarRestartSpinModel β hβ) (μ.map Q.levelClock) Q.floor S
          (mapClocks Q.levelClock S (CompactShape.clip 0 S p)) := by
      exact integral_congr_ae (.of_forall hP)
    _ = _ := by
      have hNative := nativeScalarEndpoint_selectedProduct β hβ (μ.map Q.levelClock) Q.floor
        Q.levelClock Q.levelClock_mono Q.levelClock_zero K S p
      rw [endpointValue_realize,CompactShape.clip_eq S 0 p hpOrd,realize_mapClocks_retime] at hNative
      simpa only [CompactShape.clip_eq S 0 p hpOrd,scalarSelected,maskedScalarTree,scalarRootValue] using hNative

theorem scalarFactor_one_selected (Q : CompactRow n) (μ : Paper.ParisiMeasure) (a b : O) (hab : a≠b)
    (i : ℕ) (T : CompactTree (Name O)) (ht : T.forward 0) (hl : T.labels=(active {i}).val) :
    scalarFactor Q μ (pair a b) {i} T =
      scalarCovariance (Real.sqrt Q.scalarRate) (μ.map Q.levelClock)
        (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true))
        (T.retimeClocks Q.levelClock) := by
  unfold scalarFactor scalarCovariance
  rw [cumulant_one,m_pair_selected Q μ a b hab true (Finset.Subset.refl _) T ht hl,
    m_pair_selected Q μ a b hab true (Finset.empty_subset _) T ht hl,
    m_pair_selected Q μ a b hab false (Finset.Subset.refl _) T ht hl]
  have hm₁ : siteMask a b true {i} =
      fun z => keepPair (Sum.inl a) (Sum.inl b) z || keepPair (mark i false) (mark i true) z := by
    funext z
    simp [siteMask,siteMarkMask_singleton]
  have hm₂ : siteMask a b true ∅ = keepPair (Sum.inl a) (Sum.inl b) := by
    funext z
    simp [siteMask,siteMarkMask_empty]
  have hm₃ : siteMask a b false {i} = keepPair (mark i false) (mark i true) := by
    funext z
    simp [siteMask,siteMarkMask_singleton]
  rw [hm₁,hm₂,hm₃]

set_option maxHeartbeats 1500000 in
theorem scalarFactor_two_selected (Q : CompactRow n) (μ : Paper.ParisiMeasure) (a b : O) (hab : a≠b)
    (i j : ℕ) (hij : i≠j) (T : CompactTree (Name O)) (ht : T.forward 0) (hl : T.labels=(active {i,j}).val) :
    scalarFactor Q μ (pair a b) {i,j} T =
      scalarThreeConnected (Real.sqrt Q.scalarRate) (μ.map Q.levelClock)
        (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true))
        (keepPair (mark j false) (mark j true)) (T.retimeClocks Q.levelClock) := by
  let K₁ : Name O → Bool := keepPair (Sum.inl a) (Sum.inl b)
  let K₂ := keepPair (mark (O := O) i false) (mark i true)
  let K₃ := keepPair (mark (O := O) j false) (mark j true)
  have mi (h : Bool) := m_pair_selected Q μ a b hab h (show ({i}:Labels)⊆{i,j} by simp) T ht hl
  have mj (h : Bool) := m_pair_selected Q μ a b hab h (Finset.subset_insert i {j}) T ht hl
  have mz (h : Bool) := m_pair_selected Q μ a b hab h (Finset.empty_subset _) T ht hl
  have mij (h : Bool) := m_pair_selected Q μ a b hab h (Finset.Subset.refl {i,j}) T ht hl
  have m₀ : siteMask a b true ∅ = K₁ := by
    funext z
    simp [siteMask,siteMarkMask_empty,K₁]
  have m₁ (o : Bool) : siteMask a b o {i} = fun z => (o && K₁ z) || K₂ z := by
    funext z
    simp [siteMask,siteMarkMask_singleton,K₁,K₂]
  have m₂ (o : Bool) : siteMask a b o {j} = fun z => (o && K₁ z) || K₃ z := by
    funext z
    simp [siteMask,siteMarkMask_singleton,K₁,K₃]
  have m₁₂ (o : Bool) : siteMask a b o {i,j} = fun z => ((o && K₁ z) || K₂ z) || K₃ z := by
    funext z
    simp [siteMask,siteMarkMask_pair,K₁,K₂,K₃,Bool.or_assoc]
  unfold scalarFactor scalarThreeConnected
  rw [cumulant_two _ i j hij,cumulant_one,cumulant_one,mi true,mi false,mj true,mj false,mz true,mij true,mij false,
    m₀,m₁ true,m₁ false,m₂ true,m₂ false,m₁₂ true,m₁₂ false]
  simp only [Bool.true_and,Bool.false_and,Bool.false_or]
  change _ =
    scalarSelected _ _ (fun z => (K₁ z || K₂ z) || K₃ z) _ -
    scalarSelected _ _ K₁ _ * scalarSelected _ _ (fun z => K₂ z || K₃ z) _ -
    scalarSelected _ _ K₂ _ * scalarSelected _ _ (fun z => K₁ z || K₃ z) _ -
    scalarSelected _ _ (fun z => K₁ z || K₂ z) _ * scalarSelected _ _ K₃ _ +
    2*(scalarSelected _ _ K₁ _*scalarSelected _ _ K₂ _*scalarSelected _ _ K₃ _)
  ring

end
end SKSharp.Heat.Sites
