module
public import ShortThermalPrefixTensor
public import ShortThermalPrefixWeight
public import ShortThermalLeafSpine

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

theorem prefixTensor_congr_ae (D : Trial) (ht : 0 < D.ρ) (p : Level)
    {H G : NativeMarkedSample D → ℝ} (hHG : H =ᵐ[trialNativeLaw D ht] G)
    (F : FourNames → Configuration D.N → ℝ) (T : CompactForestShape FourNames) (r : forestClocks T) :
    prefixTensor D ht p H F T r = prefixTensor D ht p G F T r := by
  unfold prefixTensor
  apply integral_congr_ae
  filter_upwards [hHG] with ω hω
  rw [hω]

def prefixLeafForest (M : Multiset FourNames) (U Q P : List FourNames) : CompactForestShape FourNames :=
  .cons (twoSpineShape M (leafSideForest U) (leafSideForest Q)) (leafSideForest P)

def prefixLeafClocks (M : Multiset FourNames) (U Q P : List FourNames) (q u : Level) :
    forestClocks (prefixLeafForest M U Q P) :=
  (twoSpineClocks q u (leafSideClocks U) (leafSideClocks Q),leafSideClocks P)

theorem trialSideRead_optional_ae (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (F : FourNames → Configuration D.N → ℝ) (σ : FourNames → Option (Fin D.N)) (l : List FourNames)
    (hl : ∀ x ∈ l, F x = optionalSpin (σ x)) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      sideRead (trialCompleted D ht) D.profile.val p F (leafSideForest l) (leafSideClocks l) (trialState D ht p z) =
        physicalSideRead D p σ l (standardSKMarkedCompression z) := by
  let S := trialCompleted D ht
  let μ := D.profile.val
  let ν := trialNativeLaw D ht
  induction l with
  | nil => exact .of_forall fun z => sideRead_empty S μ p F _
  | cons a l ih =>
    have ha (z : NativeMarkedSample D) :
        terminalRead S μ p (F a) (trialState D ht p z) = terminalRead S μ p (optionalSpin (σ a)) (trialState D ht p z) := by
      rw [hl a List.mem_cons_self]
    have hopt := ((measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s).quasiMeasurePreserving.ae
      (terminalRead_optional S μ D.s p (σ a)))
    filter_upwards [hopt,ih (fun y hy => hl y (List.mem_cons_of_mem a hy))] with z hz hlz
    change terminalRead S μ p (optionalSpin (σ a)) (trialState D ht p z) = optionalNativeMean S μ p (σ a) z.1 at hz
    rw [show sideRead S μ p F (leafSideForest (a::l)) (leafSideClocks (a::l)) (trialState D ht p z) =
        terminalRead S μ p (F a) (trialState D ht p z) *
          sideRead S μ p F (leafSideForest l) (leafSideClocks l) (trialState D ht p z) from
      sideRead_cons_terminal S μ p F a (leafSideForest l) (leafSideClocks l) _]
    rw [ha,hz,optionalNativeMean_standard D ht p (σ a) z,hlz]
    rfl

theorem prefixTensor_leafSpine (D : Trial) (ht : 0 < D.ρ) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) (M : Multiset FourNames) (U Q P : List FourNames)
    (F : FourNames → Configuration D.N → ℝ) (σ : FourNames → Option (Fin D.N))
    (hU : ∀ x ∈ U, F x = optionalSpin (σ x)) (hQ : ∀ x ∈ Q, F x = optionalSpin (σ x))
    (hP : ∀ x ∈ P, F x = optionalSpin (σ x)) :
    prefixTensor D ht p (H ∘ standardSKMarkedCompression) F (prefixLeafForest M U Q P) (prefixLeafClocks M U Q P q u) =
      ∫ z, H z * physicalSideRead D p σ P z * physicalSideRead D q σ Q z * physicalSideRead D u σ U z *
        ((M.map (fun x => F x z.2)).prod) ∂physicalLaw D := by
  obtain ⟨W,hW,hWb,hHW⟩ := prefixWeightLift D ht p hH hC hHb
  rw [prefixTensor_congr_ae D ht p hHW.symm]
  have htens := threeSpine_forestKernel_prefix (trialCompleted D ht) D.profile.val D.s hpq hqu F M
    (leafSideForest U) (leafSideForest Q) (leafSideForest P) (leafSideClocks U) (leafSideClocks Q) (leafSideClocks P) hW hWb
  unfold prefixTensor
  change (∫ ω, W ω.1*(∫ r, forestTensor F (prefixLeafForest M U Q P) r ∂forestKernel (trialCompleted D ht) D.profile.val p
    (prefixLeafForest M U Q P) (prefixLeafClocks M U Q P q u) (trialState D ht p ω)) ∂trialNativeLaw D ht) = _
  refine htens.trans ?_
  let Ψ (z : Sample D) := H z * physicalSideRead D p σ P z * physicalSideRead D q σ Q z * physicalSideRead D u σ U z *
        ((M.map (fun x => F x z.2)).prod)
  have hΦ : Measurable Ψ := (((((hH.mono (vectorSpinPast_le _ _) le_rfl).mul
    (measurable_physicalSideRead D p σ P)).mul (measurable_physicalSideRead D q σ Q)).mul
    (measurable_physicalSideRead D u σ U)).mul ((measurable_of_finite (fun z : Configuration D.N =>
      (M.map (fun x => F x z)).prod)).comp measurable_snd))
  rw [← trialNativeLaw_compression D ht,integral_map measurable_standardSKMarkedCompression.aemeasurable hΦ.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hHW,trialSideRead_optional_ae D ht p F σ P hP,trialSideRead_optional_ae D ht q F σ Q hQ,
    trialSideRead_optional_ae D ht u F σ U hU] with z hz hp hq hu
  change W z.1 = H (standardSKMarkedCompression z) at hz
  dsimp only [Ψ]
  rw [hz,hp,hq,hu]
  rfl

def thermalSideCoordinate {n : ℕ} (left : FourNames) (i j : Fin n) (inserted : Bool) (x : FourNames) : Option (Fin n) :=
  if inserted = true ∧ (x.val=4 ∨ x.val=5) then some i else if x.val=left.val ∨ x.val=2 then some j else none

theorem thermalTensorFeature_optional {n : ℕ} {left : FourNames} (hl : left=0 ∨ left=3)
    (i j : Fin n) (inserted : Bool) (x : FourNames) :
    thermalTensorFeature left i j inserted x = optionalSpin (thermalSideCoordinate left i j inserted x) := by
  funext z
  rcases hl with rfl|rfl <;> cases inserted <;> fin_cases x <;> simp [thermalTensorFeature,thermalSideCoordinate,optionalSpin]

def prefixLeafMonomial (D : Trial) (p q u : Level) (H : Sample D → ℝ) (M : Multiset FourNames)
    (U Q P : List FourNames) (left : FourNames) (i j : Fin D.N) (inserted : Bool) : ℝ :=
  let σ := thermalSideCoordinate left i j inserted
  ∫ z, H z * physicalSideRead D p σ P z * physicalSideRead D q σ Q z * physicalSideRead D u σ U z *
    ((M.map (fun x => thermalTensorFeature left i j inserted x z.2)).prod) ∂physicalLaw D

theorem prefixLeafMoment (D : Trial) (ht : 0 < D.ρ) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) (M : Multiset FourNames) (U Q P : List FourNames)
    (r : Level) (hNames : forestShapeLabels (prefixLeafForest M U Q P) = thermalTensorLabels) :
    prefixPhysicalNamedResponse D ht p r (H ∘ standardSKMarkedCompression)
      (.fork p (realizeForest (prefixLeafForest M U Q P) (prefixLeafClocks M U Q P q u))) =
      (1/(D.N:ℝ))^2*(∑ i, ∑ j, (
        prefixLeafMonomial D p q u H M U Q P 0 i j true - prefixLeafMonomial D p q u H M U Q P 3 i j true -
          expectedSelfOverlap D r*(prefixLeafMonomial D p q u H M U Q P 0 i j false -
            prefixLeafMonomial D p q u H M U Q P 3 i j false))) := by
  have hHm : Measurable (H ∘ standardSKMarkedCompression) :=
    (hH.mono (vectorSpinPast_le _ _) le_rfl).comp measurable_standardSKMarkedCompression
  have hPres : MeasurePreserving (standardSKMarkedCompression (n := D.N)) (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  rw [prefixPhysicalNamedResponse_eq_tensors D ht p r hHm hC (hPres.quasiMeasurePreserving.ae hHb) _ _ hNames]
  have hR (left : FourNames) (hl : left=0 ∨ left=3) (i j : Fin D.N) (ins : Bool) :
      prefixTensor D ht p (H ∘ standardSKMarkedCompression) (thermalTensorFeature left i j ins)
        (prefixLeafForest M U Q P) (prefixLeafClocks M U Q P q u) = prefixLeafMonomial D p q u H M U Q P left i j ins :=
    prefixTensor_leafSpine D ht hpq hqu hH hC hHb M U Q P _ _
      (fun x _ => thermalTensorFeature_optional hl i j ins x)
      (fun x _ => thermalTensorFeature_optional hl i j ins x)
      (fun x _ => thermalTensorFeature_optional hl i j ins x)
  simp_rw [hR 0 (Or.inl rfl),hR 3 (Or.inr rfl)]

end
end SKSharp.Thermal
