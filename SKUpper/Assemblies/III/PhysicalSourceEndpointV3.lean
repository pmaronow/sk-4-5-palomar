module
public import SKUpper.Statements.III.PhysicalSourceEndpointV3
public import SKUpper.Assemblies.III.PhysicalSourceNativePairV3

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SKUpper
open QuantitativePaper

private theorem sourcePhysicalSpin_overlap_aux (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (σ τ : SourceSpin D) :
    (∑ i : Fin D.N, Paper.spinSign (sourcePhysicalSpin D color σ i) *
      Paper.spinSign (sourcePhysicalSpin D color τ i)) =
      (∑ i : Fin (D.N - 1),
        Paper.spinSign (σ ⟨i.val, by omega⟩) * Paper.spinSign (τ ⟨i.val, by omega⟩)) +
        Paper.spinSign (σ (probeSite D color)) * Paper.spinSign (τ (probeSite D color)) := by
  let n := D.N - 1
  have hn : n + 1 = D.N := by dsimp [n]; omega
  let e : Fin (n + 1) ≃ Fin D.N := finCongr hn
  let f : Fin D.N → ℝ := fun i =>
    Paper.spinSign (sourcePhysicalSpin D color σ i) *
      Paper.spinSign (sourcePhysicalSpin D color τ i)
  calc
    _ = ∑ i : Fin (n + 1), f (e i) := by
      symm
      exact Fintype.sum_equiv e (fun i => f (e i)) f (by intro i; rfl)
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        simp [f, e, finCongr, sourcePhysicalSpin, probeSite, n]
      · simp [f, e, finCongr, sourcePhysicalSpin, probeSite, n]

theorem sourcePhysicalSpin_overlap_endpoint (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (σ τ : SourceSpin D) :
    sourceFullOverlap D color σ τ =
      overlap D.N (sourcePhysicalSpin D color σ) (sourcePhysicalSpin D color τ) := by
  have hs := sourcePhysicalSpin_overlap_aux D hN color σ τ
  have hcast : ((D.N - 1 : ℕ) : ℝ) = (D.N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D.N), Nat.cast_one]
  simp only [overlap, sourceFullOverlap, sourceRestOverlap]
  rw [hs, hcast]
  have hN0 : (D.N : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.N ≠ 0)
  have hn0 : ((D.N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.N - 1 ≠ 0)
  have hNm1 : (D.N : ℝ) - 1 ≠ 0 := by rw [← hcast]; exact hn0
  simp only [sourceProbeFeature, probeSite]
  field_simp [hN0, hn0, hNm1]

theorem physicalSourceEndpointV3_of_deps :
    PhysicalSourceSpectatorTreeV3Statement → PhysicalSourceTreePairV3Statement →
    PhysicalSourceNativeForkV3Statement → PhysicalSourceEndpointStatement := by
  intro hSpectator hTree hNative D K tag hD l G hl color
  have hspins := hSpectator D K tag hD l G color
  refine ⟨sourcePhysicalSpin_overlap_endpoint D hD.2.1 color, hspins, ?_⟩
  intro i j hij
  let q := meetLevel G.level (G.labels i) (G.labels j)
  obtain ⟨hState, hArm⟩ := hNative D K tag hD q
  change (sourcePhysicalSpinsLaw D G color).map (fun spins => (spins i, spins j)) =
    (replicaLaw D q).map Prod.snd
  rw [hspins, hTree D K tag hD l G i j hij, replicaLaw_pair_eq_nativeFork]
  change (physicalSourceForkState D q).bind _ = _
  rw [hState]
  congr 1
  funext z
  rw [hArm z]

end SKUpper
