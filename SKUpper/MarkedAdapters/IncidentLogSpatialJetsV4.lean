module
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical NNReal Topology
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.IncidentSpatial
open private bondEnergyLinear energyPotential energyPotential_derivatives dyadicEnergyPotential
  gridMass_antitone gridMass energyAffine rowPotential_eq_energyPotential from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

def SpatialLogJetsV4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (K : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ K

namespace SpatialLogJetsV4
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f h : E → ℝ} {K B : ℝ}

theorem mono (hf : SpatialLogJetsV4 f K) (le : K ≤ B) : SpatialLogJetsV4 f B :=
  ⟨hf.1,fun r hr hr' x => (hf.2 r hr hr' x).trans le⟩

theorem add (hf : SpatialLogJetsV4 f K) (hh : SpatialLogJetsV4 h B) : SpatialLogJetsV4 (fun x => f x+h x) (K+B) := by
  refine ⟨hf.1.add hh.1,fun r hr hr' x => ?_⟩
  change ‖iteratedFDeriv ℝ r (f+h) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.1.of_le (by exact_mod_cast hr')).contDiffAt)
    ((hh.1.of_le (by exact_mod_cast hr')).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 _ hr hr' x) (hh.2 _ hr hr' x))

theorem sub (hf : SpatialLogJetsV4 f K) (hh : SpatialLogJetsV4 h B) : SpatialLogJetsV4 (fun x => f x-h x) (K+B) := by
  refine ⟨hf.1.sub hh.1,fun r hr hr' x => ?_⟩
  change ‖iteratedFDeriv ℝ r (f-h) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.1.of_le (by exact_mod_cast hr')).contDiffAt)
    ((hh.1.of_le (by exact_mod_cast hr')).contDiffAt)]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 _ hr hr' x) (hh.2 _ hr hr' x))

theorem scale (hf : SpatialLogJetsV4 f K) (a : ℝ) : SpatialLogJetsV4 (fun x => a*f x) (|a| * K) := by
  refine ⟨contDiff_const.mul hf.1,fun r hr hr' x => ?_⟩
  change ‖iteratedFDeriv ℝ r (fun x => a • f x) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hf.1.of_le (by exact_mod_cast hr')).contDiffAt),norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 _ hr hr' x) (abs_nonneg a)

theorem const (c : ℝ) : SpatialLogJetsV4 (fun _ : E => c) 0 := by
  refine ⟨contDiff_const,fun r hr _ x => ?_⟩
  cases r with
  | zero => omega
  | succ r => simp [iteratedFDeriv_succ_const]

end SpatialLogJetsV4

theorem rowPotential_disorderJetsV4 {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Level) (x : Fin m → ℝ), SpatialLogJetsV4
      (fun g : EuclideanSpace ℝ (Edge m) => rowPotential R (WithLp.ofLp g) a x) C := by
  let B := finiteStateSpatialJetBound (Configuration m) m
  let L := bondEnergyLinear R
  let C := B 1 * ‖L‖ + B 2 * ‖L‖^2
  have hB (r : ℕ) : 0 ≤ B r := finiteStateSpatialJetBound_nonneg _ _ _
  refine ⟨C,add_nonneg (mul_nonneg (hB _) (norm_nonneg _)) (mul_nonneg (hB _) (sq_nonneg _)),?_⟩
  intro a x
  let U := energyPotential R a
  let V := dyadicEnergyPotential R a
  let H := WithLp.toLp 2 (rowEnergy R 0 x)
  have hs := energyPotential_derivatives R hc a
  have hb (r : ℕ) (hr : 1 ≤ r) (i) (y) : ‖iteratedFDeriv ℝ r (V i) y‖ ≤ B r :=
    norm_finiteStateCascade_jet_le_uniform _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _)
      (Paper.parisiCDF_le_one R.μ _) (gridMass_antitone R a _) _ _ r hr y
  have lim (r : ℕ) (hr : 1 ≤ r) (h₂ : r ≤ 2) (y) : ‖iteratedFDeriv ℝ r U y‖ ≤ B r := by
    interval_cases r
    · rw [norm_iteratedFDeriv_one]
      have h := ((tendstoLocallyUniformlyOn_univ.mpr hs.2.1).tendsto_at (mem_univ y)).norm
      exact le_of_tendsto h (.of_forall fun i => by simpa only [norm_iteratedFDeriv_one] using hb 1 le_rfl i y)
    · rw [show 2 = 1+1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have hLip (i : ℕ) : LipschitzWith (B 2).toNNReal (fderiv ℝ (V i)) := by
        apply lipschitz_fderiv_of_secondJet_bound _ (contDiff_finiteStateGaussianTerminalCascade
          _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _) _ (hB 2)
        exact hb 2 (by decide) i
      have conv (z) := (tendstoLocallyUniformlyOn_univ.mpr hs.2.1).tendsto_at (mem_univ z)
      have hLipU : LipschitzWith (B 2).toNNReal (fderiv ℝ U) := by
        apply lipschitzWith_iff_dist_le_mul.mpr
        intro v w
        exact le_of_tendsto ((conv v).dist (conv w)) (.of_forall fun i => (hLip i).dist_le_mul v w)
      simpa only [Real.coe_toNNReal _ (hB 2)] using norm_fderiv_le_of_lipschitz ℝ hLipU (x₀ := y)
  have eq : (fun g : EuclideanSpace ℝ (Edge m) => rowPotential R (WithLp.ofLp g) a x) =
      (fun y => U (H+y)) ∘ L := by funext g; rw [rowPotential_eq_energyPotential,energyAffine]; rfl
  rw [eq]
  have smooth : ContDiff ℝ 2 (fun y => U (H+y)) := hs.1.comp (contDiff_const.add contDiff_id)
  refine ⟨smooth.comp L.contDiff,fun r hr h₂ g => ?_⟩
  rw [L.iteratedFDeriv_comp_right smooth g (by exact_mod_cast h₂)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [iteratedFDeriv_comp_add_left]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right (lim r hr h₂ _) (pow_nonneg (norm_nonneg L) _)).trans
  interval_cases r
  · simpa only [pow_one] using le_add_of_nonneg_right (a := B 1*‖L‖) (mul_nonneg (hB 2) (sq_nonneg ‖L‖))
  · exact le_add_of_nonneg_left (mul_nonneg (hB 1) (norm_nonneg L))

end SKUpper.Marked.IncidentSpatial
