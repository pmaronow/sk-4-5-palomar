module
public import SKUpper.Native.StableRestTailFinite
public import SKUpper.Native.AffineRestartMesh
public import FRSB.ParisiMeasureTopology

public section

noncomputable section
open Filter Set QuantitativeFollowup SpinGlass.Targets
open scoped Topology

namespace SKUpper

theorem stableRestGridPotential_eq_nativeScheme (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (g : AnisotropicDisorder (stableRestSize D)) (a : Level) (k l : ℕ) (s : RSBScheme l)
    (hk : k ≠ 0) (hsize : k ≤ l + 1)
    (hq : ∀ i ≤ k, s.q (l + 1 - i) = (rowGridLevel a k i : ℝ))
    (hm : ∀ i < k, s.m (l - i) = Paper.parisiCDF D.profile.val (rowGridLevel a k (i + 1)))
    (x : Fin (stableRestSize D) → ℝ) :
    gridPotential (stableRestRestartRow D) (fun e => g ⟨e.val, e.property.le⟩) a k k x =
      anisotropicMeasureTailPotential (stableRestRow D ht) (Paper.parisiSchemeMeasure s) a
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  have ha : rowGridLevel a k k = a := by
    unfold rowGridLevel
    have hk₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [mul_div_cancel_right₀ _ hk₀, sub_sub_cancel]
    exact projIcc_of_mem _ a.property
  have hnode : s.q (l+2-(k+1)) = (a : ℝ) := by
    rw [show l+2-(k+1) = l+1-k by omega, hq k le_rfl, ha]
  rw [stableRestGridPotential_eq_tailScheme D ht g a k k l s le_rfl hsize hq hm,
    anisotropicMeasureTailPotential_scheme_eq_finite,
    anisotropicTailRecursion_constant_suffix (stableRestRow D ht) s a (k+1) (by omega)
      hnode.le (by omega) le_rfl,
    anisotropicTailRecursion_prefix_of_le (stableRestRow D ht) s a (by omega) hnode.ge]

theorem stableRestRowPotential_eq_native_of_mesh (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (g : AnisotropicDisorder (stableRestSize D)) (a : Level)
    (l : ℕ → ℕ) (s : (j : ℕ) → RSBScheme (l j))
    (hsize : ∀ j : ℕ, 2^j ≤ l j + 1)
    (hq : ∀ j : ℕ, ∀ i ≤ 2^j, (s j).q (l j + 1 - i) = (rowGridLevel a (2^j) i : ℝ))
    (hm : ∀ j : ℕ, ∀ i < 2^j,
      (s j).m (l j - i) = Paper.parisiCDF D.profile.val (rowGridLevel a (2^j) (i + 1)))
    (hweak : Tendsto (fun j => Paper.parisiSchemeMeasure (s j)) atTop (𝓝 D.profile.val))
    (x : Fin (stableRestSize D) → ℝ) :
    rowPotential (stableRestRestartRow D) (fun e => g ⟨e.val, e.property.le⟩) a x =
      anisotropicMeasureTailPotential (stableRestRow D ht) D.profile.val a
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  let R := stableRestRow D ht
  let P := anisotropicParameterPoint g (WithLp.toLp 2 x)
  have hCDF := (FRSB.tendsto_parisiCDFDistance_of_tendsto hweak).const_mul
    (anisotropicProfileStabilityConstant R)
  have hlim : Tendsto
      (fun j => anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure (s j)) a P)
      atTop (𝓝 (anisotropicMeasureTailPotential R D.profile.val a P)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [mul_zero] using hCDF)
    intro j
    simpa only [Real.norm_eq_abs] using
      anisotropicMeasureTailPotential_CDFDistance_abs_sub_le R
        (Paper.parisiSchemeMeasure (s j)) D.profile.val a P
  have hgrid (j : ℕ) :
      gridPotential (stableRestRestartRow D) (fun e => g ⟨e.val, e.property.le⟩) a (2^j) (2^j) x =
        anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure (s j)) a P :=
    stableRestGridPotential_eq_nativeScheme D ht g a (2^j) (l j) (s j)
      (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) (hsize j) (hq j) (hm j) x
  unfold rowPotential
  simp_rw [hgrid]
  exact hlim.limUnder_eq

theorem stableRestRowPotential_eq_native (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (g : AnisotropicDisorder (stableRestSize D)) (a : Level)
    (x : Fin (stableRestSize D) → ℝ) :
    rowPotential (stableRestRestartRow D) (fun e => g ⟨e.val, e.property.le⟩) a x =
      anisotropicMeasureTailPotential (stableRestRow D ht) D.profile.val a
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  have hk (j : ℕ) : 0 < (2 : ℕ)^j := pow_pos (by decide) j
  have hK : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact stableRestRowPotential_eq_native_of_mesh D ht g a
    (fun j => 2 * 2^j) (fun j => affineRestartScheme D.profile.val a (2^j) (hk j))
    (fun j => by omega)
    (fun j => affineRestartScheme_tail_node D.profile.val a (2^j) (hk j))
    (fun j => affineRestartScheme_tail_mass D.profile.val a (2^j) (hk j))
    (tendsto_affineRestartScheme D.profile.val a _ hK hk) x

end SKUpper
