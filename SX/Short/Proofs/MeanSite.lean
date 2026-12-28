module
public import SX.Short.Statements.MeanRest

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKUpper SKSharp.Heat CompactShape
open scoped Classical

private theorem original_const_site {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure) {O : Type}
    (c : ℝ) (T : CompactTree (MarkedNames.Name O)) :
    Sites.original Q μ (fun _ => c) T = c := by
  unfold Sites.original endpointValue
  have := spinLaw_probability Q.physicalModel μ Q.floor (shapeOf T).1
    (CompactShape.mapClocks id (shapeOf T).1
      (CompactShape.clip 0 (shapeOf T).1 (shapeOf T).2))
  simp only [integral_const, probReal_univ, one_smul]

private theorem siteError_const_site {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure) {O : Type}
    (T : CompactTree (MarkedNames.Name O)) :
    Sites.siteError Q μ (fun _ => 1) (fun _ => 1) T = Q.alpha / ((n:ℝ) + 1) := by
  have he : Sites.errorTest (O := O) Q (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
      = fun _ => Q.alpha / ((n:ℝ) + 1) := by
    funext w
    simp [Sites.errorTest]
  unfold Sites.siteError
  rw [he]
  exact original_const_site Q μ _ T

private theorem incidentVariance_site (D : Trial) (hN : 1 ≤ D.N) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) :
    0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β ^ 2 := by
  have h1 : (1:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hkey : incidentVariance D = (D.β ^ 2 * (1 - D.ρ)) * (((D.N:ℝ) - 1) / (D.N:ℝ)) := by
    unfold incidentVariance oldTime
    ring
  have hA : 0 ≤ ((D.N:ℝ) - 1) / (D.N:ℝ) := div_nonneg (by linarith) (by linarith)
  have hB : ((D.N:ℝ) - 1) / (D.N:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hC : 0 ≤ 1 - D.ρ := by linarith [hρ.2]
  have hD : 1 - D.ρ ≤ 1 := by linarith [hρ.1]
  have hb : 0 ≤ D.β ^ 2 := sq_nonneg _
  have hE : 0 ≤ D.β ^ 2 * (1 - D.ρ) := mul_nonneg hb hC
  have hF : D.β ^ 2 * (1 - D.ρ) ≤ D.β ^ 2 := mul_le_of_le_one_right hb hD
  rw [hkey]
  exact ⟨mul_nonneg hE hA, (mul_le_of_le_one_right hE hB).trans hF⟩

public theorem MeanSite : SKSharp.Mean.SiteStatement := by
  unfold SKSharp.Mean.SiteStatement
  intro hN s n x f p _hp _hS

  have hnorm := hN x.D f.m f.hm f.size f.ht f.hc x.geometry.2.2.1
  have halpha : f.Q.alpha = incidentVariance x.D := hnorm.2.2.2.2.2.2.1

  have hβ : x.D.β = s.β := x.time.2.1
  have hN1 : 1 ≤ x.D.N := by
    have := f.size
    omega
  have hNpos0 : 0 < x.D.N := by omega
  obtain ⟨-, hle⟩ := incidentVariance_site x.D hN1 f.ht
  have hNpos : (0:ℝ) < (x.D.N:ℝ) := by exact_mod_cast hNpos0
  have hcast : ((f.m:ℝ) + 1) = (x.D.N:ℝ) := by exact_mod_cast f.size.symm
  rw [siteError_const_site, halpha, hcast]
  rw [hβ] at hle
  exact div_le_div_of_nonneg_right hle hNpos.le

end SKSharp.Short.Proofs
