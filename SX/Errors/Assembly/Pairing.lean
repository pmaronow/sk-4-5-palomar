module
public import SX.Errors.Statements.Pairing

public section
open MeasureTheory

namespace SKSharp

theorem errRootIntegral_of_parts (hp : ErrRootProductStatement) : ErrRootIntegralStatement := by
  intro X _ χ f g h A B hf hg hh hg₀ hh₀ ha hb hd
  have hprod := hp X χ g h hg hh hg₀ hh₀
  have hA : 0 ≤ A := (integral_nonneg_of_ae hg₀).trans ha
  refine ⟨hprod.mono' hf (hd.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz), ?_⟩
  rw [Real.sqrt_mul hA]
  exact (Energy.integral_abs_le_sqrt_mul hg hh hg₀ hh₀ hd).trans
    (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem errPairingTest_of_parts (hd : ErrRootDominationStatement)
    (hi : ErrRootIntegralStatement) : ErrPairingTestStatement := by
  intro X _ χ f u v A B hf hu hv he
  obtain ⟨g,hg,ha,hug⟩ := hu
  obtain ⟨h,hh,hb,hvh⟩ := hv
  exact hi X χ f g h A B hf hg hh (hug.mono fun _ hz => hz.1) (hvh.mono fun _ hz => hz.1)
    ha hb (hd X χ f u v g h hug hvh he)

theorem errPairing_of_parts (hd : ErrRootDominationStatement)
    (hp : ErrRootProductStatement) : ResidualPairingStatement :=
  errPairingTest_of_parts hd (errRootIntegral_of_parts hp)

end SKSharp
