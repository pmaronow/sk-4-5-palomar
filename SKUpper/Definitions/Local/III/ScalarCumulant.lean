module
public import Mathlib

@[expose] public section
namespace SKUpper

def scalarThirdCumulant (f i j fi fj ij fij : ℝ) : ℝ :=
  fij - f * ij - i * fj - j * fi + 2 * f * i * j

end SKUpper
