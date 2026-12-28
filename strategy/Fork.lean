module
public import Mathlib

@[expose] public section

namespace SKSharp.Fork

theorem crossing (k u P D₁ D₂ : ℝ) :
    (D₂ + 2*(k-1)*u*D₁ + k*(k-1)*u^2*P)
      - 2*(k-1)*u*(D₁ + k*u*P)
      + k*(k-1)*u^2*P = D₂ := by ring

theorem sameChild (a m h F : ℝ) (spin : h = 1 - a*m^2 - F) :
    (1 - (1-a)) - 2*F + (2-a)*F = a*h + a^2*m^2 := by rw [spin]; ring

theorem doubleCrossing (a m h w : ℝ) :
    let H := h + a*m^2
    let D := w + 2*a*m*h
    2 * (2*D^2) - 4*a * (2*(2*m*h*D + H*h^2)) + 2*a^2 * (12*m^2*h^2)
      = 4 * (w^2 - 2*a*h^3) := by
  dsimp
  ring

theorem massZero (a : ℝ) : 2*a^2 - 4*a*a + 2*a^2 = 0 := by ring

theorem lowerTriangle (d A h m D D' R : ℝ) :
    d * (d*h*D' - d*A*m*h*D) + d^2/2*A*(2*m*h)*D + R =
      d^2*h*D' + R := by ring

theorem jump (d m h w R : ℝ) :
    (d^2*h*(2*h^2 + 2*m*w) + R) - (d*m*(2*d*h*w) + R) =
      2*d^2*h^3 := by ring

end SKSharp.Fork
