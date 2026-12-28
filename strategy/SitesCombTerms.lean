module
public import SitesMovingCost
public import HeatTwoStampedRun
public import KSitesPhysicalIntegrated

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section
open CompactShape CompactRow MarkedNames Cavity

variable {n : ℕ} {O : Type}

def combMark (A : Labels) : ℕ := if h : A.Nonempty then A.min' h else 0

theorem combMark_mem {A : Labels} (h : A.Nonempty) : combMark A ∈ A := by
  rw [combMark,dite_eq_left h]
  exact Finset.min'_mem A h

theorem combMark_single {A : Labels} (h : A.card=1) : A={combMark A} := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
  have hi : combMark ({i}:Labels) ∈ ({i}:Labels) := combMark_mem (Finset.singleton_nonempty _)
  rw [Finset.mem_singleton.mp hi]

theorem combMark_pair {A : Labels} (h : A.card=2) :
    let i := combMark A
    let j := combMark (A.erase i)
    i≠j ∧ A={i,j} := by
  intro i j
  have hi : i∈A := combMark_mem (Finset.card_pos.mp (by omega))
  have hCard : (A.erase i).card=1 := by rw [Finset.card_erase_of_mem hi,h]
  have hj : A.erase i={j} := combMark_single hCard
  have hj' : j∈A.erase i := hj.symm ▸ Finset.mem_singleton_self _
  exact ⟨(Finset.mem_erase.mp hj').1.symm,by rw [← Finset.insert_erase hi,hj]⟩

variable [Fintype O] (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n)
  (a b : O) (G : (O → Configuration D.N) → ℝ) (T : CompactTree (Name O)) (p : Level)

def combGateResponse (i j : ℕ) (x y : Bool) : ℝ :=
  gatedProductRun D ht Q G (pair a b) {i,j} p [pairClockGate i x,pairClockGate j y] T
    (if x && !y then marks j ++ marks i else marks i ++ marks j)

def combLinear (pool : Labels) : ℝ :=
  Q.alpha/2 * poolAverage pool 1 (fun A => linearResponseOff D ht Q G a b T (combMark A) p)

def combLinearTie (pool : Labels) : ℝ :=
  Q.alpha/2 * poolAverage pool 1 (fun A =>
    linearResponse D ht Q G (pair a b) T (combMark A)-
      linearResponseOff D ht Q G a b T (combMark A) p)

def combZeroCurrent (pool : Labels) : ℝ :=
  Q.alpha^2/8 * poolAverage pool 2 (fun A =>
    let i := combMark A
    let j := combMark (A.erase i)
    offResponse D ht Q a b G i j p T)

def combOneCurrent (pool : Labels) : ℝ :=
  Q.alpha^2/8 * poolAverage pool 2 (fun A =>
    let i := combMark A
    let j := combMark (A.erase i)
    combGateResponse D ht Q a b G T p i j false true+
      combGateResponse D ht Q a b G T p i j true false)

def combTwoCurrent (pool : Labels) : ℝ :=
  Q.alpha^2/8 * poolAverage pool 2 (fun A =>
    let i := combMark A
    let j := combMark (A.erase i)
    combGateResponse D ht Q a b G T p i j true true)

def combTaylorTerm (pool : Labels) (m : ℕ) : ℝ :=
  poolAverage pool m (fun A => (Q.alpha/2)^A.card * productResponse D ht Q G (pair a b) T A)/(m.factorial : ℝ)

def combCubic (pool : Labels) : ℝ := combTaylorTerm D ht Q a b G T pool 3

def combHigherResponse (pool : Labels) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r-3), combTaylorTerm D ht Q a b G T pool (4+k)

end
end SKSharp.Heat.Sites
