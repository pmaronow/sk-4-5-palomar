module
public import SKUpper.Definitions.MarkedHistory
public import FourPapersCommon.ParisiCDFRight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace SKUpper.Marked

def upperRound : List Level → ℕ → Level → Level
  | [], n, q => Paper.parisiGridRound n q
  | a::ms, n, q => if q ≤ a then min a (upperRound ms n q) else upperRound ms n q

theorem upperRound_spec (ms : List Level) (n : ℕ) :
    Monotone (upperRound ms n) ∧ (∀ q, q ≤ upperRound ms n q ∧ upperRound ms n q ≤ Paper.parisiGridRound n q) ∧
    (∀ q ∈ ms, upperRound ms n q = q) ∧ (range (upperRound ms n)).Finite := by
  induction ms with
  | nil =>
    exact ⟨FourPapersCommon.monotone_parisiGridRound n,fun q => ⟨Paper.le_parisiGridRound n q,le_rfl⟩,
      fun _ h => False.elim (List.not_mem_nil h), Paper.finite_range_parisiGridRound n⟩
  | cons a ms ih =>
    obtain ⟨hm,hb,hf,hr⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hxy
      simp only [upperRound]
      by_cases hy : y ≤ a
      · simp only [hy, hxy.trans hy, ite_true]
        exact min_le_min_left _ (hm hxy)
      · rw [ite_eq_right hy]
        split_ifs
        · exact (min_le_right _ _).trans (hm hxy)
        · exact hm hxy
    · intro q
      simp only [upperRound]
      split_ifs with h
      · exact ⟨le_min h (hb q).1, (min_le_right _ _).trans (hb q).2⟩
      · exact hb q
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · simp [upperRound, min_eq_left (hb _).1]
      · simp only [upperRound, hf q h]
        split_ifs with h
        · exact min_eq_right h
        · rfl
    · apply (hr.insert a).subset
      rintro _ ⟨q,rfl⟩
      simp only [upperRound]
      split_ifs
      · rcases le_total a (upperRound ms n q) with ha | ha
        · simp [min_eq_left ha]
        · rw [min_eq_right ha]; exact Or.inr ⟨q,rfl⟩
      · exact Or.inr ⟨q,rfl⟩

def upperMesh (F : Set Level) (hF : F.Finite) : RetainedMesh F where
  round := upperRound (0::1::hF.toFinset.toList)
  measurable n := (upperRound_spec _ n).1.measurable
  monotone n := (upperRound_spec _ n).1
  finite n := (upperRound_spec _ n).2.2.2
  zero n := (upperRound_spec _ n).2.2.1 _ (by simp)
  one n := (upperRound_spec _ n).2.2.1 _ (by simp)
  retain n q h := (upperRound_spec _ n).2.2.1 _ (by simp [h])
  uniform ε hε := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
    filter_upwards [ht] with n hn
    intro q
    obtain ⟨lo,hi⟩ := (upperRound_spec (0::1::hF.toFinset.toList) n).2.1 q
    rw [abs_of_nonneg (sub_nonneg.mpr (show (q : ℝ) ≤ _ from lo))]
    exact ((sub_le_sub_right (show (_ : ℝ) ≤ (Paper.parisiGridRound n q : ℝ) from hi) _).trans_lt (Paper.parisiGridRound_sub_lt_mesh n q)).le.trans
      (by simpa using hn.le)

theorem reflection_decreasing : Antitone unitInterval.symm := fun x y h => sub_le_sub_left (show (x : ℝ) ≤ y from h) 1

def lowerMesh (F : Set Level) (hF : F.Finite) : RetainedMesh F :=
  let M := upperMesh (unitInterval.symm '' F) (hF.image _)
  let rev := unitInterval.symm
  have hmono (n : ℕ) : Monotone (fun q => rev (M.round n (rev q))) :=
    fun _ _ h => reflection_decreasing (M.monotone n (reflection_decreasing h))
  { round := fun n q => rev (M.round n (rev q))
    measurable := fun n => (hmono n).measurable
    monotone := hmono
    finite := fun n => ((M.finite n).image rev).subset (by rintro _ ⟨q,rfl⟩; exact ⟨_,⟨_,rfl⟩,rfl⟩)
    zero := fun n => by simp [rev,M.one]
    one := fun n => by simp [rev,M.zero]
    retain := fun n q h => by rw [M.retain n _ ⟨q,h,rfl⟩]; exact unitInterval.symm_symm q
    uniform := fun ε hε => by
      filter_upwards [M.uniform ε hε] with n hn
      intro q
      have e := hn (rev q)
      change |1- (M.round n (rev q) : ℝ) - (q : ℝ)| ≤ ε
      change |(M.round n (rev q) : ℝ) - (1-q)| ≤ ε at e
      rwa [show 1-(M.round n (rev q) : ℝ)-(q : ℝ) = -((M.round n (rev q) : ℝ)-(1-q)) by ring, abs_neg] }

theorem retainedMeshExistence : RetainedMeshExistenceStatement := by
  intro F hF
  refine ⟨⟨lowerMesh F hF, ?_⟩, ⟨upperMesh F hF,fun n q => ((upperRound_spec _ n).2.1 q).1⟩⟩
  intro n q
  have h := ((upperRound_spec (0::1::(hF.image unitInterval.symm).toFinset.toList) n).2.1 (unitInterval.symm q)).1
  exact (reflection_decreasing h).trans (unitInterval.symm_symm q).le

end SKUpper.Marked
