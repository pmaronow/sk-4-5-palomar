module
public import SKUpper.Definitions.Local.VI.ReservedThermalV3
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Assemblies.VI.ReservedNativePromotionMarksV7
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy

namespace SKUpper.Route

open Marked

theorem reservedThermalLeavesSeparate_of_contacts
    {k : ℕ} (G : OriginalTree k) (fresh : Fin k × Fin k) (i : Fin k)
    (distinct : fresh.1 ≠ fresh.2) (ne₁ : i ≠ fresh.1) (ne₂ : i ≠ fresh.2)
    (first : pairMeet G (i,fresh.1) ≤ pairMeet G fresh)
    (second : pairMeet G (i,fresh.2) ≤ pairMeet G fresh) :
    ReservedThermalLeavesSeparateV3 G fresh i := by
  let fork := commonFieldPath G.tree (G.labels fresh.1) (G.labels fresh.2)
  let d := observationCommonLevel G.tree (G.labels fresh.1) (G.labels fresh.2)
  obtain ⟨hf,hf₁,hf₂⟩ := Subdivision.commonFieldPath_geometryV7 G.tree
    (G.labels fresh.1) (G.labels fresh.2)
  refine ⟨distinct,ne₁,ne₂,d,hf,rfl,?_⟩
  intro j hj
  let p := commonFieldPath G.tree (G.labels i) (G.labels j)
  let e := observationCommonLevel G.tree (G.labels i) (G.labels j)
  obtain ⟨hp,_,hpj⟩ := Subdivision.commonFieldPath_geometryV7 G.tree (G.labels i) (G.labels j)
  have hjCases : j = fresh.1 ∨ j = fresh.2 := by simpa using hj
  have hForkJ : fork <+: terminalNode G.tree (G.labels j) := hjCases.elim (· ▸ hf₁) (· ▸ hf₂)
  have hTime : G.level e ≤ G.level d := by
    change pairMeet G (i,j) ≤ pairMeet G fresh
    rcases hjCases with rfl | rfl
    · exact first
    · exact second
  rcases List.prefix_or_prefix_of_prefix hForkJ hpj with ⟨tail,ePath⟩ | ⟨tail,ePath⟩
  · have hp' : fieldNodeDepth G.tree (fork ++ tail) = some e := ePath ▸ hp
    obtain ⟨d',hd',hle⟩ := fieldNodeDepth_prefix G.tree fork tail hp'
    have same : d' = d := Option.some.inj (hd'.symm.trans hf)
    have back : G.level d ≤ G.level e := G.schedule.1 (same ▸ hle)
    exact Or.inr ⟨tail,e,ePath.symm,hp,le_antisymm hTime back⟩
  · cases tail with
    | nil =>
      have he : fork = p := by simpa using ePath.symm
      have hdP : fieldNodeDepth G.tree p = some d := by rw [← he]; exact hf
      have de : e = d := Option.some.inj (hp.symm.trans hdP)
      exact Or.inr ⟨[],e,by simpa using he.symm,hp,congrArg G.level de⟩
    | cons step rest => exact Or.inl ⟨step,rest,ePath.symm⟩

private theorem meetLevel_three_lower {d : ℕ} (T : FiniteTerminalGenealogy d)
    (clock : ℕ → Level) (hclock : Antitone clock) (a b c : SpinAddress T) :
    min (meetLevel clock a b) (meetLevel clock b c) ≤ meetLevel clock a c := by
  induction T with
  | leaf =>
    exact min_le_left _ _
  | advance U ih => exact ih a b c
  | @fork d U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · exact ihU a b c
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hclock (Marked.observationCommonLevel_le_depthV3 U a c))
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans (hclock (Marked.observationCommonLevel_le_depthV3 V a c))
    · exact min_le_right _ _
    · exact ihV a b c

private theorem pairMeet_three_lower {k : ℕ} (G : OriginalTree k) (a b c : Fin k) :
    min (pairMeet G (a,b)) (pairMeet G (b,c)) ≤ pairMeet G (a,c) :=
  meetLevel_three_lower G.tree G.level G.schedule.1 (G.labels a) (G.labels b) (G.labels c)

private theorem pairMeet_flip {k : ℕ} (G : OriginalTree k) (a b : Fin k) :
    pairMeet G (a,b) = pairMeet G (b,a) := Marked.meetLevel_commV3 _ _ _ _

private theorem pairMeet_diag {k : ℕ} (G : OriginalTree k) (a : Fin k) :
    pairMeet G (a,a) = 1 := by
  rw [pairMeet,meetLevel,observationCommonLevel_self,G.schedule.2.1]

private theorem pairMeet_eq_lower {k : ℕ} (G : OriginalTree k) {a b c : Fin k}
    (h : pairMeet G (a,b) < pairMeet G (b,c)) :
    pairMeet G (a,c) = pairMeet G (a,b) := by
  have hl := pairMeet_three_lower G a b c
  rw [min_eq_left h.le] at hl
  have hr := pairMeet_three_lower G a c b
  rw [pairMeet_flip G c b] at hr
  exact (le_of_not_gt fun hh => (lt_min hh h).not_ge hr).antisymm hl

theorem thermalLeafContacts_of_strict_stem_contact
    {k : ℕ} (G : OriginalTree k) (fresh : Fin k × Fin k) (stem i : Fin k)
    (r : Level)
    (contact : pairMeet G (stem,fresh.1) < pairMeet G fresh)
    (after : pairMeet G fresh < r) (share : r ≤ pairMeet G (i,stem)) :
    i ≠ fresh.1 ∧ i ≠ fresh.2 ∧
      pairMeet G (i,fresh.1) = pairMeet G (stem,fresh.1) ∧
      pairMeet G (i,fresh.2) = pairMeet G (stem,fresh.1) := by
  let c := pairMeet G (stem,fresh.1)
  have c₂ : pairMeet G (stem,fresh.2) = c := pairMeet_eq_lower G contact
  have long : c < pairMeet G (stem,i) := by
    rw [pairMeet_flip G stem i]
    exact (contact.trans after).trans_le share
  have i₁ : pairMeet G (i,fresh.1) = c := by
    have le : pairMeet G (fresh.1,stem) < pairMeet G (stem,i) := by
      rw [pairMeet_flip G fresh.1 stem]
      exact long
    rw [pairMeet_flip G i fresh.1,pairMeet_eq_lower G le,pairMeet_flip G fresh.1 stem]
  have i₂ : pairMeet G (i,fresh.2) = c := by
    have le : pairMeet G (fresh.2,stem) < pairMeet G (stem,i) := by
      rw [pairMeet_flip G fresh.2 stem,c₂]
      exact long
    rw [pairMeet_flip G i fresh.2,pairMeet_eq_lower G le,pairMeet_flip G fresh.2 stem,c₂]
  have belowOne : c < 1 := contact.trans_le (pairMeet G fresh).property.2
  have ne₁ : i ≠ fresh.1 := by
    intro eq
    rw [eq,pairMeet_diag] at i₁
    exact belowOne.ne i₁.symm
  have ne₂ : i ≠ fresh.2 := by
    intro eq
    rw [eq,pairMeet_diag] at i₂
    exact belowOne.ne i₂.symm
  exact ⟨ne₁,ne₂,i₁,i₂⟩

theorem reservedThermalLeavesSeparate_of_strict_stem_contact
    {k : ℕ} (G : OriginalTree k) (fresh : Fin k × Fin k) (stem i : Fin k)
    (distinct : fresh.1 ≠ fresh.2) (r : Level)
    (contact : pairMeet G (stem,fresh.1) < pairMeet G fresh)
    (after : pairMeet G fresh < r) (share : r ≤ pairMeet G (i,stem)) :
    ReservedThermalLeavesSeparateV3 G fresh i := by
  obtain ⟨n₁,n₂,h₁,h₂⟩ := thermalLeafContacts_of_strict_stem_contact G fresh stem i r contact after share
  exact reservedThermalLeavesSeparate_of_contacts G fresh i distinct n₁ n₂
    (h₁.trans_le contact.le) (h₂.trans_le contact.le)

end SKUpper.Route
