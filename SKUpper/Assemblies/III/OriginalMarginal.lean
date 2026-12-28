module
public import SKUpper.Statements.III.PruneToLabelSpan
public import SKUpper.Statements.III.MatchLabelledAncestorLevels

public section
namespace SKUpper

theorem originalMarginal_of_deps :
    PruneToLabelSpanStatement → MatchLabelledAncestorLevelsStatement → OriginalMarginalStatement := by
  intro prune matchLevels m k R hR G A hk hMeets
  obtain ⟨H, hSpan, hLaw⟩ := prune k A hk
  exact (matchLevels m k R hR hk G H (fun i j => (hMeets i j).trans (hSpan i j).symm)).trans
    (hLaw m R hR)

end SKUpper
