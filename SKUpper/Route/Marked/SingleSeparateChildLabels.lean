module
public import SKUpper.Route.Marked.SingleSeparateChildScores

@[expose] public section
namespace SKUpper.Route.SingleSeparateChild

def labels {k : ℕ} : SingleSeparateChild k → List (Fin k)
  | .empty => []
  | .one j => [j]
  | .two l r => [l,r]

end SKUpper.Route.SingleSeparateChild
