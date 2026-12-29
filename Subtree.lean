import Subtree.Main
import Subtree.Small
import Subtree.Trees
import Subtree.Tie

/-! The main result is Subtree.four_extremal_phases in Subtree/Main.lean.
Here is its extension to every order where all eleven patterns fit. -/

namespace Subtree

theorem all_orders (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)
    (hn : 8 ≤ Fintype.card V) (hk : 3 ≤ k) (hle : k ≤ Fintype.card V) :
    UniquePhase V k (corrected (Fintype.card V) k) :=
  optimize hn hk hle (corrected_scores hn hk hle)

end Subtree
