import Subtree.Comparison
import Mathlib.Tactic.IntervalCases

/-! All six exceptions below 17, in the range where the matching fits. -/
namespace Subtree

/-- At n = 8,12,16, the star takes D=3 and the matching takes D=-1. -/
def corrected (n k : ℕ) : Shape :=
  if n = 8 ∨ n = 12 ∨ n = 16 then
    if delta n k = 3 then .star else if delta n k = -1 then .match4 else phase n k
  else phase n k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem small_scores {n k : ℕ}
    (hn : 8 ≤ n) (hu : n ≤ 16) (hk : 3 ≤ k) (hle : k ≤ n) :
    Wins n k (corrected n k) := by
  interval_cases n <;> interval_cases k <;> unfold Wins <;> decide +kernel

theorem corrected_scores {n k : ℕ} (hn : 8 ≤ n) (hk : 3 ≤ k) (hle : k ≤ n) :
    Wins n k (corrected n k) := by
  by_cases hu : n ≤ 16
  · exact small_scores hn hu hk hle
  · rw [corrected,if_neg (by omega)]
    exact strict_scores (by omega) hk hle

theorem exceptions {n k : ℕ} :
    corrected n k ≠ phase n k ↔
      (n,k) = (8,6) ∨ (n,k) = (8,7) ∨ (n,k) = (12,9) ∨
      (n,k) = (12,10) ∨ (n,k) = (16,12) ∨ (n,k) = (16,13) := by
  simp only [corrected,phase,delta,Prod.mk.injEq]
  split_ifs <;> simp <;> omega

end Subtree
