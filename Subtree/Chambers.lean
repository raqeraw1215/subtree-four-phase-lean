import Subtree.Scale

/-! Positive-coefficient certificates. The tactic recomputes each polynomial
inside Lean from the actual signed table. No coefficients are imported. -/

namespace Subtree.Chambers
open Shape

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

local macro "positive_gap" : tactic =>
  `(tactic| (norm_num [score,formula,scaled,segment]; rw [← sub_pos]; ring_nf; positivity))

variable {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
include hx hy

/- Low orders. D ≥ 15 covers all k < 9 when n ≥ 17. -/
lemma low_paw : score .paw (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_triE : score .triE (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_match4 : score .match4 (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_cycle : score .cycle (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_path : score .path (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_fork : score .fork (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_clawE : score .clawE (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_pathE : score .pathE (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_twoP3 : score .twoP3 (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

lemma low_wedge2 : score .wedge2 (8+4*x+y) (3+3*x) < score .star (8+4*x+y) (3+3*x) := by
  positive_gap

/- A strict upper bound for each of the seven other templates on the
whole cone 8 ≤ k ≤ n. The average has the same number of adjacent pairs. -/
lemma bound_cycle :
    2 * score .cycle (8+x+y) (8+x) <
      score .paw (8+x+y) (8+x) + score .triE (8+x+y) (8+x) := by
  positive_gap

lemma bound_path :
    score .path (8+x+y) (8+x) <
      score .triE (8+x+y) (8+x) := by
  positive_gap

lemma bound_fork :
    2 * score .fork (8+x+y) (8+x) <
      score .paw (8+x+y) (8+x) + score .triE (8+x+y) (8+x) := by
  positive_gap

lemma bound_clawE :
    score .clawE (8+x+y) (8+x) <
      score .triE (8+x+y) (8+x) := by
  positive_gap

lemma bound_pathE :
    3 * score .pathE (8+x+y) (8+x) <
      2 * score .triE (8+x+y) (8+x) + score .match4 (8+x+y) (8+x) := by
  positive_gap

lemma bound_twoP3 :
    3 * score .twoP3 (8+x+y) (8+x) <
      2 * score .triE (8+x+y) (8+x) + score .match4 (8+x+y) (8+x) := by
  positive_gap

lemma bound_wedge2 :
    3 * score .wedge2 (8+x+y) (8+x) <
      score .triE (8+x+y) (8+x) + 2 * score .match4 (8+x+y) (8+x) := by
  positive_gap

/- Successive differences among the four surviving candidates. -/
lemma star_paw : score .paw (11+4*x+y) (8+3*x) < score .star (11+4*x+y) (8+3*x) := by
  positive_gap

lemma paw_tri : score .triE (11+4*x+y) (9+3*x) < score .paw (11+4*x+y) (9+3*x) := by
  positive_gap

lemma tri_match : score .match4 (11+4*x+y) (9+3*x) < score .triE (11+4*x+y) (9+3*x) := by
  positive_gap

lemma paw_star : score .star (9+4*x+y) (7+3*x+y) < score .paw (9+4*x+y) (7+3*x+y) := by
  positive_gap

lemma paw_star_three : score .star (20+4*x+y) (15+3*x+y) < score .paw (20+4*x+y) (15+3*x+y) := by
  positive_gap

lemma tri_paw : score .paw (12+4*x+y) (10+3*x+y) < score .triE (12+4*x+y) (10+3*x+y) := by
  positive_gap

lemma match_tri : score .triE (13+4*x+y) (11+3*x+y) < score .match4 (13+4*x+y) (11+3*x+y) := by
  positive_gap

lemma late_tri : score .triE (8+4*x+y) (8+3*x+y) < score .match4 (8+4*x+y) (8+3*x+y) := by
  positive_gap

lemma late_paw : score .paw (8+4*x+y) (8+3*x+y) < score .match4 (8+4*x+y) (8+3*x+y) := by
  positive_gap

lemma late_star : score .star (8+4*x+y) (8+3*x+y) < score .match4 (8+4*x+y) (8+3*x+y) := by
  positive_gap

omit hy in
lemma tri_match_neg_one : score .match4 (20+4*x) (16+3*x) < score .triE (20+4*x) (16+3*x) := by
  positive_gap

end Subtree.Chambers
