import Subtree.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Asymptotic analysis of each inclusion-exclusion term at bounded offset.
All statements are for a fixed integer offset and arbitrary integer sequences
satisfying that offset, with the host order tending to infinity. -/

open Filter Topology
noncomputable section
namespace Subtree

structure Slice (n k : ℕ → ℕ) (D : ℤ) : Prop where
  grows : Tendsto n atTop atTop
  offset : ∀ j, 3*((n j : ℤ)+1)-4*k j = D

namespace Slice
variable {n k : ℕ → ℕ} {D : ℤ} (h : Slice n k D)

include h
lemma grows_k : Tendsto k atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.grows.eventually (eventually_ge_atTop (4*b+D.natAbs))] with j hj
  have := h.offset j
  omega

lemma valid : ∀ᶠ j in atTop, 2 ≤ k j ∧ k j ≤ n j := by
  filter_upwards [h.grows_k.eventually (eventually_ge_atTop 2),
    h.grows.eventually (eventually_ge_atTop (3+D.natAbs))] with j hk hn
  have := h.offset j
  omega

lemma offset_real (j : ℕ) : 3*((n j : ℝ)+1)-4*k j = D := by
  exact_mod_cast h.offset j

lemma inv_n : Tendsto (fun j => (n j : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.grows)

lemma ratio : Tendsto (fun j => (k j:ℝ) / n j) atTop (𝓝 (3/4)) := by
  have ht := (h.inv_n.const_mul ((3-(D:ℝ))/4)).const_add (3/4)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [h.grows.eventually (eventually_ge_atTop 1)] with j hj
  have hn : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  field_simp
  linarith [h.offset_real j]

lemma shifted_n (v : ℕ) :
    Tendsto (fun j => ((n j:ℝ)-v) / n j) atTop (𝓝 1) := by
  have ht := (h.inv_n.const_mul (v:ℝ)).const_sub 1
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [h.grows.eventually (eventually_ge_atTop 1)] with j hj
  have hn : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  field_simp

lemma shifted (v : ℕ) :
    Tendsto (fun j => ((k j:ℝ)-v) / ((n j:ℝ)-v)) atTop (𝓝 (3/4)) := by
  have ht := (h.ratio.sub (h.inv_n.const_mul (v:ℝ))).div (h.shifted_n v) one_ne_zero
  rw [mul_zero,sub_zero,div_one] at ht
  apply ht.congr'
  filter_upwards [h.grows.eventually (eventually_ge_atTop 1)] with j hj
  have hn : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  simp only [Pi.div_apply]
  rw [← div_eq_mul_inv,← sub_div,div_div_div_cancel_right₀ hn]

end Slice
end Subtree
