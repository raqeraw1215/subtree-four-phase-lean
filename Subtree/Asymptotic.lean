import Subtree.Expansion
import Subtree.Motifs

/-! The fixed-offset limit for arbitrary fixed missing-edge patterns.
The actual vertices of the forbidden graphs may be embedded differently
in each host, and the two patterns need not have the same vertex type. -/

open Finset Filter Topology
noncomputable section
namespace Subtree

namespace Asymptotic

def contribution (n k r v c : ℕ) : ℝ :=
  (-1:ℝ)^r * c * (kernel n k r v : ℝ)

def signal (D : ℤ) (r v : ℕ) : ℝ :=
  3/8 * (2*(D:ℝ)*(if r = 2 ∧ v = 3 then 1 else 0) +
    (if r = 3 ∧ v = 4 then 1 else 0) + 9*(if r = 3 ∧ v = 3 then 1 else 0))

variable {n k : ℕ → ℕ} {D : ℤ}

lemma weighted_limit (h : Slice n k D) (p r v c : ℕ) (hr : p ≤ r) :
    Tendsto (fun j => (n j:ℝ)^p * contribution (n j) (k j) r v c) atTop
      (𝓝 (((-1:ℝ)^r*c)*((3/4)^v*(4/3)^r * 0^(r-p)))) := by
  apply (((h.kernel_expansion r v).limit.mul (h.inv_n.pow (r-p))).const_mul
    ((-1:ℝ)^r*c)).congr'
  filter_upwards [h.grows.eventually (eventually_ge_atTop 1)] with j hj
  have hn : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  have hp : (n j:ℝ)^r = (n j:ℝ)^p * (n j:ℝ)^(r-p) :=
    (pow_add _ _ _).symm.trans (by rw [Nat.add_sub_of_le hr]) |>.symm
  simp only [contribution,hp,inv_pow]
  field_simp

lemma high_limit (h : Slice n k D) (r v c : ℕ) (hr : 3 ≤ r) :
    Tendsto (fun j => (n j:ℝ)^3 * (contribution (n j) (k j) r v c -
      contribution (n j) (k j) r (2*r) (2^r))) atTop
      (𝓝 (((-1:ℝ)^r*c)*((3/4)^v*(4/3)^r*0^(r-3)) -
        ((-1:ℝ)^r*(2:ℝ)^r)*((3/4)^(2*r)*(4/3)^r*0^(r-3)))) := by
  have t := (weighted_limit h 3 r v c hr).sub (weighted_limit h 3 r (2*r) (2^r) hr)
  simpa only [mul_sub,Nat.cast_pow,Nat.cast_ofNat] using t

lemma term_limit (h : Slice n k D) (r v c : ℕ) (hc : r ≤ 3 → initial r v c) :
    Tendsto (fun j => (n j:ℝ)^3 * (contribution (n j) (k j) r v c -
      contribution (n j) (k j) r (2*r) (2^r))) atTop (𝓝 (signal D r v)) := by
  rcases le_or_gt r 3 with hl|hl
  · rcases hc hl with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have a : ¬(r = 2 ∧ 2*r = 3) := by omega
      have b : ¬(r = 3 ∧ 2*r = 4) := by omega
      have d : ¬(r = 3 ∧ 2*r = 3) := by omega
      simp [signal,a,b,d]
    · have hp := h.pair_expansion.limit
      norm_num [contribution,signal] at hp ⊢
      convert hp using 2
      ring
    · have hh := high_limit h 3 3 0 (by decide)
      norm_num [signal] at hh ⊢
      exact hh
    · have hh := high_limit h 3 4 4 (by decide)
      norm_num [signal] at hh ⊢
      exact hh
    · have hh := high_limit h 3 5 6 (by decide)
      norm_num [signal] at hh ⊢
      exact hh
  · have hh := high_limit h r v c hl.le
    have a : r ≠ 2 := by omega
    have b : r ≠ 3 := by omega
    have d : r-3 ≠ 0 := by omega
    simpa [signal,a,b,zero_pow d] using hh

variable {V : Type*} [DecidableEq V]

def background (m n k : ℕ) : ℝ :=
  ∑ r ∈ range (m+1), m.choose r • contribution n k r (2*r) (2^r)

omit [DecidableEq V] in
lemma background_eq (H : Edges V) (n k : ℕ) :
    background H.card n k =
      ∑ B ∈ H.powerset, contribution n k B.card (2*B.card) (2^B.card) := by
  rw [background,sum_powerset]
  exact sum_congr rfl fun r _ =>
    (sum_powersetCard r H (fun i => contribution n k i (2*i) (2^i))).symm

lemma signal_eq (H : Edges V) (D : ℤ) :
    ∑ B ∈ H.powerset, signal D B.card (supp B).card =
      3/8 * (2*(D:ℝ)*wedges H + (treeTriples H:ℝ) + 9*triangles H) := by
  simp only [signal,← mul_sum,sum_add_distrib,sum_boole,wedges,treeTriples,triangles,motifs]

lemma profile_limit [Fintype V] (h : Slice n k D) (H : Edges V) (hs : Simple H) :
    Tendsto (fun j => (n j:ℝ)^3 * ((profile (kernel (n j) (k j)) H : ℝ) -
      background H.card (n j) (k j))) atTop
      (𝓝 ((3/8:ℝ) * (2*(D:ℝ)*wedges H + (treeTriples H:ℝ) + 9*triangles H))) := by
  rw [← signal_eq]
  have hl := tendsto_finset_sum H.powerset (fun B hb =>
    term_limit h B.card (supp B).card (coeff B)
      (initial_cases B (hs.sub (mem_powerset.mp hb))))
  apply hl.congr'
  filter_upwards with j
  rw [profile,Rat.cast_sum,background_eq,← sum_sub_distrib,mul_sum]
  simp only [term,contribution,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_natCast]

lemma embedding_limit [Fintype V] (h : Slice n k D) (H : Edges V) (hs : Simple H)
    (f : ∀ j, V ↪ Fin (n j)) :
    Tendsto (fun j => (n j:ℝ)^3 * ((fraction (k j) (relabel (f j) H) : ℝ) -
      background H.card (n j) (k j))) atTop
      (𝓝 ((3/8:ℝ) * (2*(D:ℝ)*wedges H + (treeTriples H:ℝ) + 9*triangles H))) := by
  apply (profile_limit h H hs).congr'
  filter_upwards [h.valid] with j hj
  rw [fraction_profile (simple_relabel.mpr hs) hj.1 (by simpa using hj.2),
      profile_relabel (f j) _ hs,Fintype.card_fin]

end Asymptotic

/-- For fixed H and a matching M of equal size, at any fixed integer offset,
the rescaled difference of the *actual normalized counts* tends to
(3/8)(2DW + C + 9T). -/
theorem fixed_offset_limit {U V : Type*} [DecidableEq U] [DecidableEq V]
    [Fintype U] [Fintype V] {n k : ℕ → ℕ} {D : ℤ}
    (h : Slice n k D) (H : Edges U) (M : Edges V) (hs : Simple H)
    (hm : Matching M) (he : M.card = H.card)
    (f : ∀ j, U ↪ Fin (n j)) (g : ∀ j, V ↪ Fin (n j)) :
    Tendsto (fun j => (n j:ℝ)^3 * ((fraction (k j) (relabel (f j) H) : ℝ) -
        (fraction (k j) (relabel (g j) M) : ℝ))) atTop
      (𝓝 ((3/8:ℝ) * (2*(D:ℝ)*wedges H + (treeTriples H:ℝ) + 9*triangles H))) := by
  have lhs := Asymptotic.embedding_limit h H hs f
  have rhs := Asymptotic.embedding_limit h M hm.1 g
  have zeroW : wedges M = 0 := hm.zero (by decide)
  have zeroC : treeTriples M = 0 := hm.zero (by decide)
  have zeroT : triangles M = 0 := hm.zero (by decide)
  rw [zeroW,zeroC,zeroT,he] at rhs
  have diff := lhs.sub rhs
  simp only [Nat.cast_zero,mul_zero,add_zero,sub_zero] at diff
  apply diff.congr'
  filter_upwards with j
  ring

end Subtree
