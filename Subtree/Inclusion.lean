import Subtree.Extension
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Select the k vertices and then count the tree edge sets containing B.
Here and below we use ℚ for exact normalized counts. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Subtree

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} {B : Edges V} {P : Blocks V}

def choices (V : Type*) [Fintype V] (k : ℕ) := powersetCard k (univ : Finset V)

omit [DecidableEq V] in
@[simp] lemma mem_choices {S : Finset V} : S ∈ choices V k ↔ S.card = k :=
  mem_powersetCard.trans (and_iff_right (subset_univ _))

def total (n k : ℕ) : ℕ := n.choose k * k^(k-2)

lemma total_pos {n k : ℕ} (hk : 2 ≤ k) (hle : k ≤ n) : 0 < total n k :=
  Nat.mul_pos (Nat.choose_pos hle) (pow_pos (by omega) _)

/-- Number of k-sets containing a fixed set, multiplied by (n)_v.
The identity also holds when v exceeds k. -/
lemma containing_sets (U : Finset V) (hle : k ≤ Fintype.card V) :
    ((choices V k).filter (U ⊆ ·)).card * (Fintype.card V).descFactorial U.card =
      (Fintype.card V).choose k * k.descFactorial U.card := by
  by_cases hv : U.card ≤ k
  · have hcard : ((choices V k).filter (U ⊆ ·)).card =
        (powersetCard (k-U.card) (univ \ U)).card := by
      refine card_bij' (fun S _ => S \ U) (fun D _ => U ∪ D) ?_ ?_ ?_ ?_
      · intro S hs
        obtain ⟨hs,hu⟩ := mem_filter.mp hs
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl,
          by rw [card_sdiff_of_subset hu, mem_choices.mp hs]⟩
      · intro D hd
        obtain ⟨hd,hc⟩ := mem_powersetCard.mp hd
        have hu : Disjoint U D := Disjoint.mono_right hd disjoint_sdiff
        exact mem_filter.mpr ⟨mem_choices.mpr (by rw [card_union_of_disjoint hu,hc]; omega),
          subset_union_left⟩
      · exact fun _ hs => union_sdiff_of_subset (mem_filter.mp hs).2
      · intro D hd
        have hu : Disjoint U D :=
          Disjoint.mono_right (mem_powersetCard.mp hd).1 disjoint_sdiff
        change (U ∪ D) \ U = D
        rw [union_sdiff_left,sdiff_eq_self_of_disjoint hu.symm]
    rw [hcard,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = U.card.factorial * ((Fintype.card V).choose U.card *
            (Fintype.card V - U.card).choose (k-U.card)) := by ring
      _ = _ := by rw [← Nat.choose_mul hle hv]; ring
  · have hzero : (choices V k).filter (U ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨hs,hsub⟩ := mem_filter.mp hs
      exact hv ((card_le_card hsub).trans_eq (mem_choices.mp hs))
    rw [hzero,card_empty,zero_mul,Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hv),mul_zero]

def inclusions (k : ℕ) (B : Edges V) : ℕ := ∑ S ∈ choices V k, (extensions S B).card

def g (k : ℕ) (B : Edges V) : ℚ :=
  (inclusions k B : ℚ) / total (Fintype.card V) k

lemma inclusion_integer (hB : Simple B) (hP : Parts (supp B) B P)
    (hf : (graph B).IsAcyclic) (hk : 2 ≤ k) (hle : k ≤ Fintype.card V) :
    inclusions k B * k^B.card * (Fintype.card V).descFactorial (supp B).card =
      total (Fintype.card V) k * k.descFactorial (supp B).card * mass P := by
  have sum : inclusions k B * k^B.card =
      ((choices V k).filter (supp B ⊆ ·)).card * (k^(k-2) * mass P) := by
    rw [inclusions, sum_mul]
    have filt : (∑ S ∈ (choices V k).filter (supp B ⊆ ·),
        k^(k-2) * mass P) = ((choices V k).filter (supp B ⊆ ·)).card * (k^(k-2)*mass P) :=
      sum_const_nat fun _ _ => rfl
    rw [← filt, sum_filter]
    refine sum_congr rfl fun S hs => ?_
    have hc := mem_choices.mp hs
    split
    next hsub =>
      have extn := extension_scaled (hP.pad hsub) ⟨hB,hsub⟩ hf (by omega)
      rwa [hc,hP.pad_mass] at extn
    next hsub =>
      have hz : extensions S B = ∅ := by
        apply eq_empty_of_forall_notMem
        intro T ht
        obtain ⟨⟨hl,_,_⟩,hBT⟩ := mem_extensions.mp ht
        exact hsub (hl.sub hBT).2
      rw [hz, card_empty, zero_mul]
  rw [sum, mul_right_comm, containing_sets (supp B) hle, total]
  ring

/-- Fixed-order forest inclusion probability in a uniformly sampled clique tree. -/
theorem forest_inclusion (hB : Simple B) (hP : Parts (supp B) B P)
    (hf : (graph B).IsAcyclic) (hk : 2 ≤ k) (hle : k ≤ Fintype.card V) :
    g k B = (k.descFactorial (supp B).card : ℚ) * mass P /
      (((Fintype.card V).descFactorial (supp B).card : ℚ) * (k:ℚ)^B.card) := by
  have ht : (total (Fintype.card V) k : ℚ) ≠ 0 := by exact_mod_cast (total_pos hk hle).ne'
  have hv := Nat.descFactorial_pos.mpr (card_le_univ (supp B))
  have hkp : 0 < k := by omega
  rw [g, div_eq_div_iff ht (by positivity)]
  have h := inclusion_integer hB hP hf hk hle
  rw [mul_assoc, mul_comm (k^B.card), mul_assoc (total _ _), mul_comm (total _ _)] at h
  exact_mod_cast h

theorem cycle_inclusion (hf : ¬ (graph B).IsAcyclic) (k : ℕ) : g k B = 0 := by
  simp [g,inclusions,extensions_eq_empty hf]

end Subtree
