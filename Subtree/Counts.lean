import Subtree.Inclusion

/-! Actual tree subgraphs, deletion of edges from the clique, and inclusion-exclusion. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Subtree

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Count every tree edge set on each k-set separately. Other edges of G
on the same vertices have no effect on whether this tree is counted. -/
def subtreeCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ S ∈ choices V k, ((extensions S ∅).filter fun T : Edges V => (↑T : Set (Sym2 V)) ⊆ G.edgeSet).card

def deleted (H : Edges V) : SimpleGraph V := (graph H)ᶜ

def fraction (k : ℕ) (H : Edges V) : ℚ :=
  (subtreeCount (deleted H) k : ℚ) / total (Fintype.card V) k

theorem complete_count {k : ℕ} (hk : 2 ≤ k) :
    subtreeCount (⊤ : SimpleGraph V) k = total (Fintype.card V) k := by
  have h : ∀ S ∈ choices V k,
      ((extensions S ∅).filter fun T : Edges V => (↑T : Set (Sym2 V)) ⊆ (⊤ : SimpleGraph V).edgeSet).card =
      k^(k-2) := by
    intro S hs
    rw [filter_true_of_mem]
    · rw [← mem_choices.mp hs]
      exact cayley (by rwa [mem_choices.mp hs])
    · intro T ht e he
      induction e using Sym2.ind with
      | _ x y => exact ((mem_extensions.mp ht).1.1.1 he)
  rw [subtreeCount, sum_const_nat h, choices, card_powersetCard, card_univ, total]

omit [DecidableEq V] [Fintype V] in
lemma avoids {T H : Edges V} (h : Simple T) :
    ((↑T : Set (Sym2 V)) ⊆ (deleted H).edgeSet) ↔ Disjoint H T := by
  rw [disjoint_left]
  constructor
  · intro hsub e he ht
    induction e using Sym2.ind with
    | _ x y =>
      have ha : (deleted H).Adj x y := hsub ht
      exact ((compl_adj _ _ _).mp ha).2 (adj_graph.mpr ⟨he,h ht⟩)
  · intro hd e he
    induction e using Sym2.ind with
    | _ x y =>
      exact (compl_adj _ _ _).mpr ⟨h he,fun ha => hd (adj_graph.mp ha).1 he⟩

private lemma sieve {α : Type*} [DecidableEq α] (H T : Finset α) :
    (if Disjoint H T then 1 else 0 : ℚ) =
      ∑ B ∈ H.powerset, if B ⊆ T then (-1 : ℚ)^B.card else 0 := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert e H he ih =>
    rw [sum_powerset_insert he]
    simp only [disjoint_insert_left]
    by_cases ht : e ∈ T
    · have neg : (∑ B ∈ H.powerset, if insert e B ⊆ T then (-1:ℚ)^(insert e B).card else 0)
          = -(∑ B ∈ H.powerset, if B ⊆ T then (-1:ℚ)^B.card else 0) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun B hb => ?_
        have hn : e ∉ B := fun h => he (mem_powerset.mp hb h)
        rw [card_insert_of_notMem hn,pow_succ]
        by_cases hb' : B ⊆ T <;> simp [ht,insert_subset_iff,hb']
      simp [ht,neg]
    · simp [insert_subset_iff,ht,ih]

private lemma local_sieve (S : Finset V) (H : Edges V) :
    (((extensions S ∅).filter fun T : Edges V => (↑T : Set (Sym2 V)) ⊆ (deleted H).edgeSet).card : ℚ) =
      ∑ B ∈ H.powerset, (-1:ℚ)^B.card * (extensions S B).card := by
  rw [card_filter, Nat.cast_sum]
  calc
    _ = ∑ T ∈ extensions S ∅, ∑ B ∈ H.powerset, if B ⊆ T then (-1:ℚ)^B.card else 0 := by
      refine sum_congr rfl fun T ht => ?_
      rw [← sieve, apply_ite Nat.cast]
      simp [avoids (mem_extensions.mp ht).1.1.1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      have h : extensions S B = (extensions S ∅).filter (B ⊆ ·) := by
        ext T
        simp
      rw [h,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem count_sieve (k : ℕ) (H : Edges V) :
    (subtreeCount (deleted H) k : ℚ) =
      ∑ B ∈ H.powerset, (-1:ℚ)^B.card * inclusions k B := by
  rw [subtreeCount, Nat.cast_sum]
  simp_rw [local_sieve,inclusions,Nat.cast_sum,mul_sum]
  exact sum_comm

theorem inclusion_exclusion (k : ℕ) (H : Edges V) :
    fraction k H = ∑ B ∈ H.powerset, (-1:ℚ)^B.card * g k B := by
  rw [fraction,count_sieve,div_eq_mul_inv,sum_mul]
  simp only [g,div_eq_mul_inv,mul_assoc]

theorem fraction_lt_iff {k : ℕ} (hk : 2 ≤ k) (hle : k ≤ Fintype.card V) (H J : Edges V) :
    fraction k H < fraction k J ↔ subtreeCount (deleted H) k < subtreeCount (deleted J) k := by
  have ht : (0:ℚ) < total (Fintype.card V) k := by exact_mod_cast total_pos hk hle
  rw [fraction,fraction,div_lt_div_iff_of_pos_right ht,Nat.cast_lt]

end Subtree
