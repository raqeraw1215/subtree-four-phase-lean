import Subtree.Rank

/-! Marking an oriented edge outside the original forest. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Subtree
variable {V : Type*} [DecidableEq V] {S A B : Finset V} {E : Edges V} {P : Blocks V}

lemma ordered_edges (h : Legal S E) :
    (∑ x ∈ S, ∑ y ∈ S, if s(x,y) ∈ E then 1 else 0) = 2 * E.card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    induction e using Sym2.ind with
    | _ a b =>
      have ab : s(a,b) ∈ insert s(a,b) E := mem_insert_self _ _
      obtain ⟨ha,hb⟩ := h.ends ab
      have hn := h.1 ab
      have point (x y : V) :
          (if s(x,y) ∈ insert s(a,b) E then 1 else 0 : ℕ) =
          (if s(x,y) ∈ E then 1 else 0) +
          (if x = a then if y = b then 1 else 0 else 0) +
          (if x = b then if y = a then 1 else 0 else 0) := by
        by_cases hxy : s(x,y) = s(a,b)
        · rw [hxy]
          rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            simp [hn, hn.symm, he]
        · simp only [mem_insert, hxy, false_or]
          rw [Sym2.eq_iff] at hxy
          split_ifs <;> first | rfl | omega | tauto
      simp_rw [point,sum_add_distrib]
      rw [ih (h.sub (subset_insert _ _)), card_insert_of_notMem he]
      simp [sum_ite_irrel,ha,hb]
      omega

lemma Parts.sum_pairs (h : Parts S E P) (f : V → V → ℕ) :
    (∑ x ∈ S, ∑ y ∈ S, f x y) =
      ∑ A ∈ P, ∑ B ∈ P, ∑ x ∈ A, ∑ y ∈ B, f x y := by
  rw [← h.union_eq,sum_biUnion h.disj]
  apply sum_congr rfl
  intro A _
  simp_rw [sum_biUnion h.disj]
  exact sum_comm

lemma Parts.off_diagonal (h : Parts S E P) (m : ℕ) :
    (∑ A ∈ P, ∑ B ∈ P, if A = B then 0 else (A.card+B.card)*m) =
      2*(P.card-1)*S.card*m := by
  have side : (∑ A ∈ P, ∑ B ∈ P, if A = B then 0 else A.card*m) =
      (P.card-1)*S.card*m := by
    calc
      _ = ∑ A ∈ P, (P.card-1)*(A.card*m) := by
        refine sum_congr rfl fun A ha => ?_
        rw [← sum_erase_add _ _ ha, if_pos rfl, add_zero]
        rw [sum_const_nat (m := A.card*m) (fun B hb => if_neg (mem_erase.mp hb).1.symm),
          card_erase_of_mem ha]
      _ = _ := by rw [← mul_sum, ← sum_mul, h.sum_eq, mul_assoc]
  have other : (∑ A ∈ P, ∑ B ∈ P, if A = B then 0 else B.card*m) =
      (P.card-1)*S.card*m := by
    rw [sum_comm]
    simpa only [@eq_comm _ _ _] using side
  have sep (A B : Finset V) :
      (if A = B then 0 else (A.card+B.card)*m) =
      (if A = B then 0 else A.card*m) + (if A = B then 0 else B.card*m) := by
    split <;> simp [add_mul]
  simp_rw [sep, sum_add_distrib]
  rw [side,other]
  ring

lemma Parts.merge_mass (h : Parts S E P) (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B) :
    A.card * B.card * mass (merge P A B) = (A.card+B.card)*mass P := by
  have hu : A ∪ B ∉ (P.erase A).erase B :=
    fun he => h.union_notMem ha hb hn (mem_of_mem_erase (mem_of_mem_erase he))
  have hd : Disjoint A B := h.disj ha hb hn
  have hb' : B ∈ P.erase A := mem_erase.mpr ⟨hn.symm,hb⟩
  unfold mass merge
  rw [prod_insert hu,card_union_of_disjoint hd, ← prod_erase_mul _ _ ha,
      ← prod_erase_mul _ _ hb']
  ring

variable [Fintype V]

/-- The actual finite set of tree edge sets extending E on the specified vertices. -/
def extensions (S : Finset V) (E : Edges V) : Finset (Edges V) :=
  univ.filter fun T => TreeOn S T ∧ E ⊆ T

@[simp] lemma mem_extensions {T : Edges V} :
    T ∈ extensions S E ↔ TreeOn S T ∧ E ⊆ T := by simp [extensions]

def marked (S : Finset V) (E : Edges V) (x y : V) : ℕ :=
  if s(x,y) ∈ E then 0 else (extensions S (insert s(x,y) E)).card

lemma marked_eq (S : Finset V) (E : Edges V) (x y : V) :
    marked S E x y = ∑ T ∈ extensions S E, if s(x,y) ∈ T \ E then 1 else 0 := by
  rw [← card_filter]
  by_cases he : s(x,y) ∈ E
  · simp [marked,he]
  · rw [marked, if_neg he]
    congr 1
    ext T
    simp [he, insert_subset_iff, and_assoc, and_comm]

lemma count_marked (S : Finset V) (E : Edges V) (q : ℕ) (hq : E.card + q + 1 = S.card) :
    (∑ x ∈ S, ∑ y ∈ S, marked S E x y) = (extensions S E).card * (2*q) := by
  simp_rw [marked_eq]
  simp_rw [show ∀ x, (∑ y ∈ S, ∑ T ∈ extensions S E, if s(x,y) ∈ T \ E then 1 else 0) =
    ∑ T ∈ extensions S E, ∑ y ∈ S, if s(x,y) ∈ T \ E then 1 else 0 from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_const_nat
  intro T ht
  obtain ⟨⟨hL,_,hcard⟩, hsub⟩ := mem_extensions.mp ht
  rw [ordered_edges (hL.sub sdiff_subset),card_sdiff_of_subset hsub]
  omega

lemma extensions_eq_empty (h : ¬ (graph E).IsAcyclic) (S : Finset V) :
    extensions S E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨⟨_,ha,_⟩,hsub⟩ := mem_extensions.mp ht
  exact h (ha.anti (graph_mono hsub))

lemma Parts.internal_zero (h : Parts S E P) (he : Legal S E) (hf : (graph E).IsAcyclic)
    (ha : A ∈ P) {x y : V} (hx : x ∈ A) (hy : y ∈ A) : marked S E x y = 0 := by
  rw [marked]
  split
  · rfl
  next hxy =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨⟨hl,hac,_⟩,hsub⟩ := mem_extensions.mp ht
    have hr := (h.inside ha hx hy).rank (hl.sub hsub) (hac.anti (graph_mono hsub))
    rw [card_insert_of_notMem hxy] at hr
    have := h.rank he hf
    omega

end Subtree
