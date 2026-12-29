import Subtree.DoubleCount

/-! The fixed-forest extension theorem, by induction on the number of components.
No tree coding or determinant theorem is required. -/

open Finset SimpleGraph
noncomputable section
namespace Subtree
variable {V : Type*} [DecidableEq V] [Fintype V]
  {S A B : Finset V} {E : Edges V} {P : Blocks V}

lemma Parts.one_extension (h : Parts S E P) (he : Legal S E) (hf : (graph E).IsAcyclic)
    (hc : P.card = 1) : extensions S E = {E} := by
  have hr := h.rank he hf
  rw [hc] at hr
  ext T
  rw [mem_extensions,mem_singleton]
  constructor
  · rintro ⟨ht,hsub⟩
    exact (eq_of_subset_of_card_le hsub (by have := ht.2.2; omega)).symm
  · rintro rfl
    exact ⟨⟨he,hf,hr⟩,Subset.rfl⟩

private lemma by_blocks (h : Parts S E P) (he : Legal S E) (hf : (graph E).IsAcyclic)
    (q : ℕ) (hc : P.card = q+1)
    (ih : ∀ {F : Edges V} {Q : Blocks V}, Parts S F Q → Legal S F → (graph F).IsAcyclic →
      Q.card = q → S.card^2 * (extensions S F).card = S.card^q * mass Q)
    (ha : A ∈ P) (hb : B ∈ P) :
    (∑ x ∈ A, ∑ y ∈ B, S.card^2 * marked S E x y) =
      if A = B then 0 else (A.card+B.card) * (S.card^q * mass P) := by
  split
  next eq =>
    subst B
    exact sum_eq_zero fun _ hx => sum_eq_zero fun _ hy => by
      rw [h.internal_zero he hf ha hx hy,mul_zero]
  next hn =>
    have hu := h.merge_card ha hb hn
    have hq : (merge P A B).card = q := by omega
    have val (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
        S.card^2 * marked S E x y = S.card^q * mass (merge P A B) := by
      have ne : x ≠ y := by
        rintro rfl
        exact hn (h.same h ha hb hx hy)
      have new := he.insert (h.within _ ha hx) (h.within _ hb hy) ne
      have hp := h.join ha hb hn hx hy
      have fr := h.fresh ha hb hn hx hy
      have hr := h.rank he hf
      have ac := hp.acyclic new (by rw [card_insert_of_notMem fr]; omega)
      rw [marked, if_neg fr]
      exact ih hp new ac hq
    calc
      _ = A.card * (B.card * (S.card^q * mass (merge P A B))) :=
        sum_const_nat fun x hx => sum_const_nat (val x hx)
      _ = S.card^q * (A.card * B.card * mass (merge P A B)) := by ring
      _ = _ := by rw [h.merge_mass ha hb hn]; ring

/-- Forest extension formula with all powers in ℕ, valid even for one block. -/
theorem forest_extension (h : Parts S E P) (he : Legal S E) (hf : (graph E).IsAcyclic)
    (hs : S.Nonempty) :
    S.card^2 * (extensions S E).card = S.card^P.card * mass P := by
  suffices ∀ q : ℕ, ∀ {E : Edges V} {P : Blocks V}, Parts S E P → Legal S E →
      (graph E).IsAcyclic → P.card = q+1 →
      S.card^2 * (extensions S E).card = S.card^(q+1) * mass P by
    have hc : P.card = (P.card-1)+1 := (Nat.sub_add_cancel (h.card_pos hs)).symm
    exact (this _ h he hf hc).trans (by rw [← hc])
  intro q
  induction q with
  | zero =>
    intro E P h he hf hc
    rw [h.one_extension he hf hc, h.one hc, mass, prod_singleton, card_singleton]
    simp [pow_two]
  | succ q ih =>
    intro E P h he hf hc
    have hr := h.rank he hf
    have hm := count_marked S E (q+1) (by omega)
    apply Nat.mul_left_cancel (show 0 < 2*(q+1) by omega)
    calc
      _ = S.card^2 * ((extensions S E).card * (2*(q+1))) := by ring
      _ = ∑ x ∈ S, ∑ y ∈ S, S.card^2 * marked S E x y := by
        rw [← hm]
        simp_rw [mul_sum]
      _ = ∑ A ∈ P, ∑ B ∈ P, if A = B then 0 else
            (A.card + B.card) * (S.card^(q+1) * mass P) := by
        rw [h.sum_pairs (fun x y => S.card^2 * marked S E x y)]
        exact sum_congr rfl fun _ ha => sum_congr rfl fun _ hb =>
          by_blocks h he hf (q+1) hc ih ha hb
      _ = _ := by rw [h.off_diagonal, hc, Nat.add_sub_cancel, pow_succ _ (q+1)]; ring

/-- Universal form with a power for each prescribed edge. -/
theorem extension_scaled (h : Parts S E P) (he : Legal S E) (hf : (graph E).IsAcyclic)
    (hk : 2 ≤ S.card) :
    (extensions S E).card * S.card^E.card = S.card^(S.card-2) * mass P := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  apply Nat.mul_left_cancel (pow_pos (card_pos.mpr hs) 2)
  calc
    _ = S.card^2 * (extensions S E).card * S.card^E.card := by ring
    _ = S.card^(E.card+P.card) * mass P := by rw [forest_extension h he hf hs, pow_add]; ring
    _ = _ := by
      rw [h.rank he hf, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

theorem cayley (hk : 2 ≤ S.card) :
    (extensions S ∅).card = S.card^(S.card-2) := by
  have hf : (graph (∅ : Edges V)).IsAcyclic := by simp [graph]
  simpa using extension_scaled (parts_empty S) (legal_empty S) hf hk

end Subtree
