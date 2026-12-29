import Subtree.Motifs

/-! Forest coefficients for arbitrary matchings and stars. -/
open Finset
namespace Subtree

variable {V : Type*} [DecidableEq V] {H B : Edges V}

lemma coeff_of_full_support (hb : Simple B) (hv : (supp B).card = 2*B.card) :
    coeff B = 2^B.card := by
  obtain ⟨P,h⟩ := support_parts hb
  have hl := h.lower ⟨hb,Subset.rfl⟩
  have two (A) (ha : A ∈ P) : 2 ≤ A.card := by
    obtain ⟨x,hx⟩ := h.nonempty A ha
    obtain ⟨y,hy⟩ := mem_supp.mp (h.within _ ha hx)
    exact one_lt_card.mpr ⟨x,hx,y,h.closed A ha hx hy,hb hy⟩
  have eq : (∑ _ ∈ P, 2 : ℕ) = P.card*2 := by simp
  have lo := sum_le_sum two
  rw [eq,h.sum_eq] at lo
  have hc : P.card = B.card := by omega
  have ht (A) (ha : A ∈ P) : A.card = 2 := by
    by_contra hne
    have lt := sum_lt_sum two ⟨A,ha,lt_of_le_of_ne (two A ha) (Ne.symm hne)⟩
    rw [eq,h.sum_eq] at lt
    omega
  rw [coeff_eq hb h,if_pos (by omega),mass,prod_congr rfl ht,prod_const,hc]

lemma Matching.coefficient (hm : Matching H) (sub : B ⊆ H) :
    coeff B = 2^B.card :=
  coeff_of_full_support (hm.1.sub sub) (hm.support sub)

/-- Star supported at one vertex. -/
def Star (H : Edges V) : Prop := Simple H ∧ ∃ x, ∀ e ∈ H, x ∈ e

omit [DecidableEq V] in
lemma Star.sub (hs : Star H) (sub : B ⊆ H) : Star B := by
  obtain ⟨h,x,hx⟩ := hs
  exact ⟨h.sub sub,x,fun e he => hx e (sub he)⟩

lemma Star.data (hs : Star B) (hne : B.Nonempty) :
    (supp B).card = B.card + 1 ∧ coeff B = B.card + 1 := by
  obtain ⟨h,x,hx⟩ := hs
  have hu : x ∈ supp B := by
    obtain ⟨e,he⟩ := hne
    exact mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr (hx _ he)⟩
  have adj (y : V) (hy : y ∈ supp B) (hn : y ≠ x) : s(x,y) ∈ B := by
    obtain ⟨z,hz⟩ := mem_supp.mp hy
    have eq := (Sym2.mem_iff.mp (hx _ hz)).resolve_left hn.symm
    rwa [eq,Sym2.eq_swap]
  have hc : ((supp B).erase x).card = B.card := by
    refine card_bij (fun y _ => s(x,y)) ?_ ?_ ?_
    · intro y hy
      exact adj y (mem_erase.mp hy).2 (mem_erase.mp hy).1
    · intro a _ b _ eq
      exact (Sym2.mkEmbedding x).injective eq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp (hx _ he) with rfl|rfl
        · exact ⟨b,mem_erase.mpr ⟨(h he).symm,mem_supp.mpr ⟨_,by rwa [Sym2.eq_swap]⟩⟩,rfl⟩
        · exact ⟨a,mem_erase.mpr ⟨h he,mem_supp.mpr ⟨_,he⟩⟩,Sym2.eq_swap⟩
  have hv : (supp B).card = B.card+1 := by rw [← hc,card_erase_add_one hu]
  have hr (y : V) (hy : y ∈ supp B) : (graph B).Reachable x y := by
    by_cases hn : y = x
    · subst y; exact .refl _
    · exact (adj_graph.mpr ⟨adj y hy hn, Ne.symm hn⟩).reachable
  obtain ⟨P,hp⟩ := support_parts h
  have hc1 := hp.connected_iff.mpr ⟨⟨x,hu⟩,fun y hy z hz => (hr y hy).symm.trans (hr z hz)⟩
  refine ⟨hv,?_⟩
  rw [coeff_eq h hp,if_pos (by omega),hp.one hc1,mass,prod_singleton,hv]

end Subtree
