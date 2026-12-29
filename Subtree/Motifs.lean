import Subtree.Table
import Subtree.Catalogue

/-! Intrinsic counts for the coefficient of n⁻³. Among simple triples of
edges, support size three means a triangle and size four means a tree. -/

open Finset
namespace Subtree

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

def motifs (H : Edges U) (r v : ℕ) : ℕ :=
  (H.powerset.filter fun B => B.card = r ∧ (supp B).card = v).card

/-- Adjacent unordered edge pairs. -/
def wedges (H : Edges U) := motifs H 2 3
/-- Connected acyclic edge triples. -/
def treeTriples (H : Edges U) := motifs H 3 4
/-- Unordered triangles. -/
def triangles (H : Edges U) := motifs H 3 3

def Matching (M : Edges U) : Prop :=
  Simple M ∧ (↑M : Set (Sym2 U)).PairwiseDisjoint Sym2.toFinset

lemma Matching.support {M B : Edges U} (hm : Matching M) (hb : B ⊆ M) :
    (supp B).card = 2*B.card := by
  have hd : (↑B : Set (Sym2 U)).PairwiseDisjoint Sym2.toFinset :=
    fun _ hx _ hy hxy => hm.2 (hb hx) (hb hy) hxy
  rw [supp,card_biUnion hd,mul_comm]
  exact sum_const_nat fun e he =>
    e.card_toFinset_of_not_isDiag (simple_iff.mp hm.1 _ (hb he))

lemma Matching.zero {M : Edges U} (hm : Matching M) {r v : ℕ} (h : v ≠ 2*r) :
    motifs M r v = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro B hb
  obtain ⟨hb,hr,hv⟩ := mem_filter.mp hb
  exact h (by rw [← hv,hm.support (mem_powerset.mp hb),hr])

def initial (r v c : ℕ) : Prop :=
  (v = 2*r ∧ c = 2^r) ∨ (r = 2 ∧ v = 3 ∧ c = 3) ∨
    (r = 3 ∧ v = 3 ∧ c = 0) ∨ (r = 3 ∧ v = 4 ∧ c = 4) ∨
    (r = 3 ∧ v = 5 ∧ c = 6)

private lemma first_cases {r : ℕ} (L : List Pattern) (h : Catalogue.Complete r L)
    (hc : ∀ E ∈ L, initial E.card (supp E).card (coeff E))
    (B : Pattern) (hs : Simple B) (he : B.card = r) :
    initial B.card (supp B).card (coeff B) := by
  obtain ⟨E,hm,f,rfl⟩ := h B hs he
  rw [relabel_card,relabel_supp,card_map,coeff_relabel f (simple_relabel.mp hs)]
  exact hc E hm

open Catalogue TableData in
private lemma on_labels (B : Pattern) (hs : Simple B) (he : B.card ≤ 3) :
    initial B.card (supp B).card (coeff B) := by
  have h0 : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
  rcases h0 with h|h|h|h
  · refine first_cases _ base ?_ B hs h
    intro E he
    simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at he
    subst E
    rw [coeff_eq (by decide) p0,initial]
    decide
  · refine first_cases _ complete1 ?_ B hs h
    intro E he
    simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at he
    subst E
    rw [coeff_eq (by decide) p1,initial]
    decide
  · refine first_cases _ complete2 ?_ B hs h
    intro E he
    simp only [level2,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · rw [coeff_eq (by decide) p11,initial]; decide
    · rw [coeff_eq (by decide) p15,initial]; decide
  · refine first_cases _ complete3 ?_ B hs h
    intro E he
    simp only [level3,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    · rw [coeff_eq (by decide) p40,initial]; decide
    · rw [coeff_eq (by decide) p49,initial]; decide
    · rw [coeff_eq (by decide) p42,initial]; decide
    · rw [coeff_eq (by decide) p50,initial]; decide
    · rw [coeff_eq (by decide) p55,initial]; decide

theorem initial_cases [Fintype U] (B : Edges U) (hs : Simple B) (he : B.card ≤ 3) :
    initial B.card (supp B).card (coeff B) := by
  let i : U ↪ U ⊕ Fin 8 := ⟨Sum.inl,Sum.inl_injective⟩
  have hn : 8 ≤ Fintype.card (U ⊕ Fin 8) := by simp
  obtain ⟨f,F,hf⟩ := eight_labels hn (relabel i B) (by rw [relabel_card];omega)
  have hv : Simple F := (simple_relabel (f := f)).mp (by rw [hf]; exact simple_relabel.mpr hs)
  have h : initial (relabel f F).card (supp (relabel f F)).card (coeff (relabel f F)) := by
    rw [relabel_card,relabel_supp,card_map,coeff_relabel f hv]
    apply on_labels _ hv
    rw [← relabel_card f,hf,relabel_card]
    exact he
  rwa [hf,relabel_card,relabel_supp,card_map,coeff_relabel i hs] at h

end Subtree
