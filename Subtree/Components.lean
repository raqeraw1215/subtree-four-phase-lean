import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

/-! Components of a finite edge set on a specified set of vertices.

The ambient type need not be finite. All connectivity and acyclicity statements
refer to the Mathlib graph with the displayed (unordered) edges. -/

open Finset SimpleGraph
namespace Subtree

variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Sym2 V)
abbrev Blocks (V : Type*) := Finset (Finset V)

def graph (E : Edges V) : SimpleGraph V := fromEdgeSet ↑E

omit [DecidableEq V] in
@[simp] lemma adj_graph {E : Edges V} {x y : V} :
    (graph E).Adj x y ↔ s(x,y) ∈ E ∧ x ≠ y := Iff.rfl

omit [DecidableEq V] in
lemma graph_mono {E F : Edges V} (h : E ⊆ F) : graph E ≤ graph F :=
  fromEdgeSet_mono (coe_subset.mpr h)

def Simple (E : Edges V) : Prop := ∀ ⦃x y⦄, s(x,y) ∈ E → x ≠ y

def supp (E : Edges V) : Finset V := E.biUnion Sym2.toFinset

def Legal (S : Finset V) (E : Edges V) : Prop := Simple E ∧ supp E ⊆ S

variable {S A B : Finset V} {E F : Edges V} {P Q : Blocks V} {x y : V}

@[simp] lemma mem_supp : x ∈ supp E ↔ ∃ y, s(x,y) ∈ E := by
  simp only [supp, mem_biUnion, Sym2.mem_toFinset]
  constructor
  · rintro ⟨e, he, hx⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.mp hx with rfl|rfl
      · exact ⟨v, he⟩
      · exact ⟨u, Sym2.eq_swap ▸ he⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, Sym2.mem_iff.mpr (.inl rfl)⟩

lemma Legal.ends (h : Legal S E) (he : s(x,y) ∈ E) : x ∈ S ∧ y ∈ S :=
  ⟨h.2 (mem_supp.mpr ⟨_,he⟩), h.2 (mem_supp.mpr ⟨x, by rwa [Sym2.eq_swap]⟩)⟩

omit [DecidableEq V] in
lemma Simple.sub (h : Simple E) (h' : F ⊆ E) : Simple F := fun _ _ he => h (h' he)

lemma Legal.sub (h : Legal S E) (h' : F ⊆ E) : Legal S F := by
  refine ⟨h.1.sub h', fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := mem_supp.mp hz
  exact (h.ends (h' hw)).1

lemma Legal.insert (h : Legal S E) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    Legal S (insert s(x,y) E) := by
  constructor
  · intro u v he
    rcases mem_insert.mp he with he|he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · exact h.1 he
  · intro u hu
    obtain ⟨v,hv⟩ := mem_supp.mp hu
    rcases mem_insert.mp hv with he|he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> assumption
    · exact (h.ends he).1

lemma legal_empty (S : Finset V) : Legal S ∅ := by simp [Legal, Simple, supp]

/-- A component certificate. Closure under edges and internal reachability
force these blocks to be precisely the connected components, including isolates. -/
structure Parts (S : Finset V) (E : Edges V) (P : Blocks V) : Prop where
  nonempty : ∀ A ∈ P, A.Nonempty
  within : ∀ A ∈ P, A ⊆ S
  cover : ∀ x ∈ S, ∃ A ∈ P, x ∈ A
  closed : ∀ A ∈ P, ∀ ⦃x y⦄, x ∈ A → s(x,y) ∈ E → y ∈ A
  reach : ∀ A ∈ P, ∀ ⦃x y⦄, x ∈ A → y ∈ A → (graph E).Reachable x y

namespace Parts

omit [DecidableEq V] in
lemma contains (h : Parts S E P) (ha : A ∈ P) (hx : x ∈ A)
    (hr : (graph E).Reachable x y) : y ∈ A := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ he ih => exact h.closed _ ha ih (adj_graph.mp he).1

omit [DecidableEq V] in
lemma same (h : Parts S E P) (h' : Parts S E Q) (ha : A ∈ P) (hb : B ∈ Q)
    (hax : x ∈ A) (hbx : x ∈ B) : A = B := by
  apply Subset.antisymm
  · intro y hy
    exact h'.contains hb hbx (h.reach _ ha hax hy)
  · intro y hy
    exact h.contains ha hax (h'.reach _ hb hbx hy)

omit [DecidableEq V] in
lemma sub (h : Parts S E P) (h' : Parts S E Q) : P ⊆ Q := by
  intro A ha
  obtain ⟨x,hx⟩ := h.nonempty _ ha
  obtain ⟨B,hb,hy⟩ := h'.cover _ (h.within _ ha hx)
  exact h.same h' ha hb hx hy ▸ hb

omit [DecidableEq V] in
lemma unique (h : Parts S E P) (h' : Parts S E Q) : P = Q :=
  Subset.antisymm (h.sub h') (h'.sub h)

omit [DecidableEq V] in
lemma disj (h : Parts S E P) : (↑P : Set (Finset V)).PairwiseDisjoint id := by
  intro A ha B hb hn
  exact disjoint_left.mpr fun _ hx hy => hn (h.same h ha hb hx hy)

lemma union_eq (h : Parts S E P) : P.biUnion id = S := by
  ext x
  simp only [mem_biUnion, id_eq]
  exact ⟨fun ⟨_,ha,hx⟩ => h.within _ ha hx, h.cover x⟩

lemma sum_eq (h : Parts S E P) : ∑ A ∈ P, A.card = S.card := by
  simpa using (card_biUnion h.disj).symm.trans (congrArg Finset.card h.union_eq)

omit [DecidableEq V] in
lemma card_pos (h : Parts S E P) (hs : S.Nonempty) : 0 < P.card := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨A,ha,_⟩ := h.cover x hx
  exact Finset.card_pos.mpr ⟨A,ha⟩

lemma inside (h : Parts S E P) (ha : A ∈ P) (hx : x ∈ A) (hy : y ∈ A) :
    Parts S (insert s(x,y) E) P := by
  refine ⟨h.nonempty,h.within,h.cover,?_,?_⟩
  · intro B hb u v hu he
    rcases mem_insert.mp he with eq|he
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rwa [h.same h hb ha hu hx]
      · rwa [h.same h hb ha hu hy]
    · exact h.closed _ hb hu he
  · exact fun B hb _ _ hu hv => (h.reach _ hb hu hv).mono (graph_mono (subset_insert _ _))

end Parts

def singles (S : Finset V) : Blocks V := S.image fun x => {x}

@[simp] lemma mem_singles : A ∈ singles S ↔ ∃ x ∈ S, {x} = A := mem_image

@[simp] lemma card_singles (S : Finset V) : (singles S).card = S.card :=
  card_image_of_injective _ (fun _ _ h => singleton_injective h)

lemma parts_empty (S : Finset V) : Parts S ∅ (singles S) := by
  constructor
  · intro A ha
    obtain ⟨x,_,rfl⟩ := mem_singles.mp ha
    exact singleton_nonempty _
  · intro A ha
    obtain ⟨x,hx,rfl⟩ := mem_singles.mp ha
    exact singleton_subset_iff.mpr hx
  · exact fun x hx => ⟨{x}, mem_singles.mpr ⟨_,hx,rfl⟩, mem_singleton_self _⟩
  · simp
  · intro A ha x y hx hy
    obtain ⟨z,_,rfl⟩ := mem_singles.mp ha
    simp only [mem_singleton] at hx hy
    subst x y
    exact .refl _

/-- Merge two components. -/
def merge (P : Blocks V) (A B : Finset V) : Blocks V :=
  insert (A ∪ B) ((P.erase A).erase B)

@[simp] lemma mem_merge {C : Finset V} :
    C ∈ merge P A B ↔ C = A ∪ B ∨ C ≠ B ∧ C ≠ A ∧ C ∈ P := by
  simp [merge]

namespace Parts

omit [DecidableEq V] in
lemma across (h : Parts S E P) (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) : ¬ (graph E).Reachable x y :=
  fun r => hn (h.same h ha hb (h.contains ha hx r) hy)

omit [DecidableEq V] in
lemma fresh (h : Parts S E P) (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) : s(x,y) ∉ E :=
  fun he => hn (h.same h ha hb (h.closed _ ha hx he) hy)

lemma union_notMem (h : Parts S E P) (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B) :
    A ∪ B ∉ P := by
  intro hu
  obtain ⟨x,hx⟩ := h.nonempty _ ha
  obtain ⟨y,hy⟩ := h.nonempty _ hb
  exact hn ((h.same h ha hu hx (mem_union_left _ hx)).trans
    (h.same h hu hb (mem_union_right _ hy) hy))

lemma merge_card (h : Parts S E P) (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B) :
    (merge P A B).card + 1 = P.card := by
  have hu : A ∪ B ∉ (P.erase A).erase B :=
    fun he => h.union_notMem ha hb hn (mem_of_mem_erase (mem_of_mem_erase he))
  rw [merge, card_insert_of_notMem hu, card_erase_add_one (mem_erase.mpr ⟨hn.symm,hb⟩),
    card_erase_add_one ha]

lemma join (h : Parts S E P) (ha : A ∈ P) (hb : B ∈ P) (hn : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) :
    Parts S (insert s(x,y) E) (merge P A B) := by
  have xy : x ≠ y := by
    rintro rfl
    exact hn (h.same h ha hb hx hy)
  have grow := graph_mono (subset_insert s(x,y) E)
  have link : (graph (insert s(x,y) E)).Reachable x y :=
    (adj_graph.mpr ⟨mem_insert_self _ _,xy⟩).reachable
  have toX : ∀ z ∈ A ∪ B, (graph (insert s(x,y) E)).Reachable z x := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (h.reach _ ha hz hx).mono grow
    · exact ((h.reach _ hb hz hy).mono grow).trans link.symm
  constructor
  · intro C hc
    rcases mem_merge.mp hc with rfl|⟨_,_,hc⟩
    · exact ⟨_,mem_union_left _ hx⟩
    · exact h.nonempty _ hc
  · intro C hc
    rcases mem_merge.mp hc with rfl|⟨_,_,hc⟩
    · exact union_subset (h.within _ ha) (h.within _ hb)
    · exact h.within _ hc
  · intro z hz
    obtain ⟨C,hc,hz⟩ := h.cover z hz
    by_cases ca : C = A
    · subst C
      exact ⟨_,mem_merge.mpr (.inl rfl),mem_union_left _ hz⟩
    by_cases cb : C = B
    · subst C
      exact ⟨_,mem_merge.mpr (.inl rfl),mem_union_right _ hz⟩
    exact ⟨_,mem_merge.mpr (.inr ⟨cb,ca,hc⟩),hz⟩
  · intro C hc u v hu he
    rcases mem_merge.mp hc with rfl|⟨cb,ca,hc⟩
    · rcases mem_insert.mp he with he|he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact mem_union_right _ hy
        · exact mem_union_left _ hx
      · rcases mem_union.mp hu with hu|hu
        · exact mem_union_left _ (h.closed _ ha hu he)
        · exact mem_union_right _ (h.closed _ hb hu he)
    · rcases mem_insert.mp he with he|he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (ca (h.same h hc ha hu hx)).elim
        · exact (cb (h.same h hc hb hu hy)).elim
      · exact h.closed _ hc hu he
  · intro C hc u v hu hv
    rcases mem_merge.mp hc with rfl|⟨_,_,hc⟩
    · exact (toX _ hu).trans (toX _ hv).symm
    · exact (h.reach _ hc hu hv).mono grow

end Parts
end Subtree
