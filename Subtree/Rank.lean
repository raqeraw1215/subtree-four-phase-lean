import Subtree.Components

/-! A graph with q components on k vertices has at least k - q edges.
Equality is equivalent to Mathlib acyclicity. -/

open Finset SimpleGraph
namespace Subtree
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V} {P : Blocks V}
  {x y : V}

lemma erase_graph (E : Edges V) (e : Sym2 V) :
    graph (E.erase e) = graph E \ fromEdgeSet {e} := by
  rw [graph, graph, coe_erase, fromEdgeSet_sdiff]

lemma bridge_erase (h : (graph E).IsAcyclic) (ha : (graph E).Adj x y) :
    ¬ (graph (E.erase s(x,y))).Reachable x y := by
  rw [erase_graph]
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h ha)).2

lemma Legal.partition (h : Legal S E) :
    ∃ P, Parts S E P ∧ S.card ≤ E.card + P.card ∧
      ((graph E).IsAcyclic → E.card + P.card = S.card) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨_, parts_empty S, by simp, by simp⟩
  | @insert e E he ih =>
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨P,hp,hl,ha⟩ := ih (h.sub (subset_insert _ _))
      have he' : s(x,y) ∈ Insert.insert s(x,y) E := mem_insert_self _ _
      obtain ⟨hx,hy⟩ := h.ends he'
      obtain ⟨A,a,hx⟩ := hp.cover _ hx
      obtain ⟨B,b,hy⟩ := hp.cover _ hy
      by_cases hn : A = B
      · subst B
        refine ⟨_, hp.inside a hx hy, ?_, ?_⟩
        · rw [card_insert_of_notMem he]
          omega
        · intro hac
          have hr := bridge_erase hac (adj_graph.mpr ⟨he', h.1 he'⟩)
          rw [erase_insert he] at hr
          exact (hr (hp.reach _ a hx hy)).elim
      · have hc := hp.merge_card a b hn
        refine ⟨_, hp.join a b hn hx hy, ?_, ?_⟩
        · rw [card_insert_of_notMem he]
          omega
        · intro hac
          have heq := ha (hac.anti (graph_mono (subset_insert _ _)))
          rw [card_insert_of_notMem he]
          omega

namespace Parts

lemma lower (h : Parts S E P) (he : Legal S E) : S.card ≤ E.card + P.card := by
  obtain ⟨Q,hq,hl,_⟩ := he.partition
  rwa [h.unique hq]

lemma rank (h : Parts S E P) (he : Legal S E) (hf : (graph E).IsAcyclic) :
    E.card + P.card = S.card := by
  obtain ⟨Q,hq,_,hr⟩ := he.partition
  rw [h.unique hq]
  exact hr hf

lemma acyclic (h : Parts S E P) (he : Legal S E) (hr : E.card + P.card = S.card) :
    (graph E).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun x y ha => isBridge_iff.mpr ⟨ha,?_⟩
  rw [← erase_graph]
  intro hrch
  have hm := (adj_graph.mp ha).1
  obtain ⟨Q,hq,hl,_⟩ := (he.sub (erase_subset s(x,y) E)).partition
  obtain ⟨A,hA,hx⟩ := hq.cover x (he.ends hm).1
  have hq' := hq.inside hA hx (hq.contains hA hx hrch)
  rw [insert_erase hm] at hq'
  rw [h.unique hq'] at hr
  have := card_erase_add_one hm
  omega

theorem acyclic_iff (h : Parts S E P) (he : Legal S E) :
    (graph E).IsAcyclic ↔ E.card + P.card = S.card :=
  ⟨h.rank he,h.acyclic he⟩

lemma one (h : Parts S E P) (hc : P.card = 1) : P = {S} := by
  obtain ⟨A,rfl⟩ := card_eq_one.mp hc
  have ha : A = S := by simpa using h.union_eq
  rw [ha]

lemma connected_iff (h : Parts S E P) :
    P.card = 1 ↔ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, (graph E).Reachable x y := by
  constructor
  · intro hc
    have hs : S ∈ P := by rw [h.one hc]; exact mem_singleton_self _
    exact ⟨h.nonempty _ hs, fun _ hx _ hy => h.reach _ hs hx hy⟩
  · rintro ⟨⟨x,hx⟩,hc⟩
    obtain ⟨A,ha,hxA⟩ := h.cover _ hx
    have eq : P = {A} := by
      ext B
      rw [mem_singleton]
      refine ⟨fun hb => ?_,fun eq => eq.symm ▸ ha⟩
      obtain ⟨y,hy⟩ := h.nonempty _ hb
      exact h.same h hb ha hy (h.contains ha hxA (hc _ hx _ (h.within _ hb hy)))
    rw [eq,card_singleton]

end Parts

/-- Unrooted tree on the specified vertices. Outside vertices are isolated.
The next theorem gives the equivalent connectivity definition. -/
def TreeOn (S : Finset V) (T : Edges V) : Prop :=
  Legal S T ∧ (graph T).IsAcyclic ∧ T.card + 1 = S.card

theorem treeOn_iff :
    TreeOn S E ↔ Legal S E ∧ (graph E).IsAcyclic ∧ S.Nonempty ∧
      ∀ x ∈ S, ∀ y ∈ S, (graph E).Reachable x y := by
  refine and_congr_right fun he => and_congr_right fun hf => ?_
  obtain ⟨P,hp,_,hr⟩ := he.partition
  rw [← hp.connected_iff, ← hr hf]
  simp [eq_comm]

/-- Extend the ambient set with isolated vertices. -/
lemma Parts.pad (h : Parts (supp E) E P) (hs : supp E ⊆ S) :
    Parts S E (P ∪ singles (S \ supp E)) := by
  constructor
  · intro A ha
    rcases mem_union.mp ha with ha|ha
    · exact h.nonempty _ ha
    · exact (parts_empty _).nonempty _ ha
  · intro A ha
    rcases mem_union.mp ha with ha|ha
    · exact Subset.trans (h.within _ ha) hs
    · exact Subset.trans ((parts_empty _).within _ ha) sdiff_subset
  · intro x hx
    by_cases hx' : x ∈ supp E
    · obtain ⟨A,ha,hm⟩ := h.cover _ hx'
      exact ⟨_,mem_union_left _ ha,hm⟩
    · exact ⟨{x},mem_union_right _ (mem_singles.mpr ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩,rfl⟩),
        mem_singleton_self _⟩
  · intro A ha x y hx he
    rcases mem_union.mp ha with ha|ha
    · exact h.closed _ ha hx he
    · exact ((mem_sdiff.mp ((parts_empty _).within _ ha hx)).2 (mem_supp.mpr ⟨_,he⟩)).elim
  · intro A ha x y hx hy
    rcases mem_union.mp ha with ha|ha
    · exact h.reach _ ha hx hy
    · obtain ⟨_,_,rfl⟩ := mem_singles.mp ha
      simp only [mem_singleton] at hx hy
      rw [hx,hy]

def mass (P : Blocks V) : ℕ := ∏ A ∈ P, A.card

@[simp] lemma mass_singles (S : Finset V) : mass (singles S) = 1 := by
  apply prod_eq_one
  intro A ha
  obtain ⟨_,_,rfl⟩ := mem_singles.mp ha
  exact card_singleton _

lemma Parts.pad_mass (h : Parts (supp E) E P) (S : Finset V) :
    mass (P ∪ singles (S \ supp E)) = mass P := by
  have hd : Disjoint P (singles (S \ supp E)) := by
    apply disjoint_left.mpr
    intro A ha ha'
    obtain ⟨x,hx⟩ := h.nonempty _ ha
    exact (mem_sdiff.mp ((parts_empty _).within _ ha' hx)).2 (h.within _ ha hx)
  rw [mass, prod_union hd, ← mass, ← mass, mass_singles, mul_one]

end Subtree
