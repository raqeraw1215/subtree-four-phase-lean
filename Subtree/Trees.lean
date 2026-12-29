import Subtree.Labels

/-! Compatibility with Mathlib's tree predicate on the chosen vertex type.
It is the graph of the **chosen edges** that is restricted here. -/

open Finset SimpleGraph
open scoped Classical
namespace Subtree
variable {V : Type*} [DecidableEq V] {S : Finset V} {T : Edges V}

private lemma restrict_reach (hl : Legal S T) (x y : S)
    (hr : (graph T).Reachable x y) :
    ((graph T).induce (S : Set V)).Reachable x y := by
  let f (z : V) : S := if hz : z ∈ S then ⟨z,hz⟩ else x
  have hf (z : V) (hz : z ∈ S) : f z = ⟨z,hz⟩ := dif_pos hz
  let g : graph T →g (graph T).induce (S : Set V) :=
    ⟨f,fun {u v} h => by
      obtain ⟨hu,hv⟩ := hl.ends (adj_graph.mp h).1
      rw [hf u hu,hf v hv]
      exact h⟩
  have h := hr.map g
  change ((graph T).induce (S : Set V)).Reachable (f x) (f y) at h
  rw [hf x x.2,hf y y.2] at h
  exact h

private lemma restrict_edges (hl : Legal S T) :
    ((graph T).induce (S : Set V)).edgeFinset.card = T.card := by
  let i : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have he : relabel i ((graph T).induce (S : Set V)).edgeFinset = T := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_relabel_iff]
      constructor
      · rintro ⟨a,b,h,rfl,rfl⟩
        have ha : (graph T).Adj (i a) (i b) := mem_edgeFinset.mp h
        exact (adj_graph.mp ha).1
      · intro h
        obtain ⟨hx,hy⟩ := hl.ends h
        refine ⟨⟨x,hx⟩,⟨y,hy⟩,mem_edgeFinset.mpr ?_,rfl,rfl⟩
        exact adj_graph.mpr ⟨h,hl.1 h⟩
  rw [← relabel_card i,he]

/-- The counted object is precisely a Mathlib tree on S with no edges outside S. -/
theorem treeOn_iff_isTree :
    TreeOn S T ↔ Legal S T ∧ ((graph T).induce (S : Set V)).IsTree := by
  constructor
  · intro h
    obtain ⟨hl,hf,hs,hr⟩ := treeOn_iff.mp h
    obtain ⟨z,hz⟩ := hs
    letI : Nonempty (S : Set V) := ⟨⟨z,hz⟩⟩
    exact ⟨hl,⟨fun x y => restrict_reach hl x y (hr _ x.2 _ y.2)⟩,hf.induce _⟩
  · rintro ⟨hl,ht⟩
    have hc := ht.card_edgeFinset
    rw [restrict_edges hl] at hc
    change T.card + 1 = Fintype.card S at hc
    rw [Fintype.card_coe] at hc
    obtain ⟨P,hp,_⟩ := hl.partition
    have h1 : P.card = 1 := by
      apply hp.connected_iff.mpr
      obtain ⟨z⟩ := ht.isConnected.nonempty
      refine ⟨⟨z,z.2⟩,fun x hx y hy => ?_⟩
      let g : (graph T).induce (S : Set V) →g graph T := ⟨Subtype.val,fun h => h⟩
      exact (ht.isConnected ⟨x,hx⟩ ⟨y,hy⟩).map g
    exact ⟨hl,hp.acyclic hl (by rw [h1,hc]),hc⟩

end Subtree
