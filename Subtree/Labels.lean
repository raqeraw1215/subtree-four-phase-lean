import Subtree.Counts
import Mathlib.Logic.Equiv.Fintype

/-! Transport certificates and edge sets along arbitrary embeddings.
Padding to eight labels does not prescribe where the missing edges lie. -/

open Finset SimpleGraph
namespace Subtree

variable {U V W : Type*} {E : Edges U} {f : U ↪ V}

def relabel (f : U ↪ V) (E : Edges U) : Edges V := E.map f.sym2Map

@[simp] lemma relabel_card (f : U ↪ V) (E : Edges U) :
    (relabel f E).card = E.card := card_map _

@[simp] lemma relabel_empty (f : U ↪ V) : relabel f ∅ = ∅ := map_empty _

@[simp] lemma relabel_insert [DecidableEq U] [DecidableEq V] (f : U ↪ V) (x y : U) (E : Edges U) :
    relabel f (insert s(x,y) E) = insert s(f x,f y) (relabel f E) :=
  map_insert _ _ _

@[simp] lemma mem_relabel {e : Sym2 U} : f.sym2Map e ∈ relabel f E ↔ e ∈ E :=
  mem_map' _

lemma mem_relabel_iff {x y : V} :
    s(x,y) ∈ relabel f E ↔ ∃ u v, s(u,v) ∈ E ∧ f u = x ∧ f v = y := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := mem_map.mp h
    induction e using Sym2.ind with
    | _ u v =>
      change s(f u,f v) = s(x,y) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,v,he,rfl,rfl⟩
      · exact ⟨v,u,by rwa [Sym2.eq_swap],rfl,rfl⟩
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact mem_relabel.mpr h

lemma relabel_trans (f : U ↪ V) (g : V ↪ W) (E : Edges U) :
    relabel g (relabel f E) = relabel (f.trans g) E := by
  unfold relabel
  rw [Finset.map_map]
  congr 1
  ext e
  induction e using Sym2.ind
  rfl

@[simp] lemma simple_relabel : Simple (relabel f E) ↔ Simple E := by
  constructor
  · intro h x y he eq
    exact h (mem_relabel_iff.mpr ⟨x,y,he,rfl,rfl⟩) (congrArg f eq)
  · intro h x y he
    obtain ⟨u,v,hu,rfl,rfl⟩ := mem_relabel_iff.mp he
    exact f.injective.ne (h hu)

lemma simple_iff : Simple E ↔ ∀ e ∈ E, ¬e.IsDiag := by
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ x y => exact h he
  · exact fun h _ _ he => h _ he

instance [DecidableEq U] (E : Edges U) : Decidable (Simple E) :=
  decidable_of_iff' _ simple_iff

def relabelHom (f : U ↪ V) (E : Edges U) : graph E →g graph (relabel f E) where
  toFun := f
  map_rel' := fun {x y} h => adj_graph.mpr
    ⟨mem_relabel_iff.mpr ⟨x,y,(adj_graph.mp h).1,rfl,rfl⟩,f.injective.ne h.ne⟩

variable [DecidableEq U] [DecidableEq V]

lemma relabel_supp (f : U ↪ V) (E : Edges U) : supp (relabel f E) = (supp E).map f := by
  ext x
  simp only [mem_supp,mem_relabel_iff,mem_map]
  constructor
  · rintro ⟨_,u,v,he,rfl,rfl⟩
    exact ⟨u,⟨v,he⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := hu
    exact ⟨_,u,v,hv,rfl,rfl⟩

def transport (f : U ↪ V) (P : Blocks U) : Blocks V := P.image (Finset.map f)

omit [DecidableEq U] in
@[simp] lemma transport_card (f : U ↪ V) (P : Blocks U) :
    (transport f P).card = P.card := card_image_of_injective _ (Finset.map_injective f)

omit [DecidableEq U] in
@[simp] lemma transport_mass (f : U ↪ V) (P : Blocks U) :
    mass (transport f P) = mass P := by
  unfold transport mass
  rw [prod_image (Finset.map_injective f).injOn]
  simp

omit [DecidableEq U] in
lemma Parts.relabelled {S : Finset U} {P : Blocks U} (h : Parts S E P) (f : U ↪ V) :
    Parts (S.map f) (relabel f E) (transport f P) := by
  constructor
  · intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact (h.nonempty A ha).map
  · intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact map_subset_map.mpr (h.within A ha)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨A,ha,hm⟩ := h.cover x hx
    exact ⟨_,mem_image_of_mem _ ha,mem_map.mpr ⟨x,hm,rfl⟩⟩
  · intro C hc x y hx he
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨u,v,hu,rfl,rfl⟩ := mem_relabel_iff.mp he
    exact mem_map.mpr ⟨_,h.closed _ ha ((mem_map' _).mp hx) hu,rfl⟩
  · intro C hc x y hx hy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact (h.reach _ ha hu hv).map (relabelHom f E)

omit [DecidableEq U] in
lemma card_supp_le_aux (E : Edges V) : (supp E).card ≤ 2*E.card := by
  unfold supp
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _e ∈ E, 2 := by
      apply sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = _ := by simp [mul_comm]

abbrev Label := Fin 8
abbrev Pattern := Edges Label

/-- Every set of at most four edges in an ambient type with eight or more
vertices is the image of a pattern on eight labels. -/
theorem eight_labels [Fintype V] (hn : 8 ≤ Fintype.card V) (H : Edges V) (hc : H.card ≤ 4) :
    ∃ (f : Label ↪ V) (F : Pattern), relabel f F = H := by
  have hsup : (supp H).card ≤ 8 := (card_supp_le_aux H).trans (by omega)
  obtain ⟨S,hs,_,h8⟩ := exists_subsuperset_card_eq (subset_univ (supp H)) hsup
    (by rwa [card_univ])
  let a := Finset.equivFinOfCardEq h8
  let f : Label ↪ V := a.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have lift (x : V) (hx : x ∈ supp H) : ∃ u, f u = x := by
    refine ⟨a ⟨x,hs hx⟩,?_⟩
    exact congrArg Subtype.val (a.symm_apply_apply ⟨x,hs hx⟩)
  refine ⟨f, univ.filter (fun e => f.sym2Map e ∈ H), ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨_,hm,rfl⟩ := mem_map.mp he
    exact (mem_filter.mp hm).2
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨u,rfl⟩ := lift x (mem_supp.mpr ⟨y,he⟩)
      obtain ⟨v,rfl⟩ := lift y (mem_supp.mpr ⟨_,by rwa [Sym2.eq_swap]⟩)
      exact mem_map.mpr ⟨s(u,v),mem_filter.mpr ⟨mem_univ _, he⟩,rfl⟩

end Subtree
