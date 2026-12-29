import Subtree.Labels
import Mathlib.Tactic.DeriveFintype

/-! Templates on the common label type and a small certificate checker.
A certificate supplies a target template and a word of transpositions for
each allowed insertion into a previous template. -/

open Finset
namespace Subtree

inductive Shape where
  | star | paw | triE | match4 | cycle | path | fork | clawE | pathE | twoP3 | wedge2
  deriving DecidableEq, Repr, Fintype

/-- Isolated labels have no significance. The three non-obvious tree or forest
names are the subdivided claw, two 3-vertex paths and a 3-vertex path plus two edges. -/
def template : Shape → Pattern
  | .star   => {s(0,1),s(0,2),s(0,3),s(0,4)}
  | .paw    => {s(0,1),s(0,2),s(1,2),s(0,3)}
  | .triE   => {s(0,1),s(0,2),s(1,2),s(3,4)}
  | .match4 => {s(0,1),s(2,3),s(4,5),s(6,7)}
  | .cycle  => {s(0,1),s(1,2),s(2,3),s(0,3)}
  | .path   => {s(0,1),s(1,2),s(2,3),s(3,4)}
  | .fork   => {s(0,1),s(0,2),s(0,3),s(3,4)}
  | .clawE  => {s(0,1),s(0,2),s(0,3),s(4,5)}
  | .pathE  => {s(0,1),s(1,2),s(2,3),s(4,5)}
  | .twoP3  => {s(0,1),s(1,2),s(3,4),s(4,5)}
  | .wedge2 => {s(0,1),s(1,2),s(3,4),s(5,6)}

/-- Label-independent occurrence in any ambient vertex type. -/
def HasShape {V : Type*} (H : Edges V) (t : Shape) : Prop :=
  ∃ f : Label ↪ V, relabel f (template t) = H

lemma template_valid (t : Shape) : Simple (template t) ∧ (template t).card = 4 := by
  cases t <;> decide

lemma HasShape.valid {V : Type*} {H : Edges V} {t : Shape} (h : HasShape H t) :
    Simple H ∧ H.card = 4 := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨simple_relabel.mpr (template_valid _).1,(relabel_card _ _).trans (template_valid _).2⟩

namespace Catalogue

def level0 : List Pattern := [∅]
def level1 : List Pattern := [{s(0,1)}]
def level2 : List Pattern := [{s(0,1),s(0,2)}, {s(0,1),s(2,3)}]
def level3 : List Pattern :=
  [{s(0,1),s(0,2),s(0,3)}, {s(0,1),s(1,2),s(2,3)}, {s(0,1),s(0,2),s(1,2)},
   {s(0,1),s(1,2),s(3,4)}, {s(0,1),s(2,3),s(4,5)}]
def level4 : List Pattern :=
  ([.star,.paw,.triE,.match4,.cycle,.path,.fork,.clawE,.pathE,.twoP3,.wedge2] : List Shape).map template

abbrev Word := List (Label × Label)
def perm : Word → Equiv.Perm Label
  | [] => Equiv.refl _
  | (i,j)::w => (Equiv.swap i j).trans (perm w)

abbrev Witness := Label × Label × ℕ × Word

def valid (T : Pattern) (next : List Pattern) (c : Witness) : Bool :=
  match next[c.2.2.1]? with
  | none => false
  | some U => decide (relabel (perm c.2.2.2).toEmbedding U = insert s(c.1,c.2.1) T)

def covered (T : Pattern) (cert : List Witness) : Prop :=
  ∀ x y : Label, x < y → s(x,y) ∈ T ∨ (x,y) ∈ cert.map (fun c => (c.1,c.2.1))

instance (T : Pattern) (cert : List Witness) : Decidable (covered T cert) := by
  unfold covered
  infer_instance

def Represents (next : List Pattern) (H : Pattern) : Prop :=
  ∃ T ∈ next, ∃ f : Label ↪ Label, relabel f T = H

def Step (T : Pattern) (next : List Pattern) : Prop :=
  ∀ x y : Label, x ≠ y → s(x,y) ∉ T → Represents next (insert s(x,y) T)

theorem check (T : Pattern) (next : List Pattern) (cert : List Witness)
    (hv : cert.all (valid T next) = true) (hc : covered T cert) : Step T next := by
  have oriented : ∀ x y : Label, x < y → s(x,y) ∉ T → Represents next (insert s(x,y) T) := by
    intro x y hxy hn
    obtain ⟨⟨u,v,i,w⟩,hm,eq⟩ := List.mem_map.mp ((hc x y hxy).resolve_left hn)
    change (u,v) = (x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have hc' := List.all_eq_true.mp hv _ hm
    simp only [valid] at hc'
    cases h : next[i]? with
    | none => simp [h] at hc'
    | some U =>
      exact ⟨U,List.mem_of_getElem? h,(perm w).toEmbedding,by simpa [h] using hc'⟩
  intro x y hxy hn
  rcases lt_or_gt_of_ne hxy with h|h
  · exact oriented x y h hn
  · rw [Sym2.eq_swap] at hn ⊢
    exact oriented y x h hn

def Complete (n : ℕ) (L : List Pattern) : Prop :=
  ∀ H : Pattern, Simple H → H.card = n → Represents L H

lemma base : Complete 0 level0 := by
  intro H _ hc
  rw [card_eq_zero.mp hc]
  exact ⟨∅,by simp [level0],Function.Embedding.refl _,relabel_empty _⟩

theorem advance {n : ℕ} {L L' : List Pattern} (h : Complete n L)
    (step : ∀ T ∈ L, Step T L') : Complete (n+1) L' := by
  intro H hs hc
  obtain ⟨e,he⟩ := card_pos.mp (show H.card > 0 by omega)
  have hr : (H.erase e).card = n := by rw [card_erase_of_mem he,hc]; omega
  obtain ⟨T,ht,f,hf⟩ := h _ (hs.sub (erase_subset e _)) hr
  have surj := (Finite.surjective_of_injective f.injective)
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨u,rfl⟩ := surj x
    obtain ⟨v,rfl⟩ := surj y
    have hn : u ≠ v := fun eq => hs he (congrArg f eq)
    have hn' : s(u,v) ∉ T := by
      intro he'
      have hh : s(f u,f v) ∈ relabel f T := mem_relabel.mpr he'
      rw [hf] at hh
      exact notMem_erase _ _ hh
    obtain ⟨U,hu,g,hg⟩ := step _ ht u v hn hn'
    refine ⟨U,hu,g.trans f,?_⟩
    rw [← relabel_trans,hg,relabel_insert,hf,insert_erase he]

end Catalogue
end Subtree
