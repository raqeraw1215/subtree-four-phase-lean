import Subtree.Catalogue
import Subtree.Table
import Mathlib.Tactic.NormNum

/-! The eleven orbits are distinct and the template labels are intrinsic.
Use the signed forest profile at one integer specialization to separate them. -/

open Finset SimpleGraph
namespace Subtree

private def stamp : Shape → ℤ
  | .star => 7249
  | .paw => -3623
  | .triE => -13271
  | .match4 => 279841
  | .cycle => -4991
  | .path => 1417
  | .fork => 4513
  | .clawE => 26473
  | .pathE => 18193
  | .twoP3 => 28561
  | .wedge2 => 89401

private lemma stamp_eq (t : Shape) :
    formula t (fun r v => 3^r * 2^v) = (stamp t : ℚ) := by
  cases t <;> norm_num [formula,stamp]

private lemma stamp_injective : ∀ t u, stamp t = stamp u → t = u := by decide

variable {V : Type*} {H J : Edges V} {t u : Shape}

theorem HasShape.profile_eq [DecidableEq V] (h : HasShape H t) (w : Test) :
    profile w H = formula t w := by
  obtain ⟨f,rfl⟩ := h
  rw [profile_relabel _ _ (template_valid t).1,profile_table]

theorem HasShape.unique (h : HasShape H t) (h' : HasShape H u) : t = u := by
  classical
  have eq := (h.profile_eq (fun r v => 3^r * 2^v)).symm.trans (h'.profile_eq _)
  rw [stamp_eq, stamp_eq] at eq
  exact stamp_injective _ _ (by exact_mod_cast eq)

theorem classification [DecidableEq V] [Fintype V] (hn : 8 ≤ Fintype.card V)
    (hs : Simple H) (hc : H.card = 4) : ∃! t, HasShape H t := by
  obtain ⟨t,ht⟩ := classify hn hs hc
  exact ⟨_,ht,fun _ h => h.unique ht⟩

lemma relabel_pair (f : V ↪ V) (H : Edges V) (x y : V) :
    s(f x, f y) ∈ relabel f H ↔ s(x,y) ∈ H := mem_relabel (f := f) (e := s(x,y))

lemma deleted_adj (H : Edges V) (x y : V) :
    (deleted H).Adj x y ↔ x ≠ y ∧ s(x,y) ∉ H := by
  rw [deleted,compl_adj,adj_graph]
  tauto

lemma relabel_iso (p : Equiv.Perm V) (H : Edges V) :
    Nonempty (deleted H ≃g deleted (relabel p.toEmbedding H)) := by
  refine ⟨⟨p,?_⟩⟩
  intro x y
  change (deleted (relabel p.toEmbedding H)).Adj (p.toEmbedding x) (p.toEmbedding y) ↔ _
  rw [deleted_adj,deleted_adj,relabel_pair]
  simp

lemma iso_relabel (e : deleted H ≃g deleted J) (hs : Simple H) (hs' : Simple J) :
    relabel e.toEquiv.toEmbedding H = J := by
  ext z
  induction z using Sym2.ind with
  | _ x y =>
    obtain ⟨u,rfl⟩ := e.toEquiv.surjective x
    obtain ⟨v,rfl⟩ := e.toEquiv.surjective y
    change s(e.toEquiv.toEmbedding u,e.toEquiv.toEmbedding v) ∈ relabel e.toEquiv.toEmbedding H ↔ _
    rw [relabel_pair]
    by_cases hn : u = v
    · subst v
      exact iff_of_false (fun h => hs h rfl) (fun h => hs' h rfl)
    · have h : (deleted J).Adj (e.toEquiv u) (e.toEquiv v) ↔ (deleted H).Adj u v :=
        e.map_adj_iff
      rw [deleted_adj,deleted_adj,and_iff_right (e.toEquiv.injective.ne hn),
        and_iff_right hn,not_iff_not] at h
      exact h.symm

lemma align [Finite V] (f g : Label ↪ V) :
    ∃ p : Equiv.Perm V, f.trans p.toEmbedding = g := by
  classical
  let a := (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective)
  refine ⟨a.extendSubtype,?_⟩
  ext x
  change a.extendSubtype (f x) = g x
  rw [Equiv.extendSubtype_apply_of_mem a (f x) ⟨x,rfl⟩]
  have hx : (⟨f x,Set.mem_range_self x⟩ : Set.range f) = Equiv.ofInjective f f.injective x := rfl
  rw [hx]
  simp [a]

theorem HasShape.iso [Finite V] (h : HasShape H t) (h' : HasShape J t) :
    Nonempty (deleted H ≃g deleted J) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := h'
  obtain ⟨p,hp⟩ := align f g
  have e := relabel_iso p (relabel f (template t))
  rwa [relabel_trans,hp] at e

theorem HasShape.of_iso (h : HasShape H t) (hs : Simple J) (e : deleted H ≃g deleted J) :
    HasShape J t := by
  have he := iso_relabel e h.valid.1 hs
  obtain ⟨f,hf⟩ := h
  exact ⟨f.trans e.toEquiv.toEmbedding,by rw [← relabel_trans,hf,he]⟩

theorem orbit_iff [Finite V] (h : HasShape H t) (h' : HasShape J u) :
    Nonempty (deleted H ≃g deleted J) ↔ t = u := by
  constructor
  · rintro ⟨e⟩
    exact (h.of_iso h'.valid.1 e).unique h'
  · rintro rfl
    exact h.iso h'

theorem HasShape.fraction_eq [DecidableEq V] [Fintype V] (h : HasShape H t)
    {k : ℕ} (hk : 2 ≤ k) (hle : k ≤ Fintype.card V) :
    fraction k H = formula t (kernel (Fintype.card V) k) := by
  rw [fraction_profile h.valid.1 hk hle,h.profile_eq]

end Subtree
