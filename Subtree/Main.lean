import Subtree.Comparison

/-! Strict optimization over actual finite simple graphs. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Subtree

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
  {H J : Edges V} {t u : Shape}

/-- The unordered nonedges of a graph, without loops. -/
def missing (G : SimpleGraph V) : Edges V := Gᶜ.edgeFinset

lemma simple_missing (G : SimpleGraph V) : Simple (missing G) := by
  rw [simple_iff]
  exact fun _ he => Gᶜ.not_isDiag_of_mem_edgeFinset he

@[simp] lemma deleted_missing (G : SimpleGraph V) : deleted (missing G) = G := by
  rw [deleted,graph,missing,coe_edgeFinset,fromEdgeSet_edgeSet,compl_compl]

lemma mem_missing (G : SimpleGraph V) (x y : V) :
    s(x,y) ∈ missing G ↔ Gᶜ.Adj x y := by
  rw [missing,mem_edgeFinset,mem_edgeSet]

lemma missing_deleted (hs : Simple H) : missing (deleted H) = H := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_missing,deleted,compl_compl,adj_graph]
    exact and_iff_left_of_imp (fun h => hs h)

def Maximizes (G : SimpleGraph V) (k : ℕ) : Prop :=
  (missing G).card = 4 ∧ ∀ J : SimpleGraph V, (missing J).card = 4 →
    subtreeCount J k ≤ subtreeCount G k

/-- Existence, the exact set of maximizers and strictness off one isomorphism class. -/
def UniquePhase (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (t : Shape) : Prop :=
  (∃ G : SimpleGraph V, Maximizes G k) ∧
  (∀ G : SimpleGraph V, Maximizes G k ↔ HasShape (missing G) t) ∧
  (∀ G J : SimpleGraph V, Maximizes G k → (missing J).card = 4 →
    (subtreeCount J k = subtreeCount G k ↔ Nonempty (J ≃g G)) ∧
    (¬Nonempty (J ≃g G) → subtreeCount J k < subtreeCount G k))

lemma realize (hn : 8 ≤ Fintype.card V) (t : Shape) :
    ∃ G : SimpleGraph V, HasShape (missing G) t := by
  obtain ⟨f⟩ : Nonempty (Label ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using hn)
  have h : HasShape (relabel f (template t)) t := ⟨f,rfl⟩
  exact ⟨deleted (relabel f (template t)),by rwa [missing_deleted h.valid.1]⟩

lemma count_eq_of_shape (hk : 3 ≤ k) (hle : k ≤ Fintype.card V)
    (h : HasShape H t) (j : HasShape J t) :
    subtreeCount (deleted H) k = subtreeCount (deleted J) k := by
  have h2 : 2 ≤ k := by omega
  have eq := (h.fraction_eq h2 hle).trans (j.fraction_eq h2 hle).symm
  apply le_antisymm
  · rw [← not_lt, ← fraction_lt_iff h2 hle,eq]
    exact lt_irrefl _
  · rw [← not_lt, ← fraction_lt_iff h2 hle,eq]
    exact lt_irrefl _

theorem strict_of_wins (hn : 8 ≤ Fintype.card V) (hk : 3 ≤ k) (hle : k ≤ Fintype.card V)
    (hw : Wins (Fintype.card V) k t) (h : HasShape H t)
    (js : Simple J) (jc : J.card = 4) (hj : ¬HasShape J t) :
    subtreeCount (deleted J) k < subtreeCount (deleted H) k := by
  obtain ⟨u,hu⟩ := classify hn js jc
  exact (score_lt_iff hn hk hle hu h).mp (hw _ (by rintro rfl; contradiction))

theorem optimize (hn : 8 ≤ Fintype.card V) (hk : 3 ≤ k) (hle : k ≤ Fintype.card V)
    (hw : Wins (Fintype.card V) k t) : UniquePhase V k t := by
  obtain ⟨K,hK⟩ := realize hn t
  have strict (G L : SimpleGraph V) (hg : HasShape (missing G) t)
      (hl : (missing L).card = 4) (h : ¬HasShape (missing L) t) :
      subtreeCount L k < subtreeCount G k := by
    simpa only [deleted_missing] using strict_of_wins hn hk hle hw hg (simple_missing L) hl h
  have same (G L : SimpleGraph V) (hg : HasShape (missing G) t) (hl : HasShape (missing L) t) :
      subtreeCount L k = subtreeCount G k := by
    simpa only [deleted_missing] using count_eq_of_shape hk hle hl hg
  have iff (G : SimpleGraph V) : Maximizes G k ↔ HasShape (missing G) t := by
    constructor
    · intro h
      by_contra h'
      exact (strict K G hK h.1 h').not_ge (h.2 K hK.valid.2)
    · intro hg
      refine ⟨hg.valid.2, fun L hl => ?_⟩
      by_cases he : HasShape (missing L) t
      · exact (same G L hg he).le
      · exact (strict G L hg hl he).le
  refine ⟨⟨K,(iff _).mpr hK⟩,iff,?_⟩
  intro G L hg hl
  have ht := (iff _).mp hg
  obtain ⟨u,hu⟩ := classify hn (simple_missing L) hl
  have iso := orbit_iff hu ht
  rw [deleted_missing,deleted_missing] at iso
  by_cases he : u = t
  · subst u
    exact ⟨iff_of_true (same G L ht hu) (iso.mpr rfl),fun h => (h (iso.mpr rfl)).elim⟩
  · have hlt := strict G L ht hl (fun h => he (hu.unique h))
    exact ⟨iff_of_false hlt.ne (mt iso.mp he),fun _ => hlt⟩

/-- Four extremal phases for absolute k-vertex tree-subgraph counts.
Here n is the cardinality of the actual vertex type and D = 3(n+1)-4k in ℤ.
The cases, in order, are the star, paw, triangle plus edge, and matching. -/
theorem four_extremal_phases (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)
    (hn : 17 ≤ Fintype.card V) (hk : 3 ≤ k) (hle : k ≤ Fintype.card V) :
    UniquePhase V k (phase (Fintype.card V) k) :=
  optimize (by omega) hk hle (strict_scores hn hk hle)

/-- Direct strict comparison for two specified sets of four missing edges. -/
theorem strict_optimality (hn : 17 ≤ Fintype.card V) (hk : 3 ≤ k)
    (hle : k ≤ Fintype.card V) (h : HasShape H (phase (Fintype.card V) k))
    (js : Simple J) (jc : J.card = 4) (hj : ¬HasShape J (phase (Fintype.card V) k)) :
    subtreeCount (deleted J) k < subtreeCount (deleted H) k :=
  strict_of_wins (by omega) hk hle (strict_scores hn hk hle) h js jc hj

end Subtree
