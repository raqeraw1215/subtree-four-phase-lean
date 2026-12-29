import Subtree.Patterns

/-! Package the signed forest terms as a linear functional on test functions
of (edge count, support size). This also supplies an isomorphism invariant. -/

open Finset
noncomputable section
namespace Subtree

abbrev Test := ℕ → ℕ → ℚ

variable {U V : Type*} [DecidableEq U] [DecidableEq V]
  {B H : Edges U} {P : Blocks U}

lemma support_parts (h : Simple B) : ∃ P, Parts (supp B) B P := by
  obtain ⟨P,hp,_⟩ := Legal.partition (S := supp B) (E := B) ⟨h,Subset.rfl⟩
  exact ⟨P,hp⟩

def coeff (B : Edges U) : ℕ :=
  if h : Simple B then
    let P := (support_parts h).choose
    if B.card + P.card = (supp B).card then mass P else 0
  else 0

lemma coeff_eq (hs : Simple B) (h : Parts (supp B) B P) :
    coeff B = if B.card + P.card = (supp B).card then mass P else 0 := by
  rw [coeff,dif_pos hs]
  simp only [((support_parts hs).choose_spec).unique h]

def term (w : Test) (B : Edges U) : ℚ :=
  (-1:ℚ)^B.card * coeff B * w B.card (supp B).card

def profile (w : Test) (H : Edges U) : ℚ := ∑ B ∈ H.powerset, term w B

def kernel (n k : ℕ) : Test := fun r v =>
  k.descFactorial v / ((n.descFactorial v : ℚ) * (k:ℚ)^r)

lemma fraction_profile [Fintype U] (hs : Simple H) {k : ℕ} (hk : 2 ≤ k)
    (hle : k ≤ Fintype.card U) :
    fraction k H = profile (kernel (Fintype.card U) k) H := by
  rw [inclusion_exclusion,profile]
  refine sum_congr rfl fun B hb => ?_
  have h := hs.sub (mem_powerset.mp hb)
  obtain ⟨P,hp⟩ := support_parts h
  rw [term,coeff_eq h hp]
  by_cases hf : (graph B).IsAcyclic
  · rw [if_pos (hp.rank ⟨h,Subset.rfl⟩ hf),forest_inclusion h hp hf hk hle,kernel]
    ring
  · rw [if_neg (mt (hp.acyclic ⟨h,Subset.rfl⟩) hf),cycle_inclusion hf]
    simp

lemma coeff_relabel (f : U ↪ V) (hs : Simple B) : coeff (relabel f B) = coeff B := by
  obtain ⟨P,h⟩ := support_parts hs
  have hm := h.relabelled f
  rw [← relabel_supp] at hm
  rw [coeff_eq (simple_relabel.mpr hs) hm,coeff_eq hs h,relabel_card,
    transport_card,relabel_supp,card_map,transport_mass]

omit [DecidableEq U] [DecidableEq V] in
lemma powerset_relabel (f : U ↪ V) (H : Edges U) :
    (relabel f H).powerset = H.powerset.map (mapEmbedding f.sym2Map).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro X hx
    obtain ⟨B,hb,rfl⟩ := mem_map.mp hx
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hb))
  · simp only [card_map,card_powerset,relabel_card,le_refl]

theorem profile_relabel (f : U ↪ V) (w : Test) (hs : Simple H) :
    profile w (relabel f H) = profile w H := by
  rw [profile,powerset_relabel,sum_map,profile]
  refine sum_congr rfl fun B hb => ?_
  change term w (relabel f B) = _
  rw [term,relabel_card,coeff_relabel f (hs.sub (mem_powerset.mp hb)),
    relabel_supp,card_map,term]

/-- A single insertion check used by the generated component certificates. -/
lemma certify {x y : U} {A C : Finset U} {Q : Blocks U}
    (h : Parts (supp B) B P)
    (ha : A ∈ P ∪ singles (supp (insert s(x,y) B) \ supp B))
    (hb : C ∈ P ∪ singles (supp (insert s(x,y) B) \ supp B))
    (hx : x ∈ A) (hy : y ∈ C)
    (hq : Q = if A = C then P ∪ singles (supp (insert s(x,y) B) \ supp B)
      else merge (P ∪ singles (supp (insert s(x,y) B) \ supp B)) A C) :
    Parts (supp (insert s(x,y) B)) (insert s(x,y) B) Q := by
  have sub : supp B ⊆ supp (insert s(x,y) B) := by
    intro u hu
    obtain ⟨v,hv⟩ := mem_supp.mp hu
    exact mem_supp.mpr ⟨v,mem_insert_of_mem hv⟩
  have padded := h.pad sub
  rw [hq]
  split
  next eq => exact padded.inside ha hx (eq.symm ▸ hy)
  next hn => exact padded.join ha hb hn hx hy

lemma term_of_parts {r v c : ℕ} (w : Test) (hp : Parts (supp B) B P) (hs : Simple B)
    (hr : B.card = r) (hv : (supp B).card = v)
    (hc : (if B.card + P.card = (supp B).card then mass P else 0) = c) :
    term w B = (-1:ℚ)^r * c * w r v := by
  rw [term,coeff_eq hs hp,hc,hr,hv]

end Subtree
