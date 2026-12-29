import Subtree.Chambers
import Mathlib.Tactic.Linarith

/-! Coverage of the parameter domain and the strict order of the scores. -/
namespace Subtree

def delta (n k : ℕ) : ℤ := 3*((n:ℤ)+1) - 4*k

def phase (n k : ℕ) : Shape :=
  if 4 ≤ delta n k then .star else if 0 ≤ delta n k then .paw
  else if delta n k = -1 then .triE else .match4

def Wins (n k : ℚ) (t : Shape) := ∀ u : Shape, u ≠ t → score u n k < score t n k

namespace Chambers

variable {n k : ℚ}

lemma low (hk : 3 ≤ k) (hd : 15 ≤ 3*(n+1)-4*k) : Wins n k .star := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
      ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 8+4*x+y ∧ k = 3+3*x := by
    refine ⟨(k-3)/3,n-8-4*((k-3)/3),?_⟩
    constructor
    · linarith
    exact ⟨by linarith,by ring,by ring⟩
  intro u hu
  cases u
  · exact (hu rfl).elim
  · exact low_paw hx hy
  · exact low_triE hx hy
  · exact low_match4 hx hy
  · exact low_cycle hx hy
  · exact low_path hx hy
  · exact low_fork hx hy
  · exact low_clawE hx hy
  · exact low_pathE hx hy
  · exact low_twoP3 hx hy
  · exact low_wedge2 hx hy

private lemma four {t : Shape} (hk : 8 ≤ k) (hkn : k ≤ n)
    (s : Shape.star ≠ t → score .star n k < score t n k)
    (p : Shape.paw ≠ t → score .paw n k < score t n k)
    (c : Shape.triE ≠ t → score .triE n k < score t n k)
    (m : Shape.match4 ≠ t → score .match4 n k < score t n k) : Wins n k t := by
  have weak (u : Shape) (h : u ≠ t → score u n k < score t n k) :
      score u n k ≤ score t n k := by
    by_cases e : u = t
    · rw [e]
    · exact (h e).le
  have hp := weak _ p
  have hc := weak _ c
  have hm := weak _ m
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
      ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 8+x+y ∧ k = 8+x :=
    ⟨k-8,n-k,by linarith,by linarith,by ring,by ring⟩
  intro u hu
  cases u
  · exact s hu
  · exact p hu
  · exact c hu
  · exact m hu
  · linarith only [bound_cycle hx hy,hp,hc]
  · exact (bound_path hx hy).trans_le hc
  · linarith only [bound_fork hx hy,hp,hc]
  · exact (bound_clawE hx hy).trans_le hc
  · linarith only [bound_pathE hx hy,hc,hm]
  · linarith only [bound_twoP3 hx hy,hc,hm]
  · linarith only [bound_wedge2 hx hy,hc,hm]

lemma nonneg_d (hk : 9 ≤ k) (hd : 0 ≤ 3*(n+1)-4*k) :
    score .match4 n k < score .triE n k ∧ score .triE n k < score .paw n k := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
      ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 11+4*x+y ∧ k = 9+3*x :=
    ⟨(k-9)/3,n-11-4*((k-9)/3),by linarith,by linarith,by ring,by ring⟩
  exact ⟨tri_match hx hy,paw_tri hx hy⟩

lemma early (hk : 9 ≤ k) (hkn : k ≤ n) (hd : 4 ≤ 3*(n+1)-4*k) : Wins n k .star := by
  obtain ⟨mc,cp⟩ := nonneg_d hk (by linarith)
  have ps : score .paw n k < score .star n k := by
    obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
        ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 11+4*x+y ∧ k = 8+3*x :=
      ⟨(k-8)/3,n-11-4*((k-8)/3),by linarith,by linarith,by ring,by ring⟩
    exact star_paw hx hy
  exact four (by linarith) hkn (fun h => (h rfl).elim) (fun _ => ps)
    (fun _ => cp.trans ps) (fun _ => mc.trans (cp.trans ps))

lemma paw_beats_star (ha : 2 ≤ n-k) (hd : 3*(n+1)-4*k ≤ 2) :
    score .star n k < score .paw n k := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
      ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 9+4*x+y ∧ k = 7+3*x+y :=
    ⟨n-k-2,2-(3*(n+1)-4*k),by linarith,by linarith,by ring,by ring⟩
  exact paw_star hx hy

lemma middle (hk : 9 ≤ k) (hkn : k ≤ n) (hd : 0 ≤ 3*(n+1)-4*k)
    (alt : (2 ≤ n-k ∧ 3*(n+1)-4*k ≤ 2) ∨ (5 ≤ n-k ∧ 3*(n+1)-4*k ≤ 3)) :
    Wins n k .paw := by
  obtain ⟨mc,cp⟩ := nonneg_d hk hd
  have sp : score .star n k < score .paw n k := by
    rcases alt with ⟨ha,h⟩|⟨ha,h⟩
    · exact paw_beats_star ha h
    obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
        ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 20+4*x+y ∧ k = 15+3*x+y :=
      ⟨n-k-5,3-(3*(n+1)-4*k),by linarith,by linarith,by ring,by ring⟩
    exact paw_star_three hx hy
  exact four (by linarith) hkn (fun _ => sp) (fun h => (h rfl).elim) (fun _ => cp)
    (fun _ => mc.trans cp)

lemma neg_d (ha : 2 ≤ n-k) (hd : 3*(n+1)-4*k ≤ -1) :
    score .paw n k < score .triE n k := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
      ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 12+4*x+y ∧ k = 10+3*x+y :=
    ⟨n-k-2,-1-(3*(n+1)-4*k),by linarith,by linarith,by ring,by ring⟩
  exact tri_paw hx hy

lemma isolated (hk : 8 ≤ k) (ha : 4 ≤ n-k) (hd : 3*(n+1)-4*k = -1) :
    Wins n k .triE := by
  have pc := neg_d (n := n) (k := k) (by linarith) hd.le
  have sp := paw_beats_star (n := n) (k := k) (by linarith) (by linarith)
  have mc : score .match4 n k < score .triE n k := by
    obtain ⟨x,hx,rfl,rfl⟩ : ∃ x : ℚ, 0 ≤ x ∧ n = 20+4*x ∧ k = 16+3*x :=
      ⟨n-k-4,by linarith,by linarith,by linarith⟩
    exact tri_match_neg_one hx
  exact four hk (by linarith) (fun _ => sp.trans pc) (fun _ => pc)
    (fun h => (h rfl).elim) (fun _ => mc)

lemma late (hk : 8 ≤ k) (hkn : k ≤ n) (hd : 3*(n+1)-4*k ≤ -2)
    (alt : 2 ≤ n-k ∨ 3*(n+1)-4*k ≤ -5) : Wins n k .match4 := by
  rcases alt with ha|hd'
  · have pc := neg_d ha (by linarith)
    have sp := paw_beats_star ha (by linarith)
    have cm : score .triE n k < score .match4 n k := by
      obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
          ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 13+4*x+y ∧ k = 11+3*x+y :=
        ⟨n-k-2,-2-(3*(n+1)-4*k),by linarith,by linarith,by ring,by ring⟩
      exact match_tri hx hy
    exact four hk hkn (fun _ => sp.trans (pc.trans cm)) (fun _ => pc.trans cm)
      (fun _ => cm) (fun h => (h rfl).elim)
  · obtain ⟨x,y,hx,hy,rfl,rfl⟩ :
        ∃ x y : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ n = 8+4*x+y ∧ k = 8+3*x+y :=
      ⟨n-k,-5-(3*(n+1)-4*k),by linarith,by linarith,by ring,by ring⟩
    exact four hk hkn (fun _ => late_star hx hy) (fun _ => late_paw hx hy)
      (fun _ => late_tri hx hy) (fun h => (h rfl).elim)

end Chambers

/-- All inequalities for the four-phase theorem. The integer step at D=3
forces n-k ≥ 5, and at D=-1 it forces n-k ≥ 4. -/
theorem strict_scores {n k : ℕ} (hn : 17 ≤ n) (hk : 3 ≤ k) (hle : k ≤ n) :
    Wins n k (phase n k) := by
  have hkn : (k:ℚ) ≤ n := by exact_mod_cast hle
  have hd : (delta n k : ℚ) = 3*((n:ℚ)+1)-4*k := by simp [delta]
  have hd' : delta n k = 3*((n:ℤ)+1)-4*k := rfl
  by_cases hsmall : k < 9
  · have h : 15 ≤ delta n k := by omega
    rw [phase,if_pos (show 4 ≤ delta n k by omega)]
    apply Chambers.low (by exact_mod_cast hk)
    rw [← hd]
    exact_mod_cast h
  have hk9 : 9 ≤ (k:ℚ) := by exact_mod_cast (not_lt.mp hsmall)
  have hk8 : 8 ≤ (k:ℚ) := by linarith
  have move (a : ℕ) (h : a + k ≤ n) : (a:ℚ) ≤ n-(k:ℚ) :=
    le_sub_iff_add_le.mpr (by exact_mod_cast h)
  unfold phase
  split
  next h =>
    apply Chambers.early hk9 hkn
    rw [← hd]
    exact_mod_cast h
  next h =>
    split
    next h0 =>
      apply Chambers.middle hk9 hkn
      · rw [← hd]; exact_mod_cast h0
      · rw [← hd]
        by_cases h2 : delta n k ≤ 2
        · exact Or.inl ⟨by simpa using move 2 (by omega),by exact_mod_cast h2⟩
        · exact Or.inr ⟨by simpa using move 5 (by omega),by exact_mod_cast (show delta n k ≤ 3 by omega)⟩
    next h0 =>
      split
      next he =>
        apply Chambers.isolated hk8 (by simpa using move 4 (by omega))
        rw [← hd]; exact_mod_cast he
      next he =>
        apply Chambers.late hk8 hkn
        · rw [← hd]; exact_mod_cast (show delta n k ≤ -2 by omega)
        · rw [← hd]
          by_cases ha : 2 + k ≤ n
          · exact Or.inl (by simpa using move 2 ha)
          · exact Or.inr (by exact_mod_cast (show delta n k ≤ -5 by omega))

end Subtree
