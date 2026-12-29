import Subtree.SecondOrder

/-! The critical star versus matching comparison for m = 6p+2 and D = -p. -/

open Finset Filter Topology
open Subtree.Asymptotic
noncomputable section
namespace Subtree

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {S : Edges U}

private lemma star_sum (hs : Star S) (φ : ℕ → ℕ → ℕ → ℝ) (a b c : ℝ)
    (h0 : φ 0 0 1 = 0)
    (h : ∀ r : ℕ, 0 < r → φ r (r+1) (r+1) =
      (if r = 2 then a else 0) + (if r = 3 then b else 0) + (if r = 4 then c else 0)) :
    (∑ B ∈ S.powerset, φ B.card (supp B).card (coeff B)) =
    S.card.choose 2 * a + S.card.choose 3 * b + S.card.choose 4 * c := by
  have point : ∀ B ∈ S.powerset, φ B.card (supp B).card (coeff B) =
      (if B.card = 2 then a else 0) + (if B.card = 3 then b else 0) +
      (if B.card = 4 then c else 0) := by
    intro B hb
    rcases B.eq_empty_or_nonempty with rfl|hne
    · have hc : coeff (∅ : Edges U) = 1 := by
        simpa using coeff_of_full_support (legal_empty (∅ : Finset U)).1 (by simp [supp])
      simp [hc,supp,h0]
    · obtain ⟨hv,hc⟩ := (hs.sub (mem_powerset.mp hb)).data hne
      rw [hv,hc,h _ (card_pos.mpr hne)]
  rw [sum_congr rfl point]
  simp only [sum_add_distrib,← sum_filter,← powersetCard_eq_filter,sum_const,
    card_powersetCard,nsmul_eq_mul]

lemma Star.leading_eq (hs : Star S) (D : ℤ) :
    leading D S = S.card.choose 2 * (3/4 * (D:ℝ)) + (S.card.choose 3:ℝ) * (3/8) := by
  rw [leading,← signal_eq]
  have t := star_sum hs (fun r v _ => signal D r v) (3/4 * (D:ℝ)) (3/8) 0
    (by norm_num [signal]) (by
      intro r _
      by_cases h : r = 2
      · subst r; norm_num [signal];ring
      by_cases g : r = 3
      · subst r; norm_num [signal]
      simp [signal,h,g])
  simpa using t

lemma Star.correction_eq (hs : Star S) (D : ℤ) :
    correction D S = S.card.choose 2 * ((D:ℝ)*((3-D)/4+3/2)) +
      S.card.choose 3 * (19/2*((3-(D:ℝ))/4)-87/8) + S.card.choose 4 * (-(21/16:ℝ)) := by
  apply star_sum hs (nextTerm D)
  · norm_num [nextTerm]
  · intro r _
    by_cases h : r = 2
    · subst r; norm_num [nextTerm]
    by_cases h' : r = 3
    · subst r; norm_num [nextTerm,tripleCorrection];ring
    by_cases h'' : r = 4
    · subst r; norm_num [nextTerm,quadrupleCorrection]
    simp [nextTerm,h,h',h'']

lemma Star.critical (hs : Star S) {p : ℕ} (hp : 1 ≤ p) (hm : S.card = 6*p+2) :
    leading (-(p:ℤ)) S = 0 ∧
    correction (-(p:ℤ)) S = (S.card.choose 2:ℝ) * (3*p*(6*(p:ℝ)-97)/32) := by
  have h3 : (S.card.choose 3:ℝ) * 3 = (S.card.choose 2:ℝ) * (6*p) := by
    have h := Nat.choose_succ_right_eq S.card 2
    rw [show S.card-2 = 6*p by omega] at h
    exact_mod_cast h
  have h4 : (S.card.choose 4:ℝ) * 4 = (S.card.choose 3:ℝ) * (6*(p:ℝ)-1) := by
    have h := Nat.choose_succ_right_eq S.card 3
    rw [show S.card-3 = 6*p-1 by omega] at h
    have t := congrArg (Nat.cast (R := ℝ)) h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at t
    norm_num at t
    exact t
  have g3 : (S.card.choose 3:ℝ) = (S.card.choose 2:ℝ) * (2*p) := by linarith
  have g4 : (S.card.choose 4:ℝ) = (S.card.choose 3:ℝ) * (6*(p:ℝ)-1)/4 := by linarith
  rw [hs.leading_eq,hs.correction_eq,g4,g3]
  push_cast
  constructor <;> ring

variable [Fintype U] [Fintype V] {n k : ℕ → ℕ} {p : ℕ}

/-- At the critical offset the next coefficient changes sign at p = 17. -/
theorem critical_limit (hp : 1 ≤ p) (h : Slice n k (-(p:ℤ))) (S : Edges U) (M : Edges V)
    (hs : Star S) (hm : Matching M) (he : M.card = S.card) (hc : S.card = 6*p+2)
    (f : ∀ j, U ↪ Fin (n j)) (g : ∀ j, V ↪ Fin (n j)) :
    Tendsto (fun j => (n j:ℝ)^4 * ((fraction (k j) (relabel (f j) S) : ℝ) -
        (fraction (k j) (relabel (g j) M) : ℝ))) atTop
      (𝓝 ((S.card.choose 2:ℝ) * (3*p*(6*(p:ℝ)-97)/32))) := by
  obtain ⟨hl,hd⟩ := hs.critical hp hc
  have e := (second_order h S M hs.1 hm he f g).first
  rw [hl,hd] at e
  apply e.congr'
  filter_upwards with j
  ring

/-- A strict eventual comparison of absolute counts, including both sides of
the sign change. Other patterns can compete for small m. -/
theorem critical_comparison (hp : 1 ≤ p) (h : Slice n k (-(p:ℤ))) (S : Edges U) (M : Edges V)
    (hs : Star S) (hm : Matching M) (he : M.card = S.card) (hc : S.card = 6*p+2)
    (f : ∀ j, U ↪ Fin (n j)) (g : ∀ j, V ↪ Fin (n j)) :
    ∀ᶠ j in atTop,
      if p ≤ 16 then
        subtreeCount (deleted (relabel (f j) S)) (k j) <
          subtreeCount (deleted (relabel (g j) M)) (k j)
      else
        subtreeCount (deleted (relabel (g j) M)) (k j) <
          subtreeCount (deleted (relabel (f j) S)) (k j) := by
  have ht := critical_limit hp h S M hs hm he hc f g
  have hw : (0:ℝ) < S.card.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ S.card by omega)
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  by_cases hle : p ≤ 16
  · have hn : (S.card.choose 2:ℝ) * (3*p*(6*(p:ℝ)-97)/32) < 0 := by
      have hq : (p:ℝ) ≤ 16 := by exact_mod_cast hle
      exact mul_neg_of_pos_of_neg hw (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by norm_num))
    filter_upwards [h.valid,ht.eventually (gt_mem_nhds hn)] with j hj hlt
    rw [if_pos hle,← fraction_lt_iff hj.1 (by simpa using hj.2),← Rat.cast_lt (K := ℝ)]
    exact sub_neg.mp (neg_of_mul_neg_right hlt (by positivity))
  · have hn : 0 < (S.card.choose 2:ℝ) * (3*p*(6*(p:ℝ)-97)/32) := by
      have hq : (17:ℝ) ≤ p := by exact_mod_cast (show 17 ≤ p by omega)
      have : 0 < 6*(p:ℝ)-97 := by linarith
      positivity
    filter_upwards [h.valid,ht.eventually (lt_mem_nhds hn)] with j hj hlt
    rw [if_neg hle,← fraction_lt_iff hj.1 (by simpa using hj.2),← Rat.cast_lt (K := ℝ)]
    exact sub_pos.mp (pos_of_mul_pos_right hlt (by positivity))

end Subtree
