import Subtree.Asymptotic
import Subtree.Extremes

/-! The next coefficient for every fixed pattern. Only subsets of size two,
three or four can contribute to it. -/

open Finset Filter Topology
noncomputable section
namespace Subtree
namespace Asymptotic

def tripleCorrection (D : ℤ) (v c : ℕ) : ℝ :=
  (-1:ℝ)^3 * c * ((3/4)^v*(4/3)^3 *
    (((v:ℝ)-3)*(3-(D:ℝ))/3 - (v:ℝ)*(v-1)/6))

def quadrupleCorrection (v c : ℕ) : ℝ := (c:ℝ) * ((3/4)^v*(4/3)^4)

def nextTerm (D : ℤ) (r v c : ℕ) : ℝ :=
  if r = 2 ∧ v = 3 then D * ((3-(D:ℝ))/4 + 3/2)
  else if r = 3 then tripleCorrection D v c - tripleCorrection D 6 8
  else if r = 4 then quadrupleCorrection v c - quadrupleCorrection 8 16
  else 0

variable {n k : ℕ → ℕ} {D : ℤ}

private lemma fourth_limit (h : Slice n k D) (r v c : ℕ) (hr : 4 ≤ r) :
    Tendsto (fun j => (n j:ℝ)^4 * contribution (n j) (k j) r v c) atTop
      (𝓝 (if r = 4 then quadrupleCorrection v c else 0)) := by
  have ht := weighted_limit h 4 r v c hr
  by_cases e : r = 4
  · subst r
    norm_num [quadrupleCorrection] at ht ⊢
    exact ht
  · simpa [e,zero_pow (show r-4 ≠ 0 by omega)] using ht

theorem next_limit (h : Slice n k D) (r v c : ℕ) (hc : r ≤ 3 → initial r v c) :
    Tendsto (fun j => (n j:ℝ) * ((n j:ℝ)^3 * (contribution (n j) (k j) r v c -
      contribution (n j) (k j) r (2*r) (2^r)) - signal D r v)) atTop
      (𝓝 (nextTerm D r v c)) := by
  rcases lt_trichotomy r 3 with hr|rfl|hr
  · rcases hc hr.le with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · have h1 : ¬(r = 2 ∧ 2*r = 3) := by omega
      have h2 : r ≠ 3 := by omega
      have h3 : r ≠ 4 := by omega
      simp [nextTerm,signal,h1,h2,h3]
    · have he : (3/8:ℝ)*(2*D) = 3/4*D := by ring
      simpa [nextTerm,signal,contribution,he] using h.pair_expansion.first
    all_goals omega
  · have expn (v c : ℕ) :
        Expansion n (fun j => (n j:ℝ)^3 * contribution (n j) (k j) 3 v c)
        (((-1:ℝ)^3*c)*((3/4)^v*(4/3)^3)) (tripleCorrection D v c) := by
      have e := (h.kernel_expansion 3 v).const_mul ((-1:ℝ)^3 * c)
      norm_num [tripleCorrection] at e ⊢
      apply e.congr
      filter_upwards with j
      simp only [contribution]
      norm_num
      ring
    have d := (expn v c).sub (expn 6 8)
    have e := tendsto_nhds_unique d.limit (show Tendsto _ _ (𝓝 (signal D 3 v)) from by
      simpa only [mul_sub,show 2*3=6 by rfl,show 2^3=8 by rfl] using term_limit h 3 v c hc)
    simpa only [nextTerm,show (3:ℕ) ≠ 2 by decide, false_and, if_false,if_true,
      mul_sub,show 2*3=6 by rfl,show 2^3=8 by rfl,e] using d.first
  · have hv := (fourth_limit h r v c hr).sub (fourth_limit h r (2*r) (2^r) hr)
    have h2 : r ≠ 2 := by omega
    have h3 : r ≠ 3 := by omega
    have e : (if r = 4 then quadrupleCorrection v c else 0) -
        (if r = 4 then quadrupleCorrection (2*r) (2^r) else 0) = nextTerm D r v c := by
      by_cases hf : r = 4
      · subst r; norm_num [nextTerm]
      · simp [nextTerm,h2,h3,hf]
    rw [e] at hv
    apply hv.congr'
    filter_upwards with j
    simp [signal,h2,h3]
    ring

end Asymptotic

open Asymptotic

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

def leading (D : ℤ) (H : Edges U) : ℝ :=
  3/8 * (2*(D:ℝ)*wedges H + (treeTriples H:ℝ) + 9*triangles H)

def correction (D : ℤ) (H : Edges U) : ℝ :=
  ∑ B ∈ H.powerset, nextTerm D B.card (supp B).card (coeff B)

lemma Matching.profile {M : Edges V} (hm : Matching M) (n k : ℕ) :
    (Subtree.profile (kernel n k) M : ℝ) = background M.card n k := by
  rw [background_eq M,Subtree.profile,Rat.cast_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [term,hm.support (mem_powerset.mp hb),hm.coefficient (mem_powerset.mp hb),contribution]
  push_cast
  rfl

/-- A genuine two-term expansion for a difference of subtree-count fractions. -/
theorem second_order [Fintype U] [Fintype V] {n k : ℕ → ℕ} {D : ℤ}
    (h : Slice n k D) (H : Edges U) (M : Edges V) (hs : Simple H)
    (hm : Matching M) (he : M.card = H.card)
    (f : ∀ j, U ↪ Fin (n j)) (g : ∀ j, V ↪ Fin (n j)) :
    Expansion n (fun j => (n j:ℝ)^3 * ((fraction (k j) (relabel (f j) H) : ℝ) -
      (fraction (k j) (relabel (g j) M) : ℝ))) (leading D H) (correction D H) := by
  refine ⟨fixed_offset_limit h H M hs hm he f g,?_⟩
  have hl := tendsto_finset_sum H.powerset (fun B hb =>
    next_limit h B.card (supp B).card (coeff B)
      (initial_cases B (hs.sub (mem_powerset.mp hb))))
  apply hl.congr'
  filter_upwards [h.valid] with j hj
  have hle : k j ≤ Fintype.card (Fin (n j)) := by simpa using hj.2
  rw [fraction_profile (simple_relabel.mpr hs) hj.1 hle,
      fraction_profile (simple_relabel.mpr hm.1) hj.1 hle,
      profile_relabel (f j) _ hs,profile_relabel (g j) _ hm.1,Fintype.card_fin,
      hm.profile,he,background_eq H,leading,← signal_eq,profile,Rat.cast_sum,
      ← sum_sub_distrib,mul_sum,← sum_sub_distrib,mul_sum]
  simp only [term,contribution,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_natCast]

end Subtree
