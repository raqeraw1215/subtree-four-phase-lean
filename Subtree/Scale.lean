import Subtree.Classification

/-! Clear a common positive denominator. Work over ℚ so a zero factor,
not truncated subtraction, handles the terms with more than k vertices. -/

namespace Subtree
noncomputable section

/-- Product of (z-i), starting at i=b, of length h. -/
def segment (z : ℚ) (b : ℕ) : ℕ → ℚ
  | 0 => 1
  | h+1 => segment z b h * (z - ↑(b+h))

lemma segment_cut (z : ℚ) (b h : ℕ) :
    segment z 0 (b+h) = segment z 0 b * segment z b h := by
  induction h with
  | zero => simp [segment]
  | succ h ih => rw [← Nat.add_assoc,segment,ih,segment.eq_2 z b h,zero_add,mul_assoc]

lemma segment_cast (z h : ℕ) : segment z 0 h = z.descFactorial h := by
  induction h with
  | zero => simp [segment]
  | succ h ih =>
    rw [segment,zero_add,ih,Nat.descFactorial_succ,Nat.cast_mul]
    rcases le_or_gt h z with he|he
    · rw [Nat.cast_sub he,mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr he,Nat.cast_zero,zero_mul,mul_zero]

def scaled (n k : ℚ) : Test := fun r v =>
  if r < 2 then 0 else k^(4-r) * segment k 3 (v-3) * segment n v (8-v)

/-- Only the nonconstant part of the sieve matters for the ordering. -/
def score (t : Shape) (n k : ℚ) := formula t (scaled n k)

def factor (n k : ℕ) : ℚ := (n.descFactorial 8 : ℚ) * (k:ℚ)^4 / k.descFactorial 3

lemma factor_pos {n k : ℕ} (hn : 8 ≤ n) (hk : 3 ≤ k) : 0 < factor n k := by
  have hv := Nat.descFactorial_pos.mpr hn
  have hu := Nat.descFactorial_pos.mpr hk
  have : 0 < k := by omega
  exact div_pos (mul_pos (by exact_mod_cast hv) (pow_pos (by exact_mod_cast this) _))
    (by exact_mod_cast hu)

lemma segment_split (z : ℕ) {b v : ℕ} (h : b ≤ v) :
    (z.descFactorial v : ℚ) = z.descFactorial b * segment z b (v-b) := by
  rw [← segment_cast, ← segment_cast, ← segment_cut,Nat.add_sub_of_le h]

lemma scaled_eq {n k r v : ℕ} (hn : 8 ≤ n) (hk : 3 ≤ k)
    (hr : 2 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 8) :
    scaled n k r v = factor n k * kernel n k r v := by
  have h1 : (k.descFactorial 3 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have h2 : (n.descFactorial v : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (hv'.trans hn)).ne'
  have h3 : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [scaled, if_neg (not_lt.mpr hr), factor, kernel,
    segment_split n hv', segment_split k hv]
  have hp : (k:ℚ)^4 = (k:ℚ)^(4-r) * (k:ℚ)^r := by rw [← pow_add,Nat.sub_add_cancel hr']
  rw [hp]
  field_simp

lemma score_eq (t : Shape) {n k : ℕ} (hn : 8 ≤ n) (hk : 3 ≤ k) :
    score t n k = factor n k * (formula t (kernel n k) -
      (kernel n k 0 0 - 8 * kernel n k 1 2)) := by
  have h : ∀ r v : ℕ, 2 ≤ r → r ≤ 4 → 3 ≤ v → v ≤ 8 →
      scaled n k r v = factor n k * kernel n k r v :=
    fun _ _ => scaled_eq hn hk
  have z : scaled n k 0 0 = 0 := rfl
  have o : scaled n k 1 2 = 0 := rfl
  cases t <;> simp only [score,formula,z,o,
    h 2 3 (by decide) (by decide) (by decide) (by decide),
    h 2 4 (by decide) (by decide) (by decide) (by decide),
    h 3 4 (by decide) (by decide) (by decide) (by decide),
    h 3 5 (by decide) (by decide) (by decide) (by decide),
    h 3 6 (by decide) (by decide) (by decide) (by decide),
    h 4 5 (by decide) (by decide) (by decide) (by decide),
    h 4 6 (by decide) (by decide) (by decide) (by decide),
    h 4 7 (by decide) (by decide) (by decide) (by decide),
    h 4 8 (by decide) (by decide) (by decide) (by decide)] <;> ring

variable {V : Type*} [Fintype V] [DecidableEq V] {H J : Edges V} {t u : Shape} {k : ℕ}

theorem score_lt_iff (hn : 8 ≤ Fintype.card V) (hk : 3 ≤ k) (hle : k ≤ Fintype.card V)
    (h : HasShape H t) (j : HasShape J u) :
    score t (Fintype.card V) k < score u (Fintype.card V) k ↔
      subtreeCount (deleted H) k < subtreeCount (deleted J) k := by
  have hk2 : 2 ≤ k := by omega
  rw [score_eq _ hn hk,score_eq _ hn hk,mul_lt_mul_iff_right₀ (factor_pos hn hk),
    sub_lt_sub_iff_right,← h.fraction_eq hk2 hle,← j.fraction_eq hk2 hle,
    fraction_lt_iff hk2 hle]

end
end Subtree
