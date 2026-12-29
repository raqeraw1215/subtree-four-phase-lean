import Subtree.Limits

/-! Elementary algebra of first corrections. We record two ordinary limits,
so no differentiability of the integer sequences is needed. -/
open Filter Topology
noncomputable section
namespace Subtree

structure Expansion (n : ℕ → ℕ) (f : ℕ → ℝ) (a b : ℝ) : Prop where
  limit : Tendsto f atTop (𝓝 a)
  first : Tendsto (fun j => (n j:ℝ)*(f j-a)) atTop (𝓝 b)

namespace Expansion
variable {n : ℕ → ℕ} {f g : ℕ → ℝ} {a b c d : ℝ}

lemma congr (h : Expansion n f a b) (e : f =ᶠ[atTop] g) : Expansion n g a b :=
  ⟨h.limit.congr' e, h.first.congr' (by filter_upwards [e] with j hj; rw [hj])⟩

lemma convert (h : Expansion n f a b) (ha : a = c) (hb : b = d) : Expansion n f c d :=
  ha ▸ hb ▸ h

lemma const (n : ℕ → ℕ) (a : ℝ) : Expansion n (fun _ => a) a 0 :=
  ⟨tendsto_const_nhds,by simp⟩

lemma sub (h : Expansion n f a b) (l : Expansion n g c d) :
    Expansion n (fun j => f j - g j) (a-c) (b-d) := by
  refine ⟨h.limit.sub l.limit, (h.first.sub l.first).congr' ?_⟩
  filter_upwards with j
  ring

lemma mul (h : Expansion n f a b) (l : Expansion n g c d) :
    Expansion n (fun j => f j * g j) (a*c) (b*c+a*d) := by
  refine ⟨h.limit.mul l.limit, ((h.first.mul l.limit).add (l.first.const_mul a)).congr' ?_⟩
  filter_upwards with j
  ring

lemma const_mul (h : Expansion n f a b) (s : ℝ) :
    Expansion n (fun j => s*f j) (s*a) (s*b) := by
  simpa using (const n s).mul h

lemma div (h : Expansion n f a b) (l : Expansion n g c d) (hc : c ≠ 0) :
    Expansion n (fun j => f j / g j) (a/c) ((b*c-a*d)/(c*c)) := by
  refine ⟨h.limit.div l.limit hc, ?_⟩
  apply (((h.first.mul_const c).sub (l.first.const_mul a)).div
    (l.limit.mul_const c) (mul_ne_zero hc hc)).congr'
  filter_upwards [l.limit.eventually (isOpen_ne.mem_nhds hc)] with j hj
  have hg : g j ≠ 0 := hj
  simp only [Pi.div_apply]
  field_simp
  ring

end Expansion

namespace Slice
variable {n k : ℕ → ℕ} {D : ℤ} (h : Slice n k D)

include h
lemma shifted_expansion (v : ℕ) :
    Expansion n (fun j => ((k j:ℝ)-v)/((n j:ℝ)-v))
      (3/4) ((3-(D:ℝ)-v)/4) := by
  refine ⟨h.shifted v,?_⟩
  have ht := (tendsto_const_nhds (x := (3-(D:ℝ)-v)/4)).div (h.shifted_n v) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [h.grows.eventually (eventually_ge_atTop (v+1))] with j hj
  have hn : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  have hv : (n j:ℝ)-v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n j ≠ v by omega))
  simp only [Pi.div_apply]
  have he : (D:ℝ) = 3*((n j:ℝ)+1) - 4*k j := (h.offset_real j).symm
  rw [he]
  field_simp
  ring

lemma falling_expansion (v : ℕ) :
    Expansion n (fun j => ((k j).descFactorial v:ℝ)/(n j).descFactorial v)
      ((3/4)^v) ((3/4)^v * ((v:ℝ)*(3-D)/3 - (v:ℝ)*(v-1)/6)) := by
  induction v with
  | zero => simpa using (Expansion.const n 1)
  | succ v ih =>
    apply Expansion.congr (((h.shifted_expansion v).mul ih).convert (pow_succ' _ _).symm ?_)
    · filter_upwards [h.grows.eventually (eventually_ge_atTop v),
        h.grows_k.eventually (eventually_ge_atTop v)] with j hn hk
      simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub hk,div_mul_div_comm]
    · rw [Nat.cast_succ,pow_succ]
      ring

lemma recip_expansion (r : ℕ) :
    Expansion n (fun j => ((n j:ℝ)/(k j:ℝ))^r) ((4/3)^r)
      (-(4/3)^r * r * (3-(D:ℝ))/3) := by
  have key := (Expansion.const n 1).div (h.shifted_expansion 0) (by norm_num)
  simp only [Nat.cast_zero,sub_zero,one_div,inv_div] at key
  induction r with
  | zero => simpa using Expansion.const n 1
  | succ r ih =>
    simp only [pow_succ]
    apply (ih.mul key).convert <;> push_cast <;> ring

lemma shifted_n_expansion (v : ℕ) :
    Expansion n (fun j => ((n j:ℝ)-v)/n j) 1 (-(v:ℝ)) := by
  refine ⟨h.shifted_n v,?_⟩
  apply (tendsto_const_nhds (x := -(v:ℝ))).congr'
  filter_upwards [h.grows.eventually (eventually_ge_atTop 1)] with j hj
  have hn : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  field_simp
  ring

lemma kernel_expansion (r v : ℕ) :
    Expansion n (fun j => (n j:ℝ)^r * (kernel (n j) (k j) r v:ℝ))
      ((3/4)^v*(4/3)^r)
      ((3/4)^v*(4/3)^r*(((v:ℝ)-r)*(3-(D:ℝ))/3 - (v:ℝ)*(v-1)/6)) := by
  apply Expansion.congr (((h.falling_expansion v).mul (h.recip_expansion r)).convert rfl (by ring))
  filter_upwards with j
  simp only [kernel,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow]
  rw [div_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma pair_expansion :
    Expansion n (fun j => (n j:ℝ)^3 * (3*(kernel (n j) (k j) 2 3 : ℝ) -
        4*(kernel (n j) (k j) 2 4 : ℝ))) (3/4 * (D:ℝ)) (D * ((3-(D:ℝ))/4 + 3/2)) := by
  have t := ((h.kernel_expansion 2 3).const_mul D).div (h.shifted_n_expansion 3) one_ne_zero
  apply Expansion.congr (t.convert (by norm_num; ring) (by push_cast; ring))
  filter_upwards [h.grows.eventually (eventually_ge_atTop 4),
    h.grows_k.eventually (eventually_ge_atTop 3)] with j hn hk
  have hn' : (n j:ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  have hk' : (k j:ℝ) ≠ 0 := by exact_mod_cast (show k j ≠ 0 by omega)
  have hn3 : (n j:ℝ)-3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n j ≠ 3 by omega))
  have hnF : ((n j).descFactorial 3 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show 3 ≤ n j by omega)).ne'
  have n4 : ((n j).descFactorial 4:ℝ) = (n j-3:ℝ) * (n j).descFactorial 3 := by
    rw [Nat.descFactorial_succ _ 3,Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have k4 : ((k j).descFactorial 4:ℝ) = (k j-3:ℝ) * (k j).descFactorial 3 := by
    rw [Nat.descFactorial_succ _ 3,Nat.cast_mul,Nat.cast_sub hk]
    norm_num
  simp only [kernel,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
    Nat.cast_ofNat,n4,k4,← h.offset_real j]
  field_simp
  ring

end Slice
end Subtree
