module
public import Indep.Mass
public import Indep.Partner


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

namespace Local
variable {k : ℕ}
abbrev Pay (k : ℕ) := Fin k → Fin k → ℝ
structure Valid (q : Pay k) : Prop where
  diag : ∀ j, q j j = 0
  bounds : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1

def score (q : Pay k) (x : Bits k) (p : Equiv.Perm (Fin k)) : ℝ :=
  ∑ i, q (p (pos x i true)) (p (pos x i false))

theorem move_two (a b c d : Fin k) (h : a ≠ b) (h' : c ≠ d) :
    ∃ e : Equiv.Perm (Fin k), e a = c ∧ e b = d := by
  let τ := Equiv.swap a c
  have h1 : τ a = c := Equiv.swap_apply_left a c
  have h2 : c ≠ τ b := h1 ▸ τ.injective.ne h
  refine ⟨τ.trans (Equiv.swap (τ b) d),?_,?_⟩
  · rw [Equiv.trans_apply,h1,Equiv.swap_apply_of_ne_of_ne h2 h']
  · exact Equiv.swap_apply_left _ _

theorem common_mean {q : Pay k} (hq : Valid q) :
    ∃ μ : ℝ, (0 ≤ μ ∧ μ ≤ 1) ∧ ∀ a b : Fin k, a ≠ b →
      avg (fun p : Equiv.Perm (Fin k) => q (p a) (p b)) = μ := by
  by_cases h : ∃ a b : Fin k, a ≠ b
  · obtain ⟨a,b,h⟩ := h
    let f (p : Equiv.Perm (Fin k)) := q (p a) (p b)
    refine ⟨avg f,⟨?_,?_⟩,?_⟩
    · exact (avg_const (Ω := Equiv.Perm (Fin k)) 0).symm.le.trans
        (avg_mono (fun p => (hq.bounds (p a) (p b)).1))
    · exact avg_le (fun p => (hq.bounds (p a) (p b)).2)
    intro c d h'
    obtain ⟨e,ha,hb⟩ := move_two a b c d h h'
    have eq (p : Equiv.Perm (Fin k)) : q (p c) (p d) = f (Equiv.mulRight e p) := by
      change _ = q (p (e a)) (p (e b))
      rw [ha,hb]
    simp only [eq]
    exact avg_equiv _ _
  · exact ⟨0,by norm_num,fun a b hn => False.elim (h ⟨a,b,hn⟩)⟩

theorem sum_off {k : ℕ} (c : ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, if i = j then (0:ℝ) else c) = k * ((k:ℝ)-1) * c := by
  have hh (i : Fin k) : (∑ j : Fin k, if i = j then (0:ℝ) else c) = k*c - c := by
    have he (j : Fin k) : (if i = j then (0:ℝ) else c) = c - (if i = j then c else 0) := by
      split <;> simp
    simp [he,sum_sub_distrib]
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable {q : Pay k} {μ : ℝ}
theorem sum_pay (hq : Valid q)
    (h : ∀ a b : Fin k, a ≠ b → avg (fun p : Equiv.Perm (Fin k) => q (p a) (p b)) = μ) :
    (∑ a, ∑ b, q a b) = k * ((k:ℝ)-1) * μ := by
  have hh (a b : Fin k) : avg (fun p : Equiv.Perm (Fin k) => q (p a) (p b)) =
      if a = b then 0 else μ := by
    split
    · subst b; simp [hq.diag,avg_const]
    · exact h _ _ (by assumption)
  have eq (p : Equiv.Perm (Fin k)) : (∑ a, ∑ b, q (p a) (p b)) = ∑ a, ∑ b, q a b := by
    simp only [Equiv.sum_comp]
    exact Equiv.sum_comp p (fun a => ∑ b, q a b)
  rw [← avg_const (Ω := Equiv.Perm (Fin k)) (∑ a, ∑ b, q a b)]
  conv_lhs => arg 1; ext p; rw [← eq p]
  simp only [avg_sum,hh]
  exact sum_off μ

theorem score_mean
    (h : ∀ a b : Fin k, a ≠ b → avg (fun p : Equiv.Perm (Fin k) => q (p a) (p b)) = μ)
    (x : Bits k) : avg (score q x) = pairsAt x * μ := by
  unfold score
  rw [avg_sum]
  have he (i : Fin (pairsAt x)) : pos x i true ≠ pos x i false := by
    intro e
    have : (i,true) = (i,false) := pos_inj x e
    simp at this
  simp only [fun i => h _ _ (he i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem opposite_bound (x : Bits k) :
    (∑ i, ∑ j, flag (x i ≠ x j)) ≤ 2 * k * (pairsAt x:ℝ) := by
  have split (a b : Bool) : flag (a ≠ b) =
      flag (a = true) * flag (b = false) + flag (a = false) * flag (b = true) := by
    cases a <;> cases b <;> simp [flag]
  have hh (a : Bool) : ∑ i, flag (x i = a) = (numBits x a:ℝ) := by
    unfold flag numBits
    rw [card_filter,Nat.cast_sum]
    exact sum_congr rfl (fun i _ => by by_cases e : x i = a <;> simp [e])
  simp only [split,sum_add_distrib, ← mul_sum, ← sum_mul, hh]
  have h1 : (numBits x true:ℝ) ≤ k := by exact_mod_cast (show numBits x true ≤ k by have := split_count x; omega)
  have h2 : (numBits x false:ℝ) ≤ k := by exact_mod_cast (show numBits x false ≤ k by have := split_count x; omega)
  rw [pairsAt,Nat.cast_min]
  rcases le_total (numBits x true:ℝ) (numBits x false:ℝ) with ht|ht
  · rw [min_eq_left ht]; nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (numBits x true) : (0:ℝ) ≤ _)]
  · rw [min_eq_right ht]; nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (numBits x false) : (0:ℝ) ≤ _)]

theorem pairs_mean (k : ℕ) : ((k:ℝ)-1)/4 ≤ avg (fun x : Bits k => (pairsAt x:ℝ)) := by
  have hh := avg_mono (fun x : Bits k => opposite_bound x)
  have he (i j : Fin k) : avg (fun x : Bits k => flag (x i ≠ x j)) =
      if i = j then 0 else 1/2 := by
    split
    · subst j; simp [flag,avg_const]
    · exact Matching.opposite (by assumption)
  simp only [avg_sum,he, sum_off,avg_mul] at hh
  by_cases hz : k = 0
  · subst k
    apply le_trans _ ((avg_const (Ω := Bits 0) 0).symm.le.trans (avg_mono
      (fun x : Bits 0 => Nat.cast_nonneg (α := ℝ) (pairsAt x))))
    norm_num
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
    linarith

def mean (q : Pay k) := avg (fun x : Bits k => avg (score q x))
theorem mean_lower {L : ℕ} (hq : Valid q) (hd : k ≤ 2*L) :
    (∑ i, ∑ j, q i j) ≤ (8*(L:ℝ))*mean q := by
  obtain ⟨z,⟨hz,_⟩,he⟩ := common_mean hq
  have hm : mean q = z * avg (fun x : Bits k => (pairsAt x:ℝ)) := by
    simp only [mean,score_mean he, mul_comm _ z,avg_mul]
  rw [sum_pay hq he,hm]
  have hk : (k:ℝ) ≤ 2*L := by exact_mod_cast hd
  have hn : (0:ℝ) ≤ avg (fun x : Bits k => (pairsAt x:ℝ)) :=
    (avg_const (Ω := Bits k) 0).symm.le.trans (avg_mono (fun _ => Nat.cast_nonneg _))
  have ha := mul_le_mul_of_nonneg_left (pairs_mean k) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hb := mul_le_mul_of_nonneg_right hk hn
  nlinarith [mul_le_mul_of_nonneg_right (ha.trans hb) hz]

end Local

end B
end Indep

