module
public import Indep.Main

public import Mathlib.Algebra.MvPolynomial.Degrees
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial
variable {n L : ℕ} {K CL : ℝ} (G : Cycle n L K)

theorem degree_ml (f : Poly n L) (v : Var n L) : degreeOf v (ml f) ≤ 1 := by
  unfold ml
  apply le_trans (degreeOf_sum_le _ _ _)
  apply Finset.sup_le
  intro x _
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ w : Var n L, if v = w then 1 else 0 := by
      apply sum_le_sum
      intro w _
      refine (degreeOf_add_le _ _ _).trans ?_
      rw [degreeOf_C,max_le_iff]
      refine ⟨(degreeOf_add_le _ _ _).trans ?_,by omega⟩
      rw [degreeOf_one,degreeOf_X]
      simp
    _ = 1 := by simp

theorem primary_multilinear (i : Fin 3) (v : Var n L) : degreeOf v (P G i) ≤ 1 :=
  degree_ml (raw G i) v

theorem test_card (n L : ℕ) :
    Fintype.card (Test n L) = n*(2*L).choose 2 + 1 := by
  simp [Test,Two,Fintype.card_finset_len]

theorem generators_le (hl : 1 ≤ L) :
    3 + Fintype.card (Triple n L) + Fintype.card (Var n L) ≤
      3 + (varCount (n*L) L)^3 + varCount (n*L) L := by
  have hs : Function.Injective (selector (n := n) (L := L) 0) :=
    fun _ _ h => Sum.inr.inj (Prod.mk.inj (Sum.inr.inj h)).2
  have hh := (Fintype.card_le_of_injective _ hs).trans_eq (variable_count hl)
  rw [variable_count hl]
  unfold Triple
  rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc,← pow_two,← pow_succ]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.pow_le_pow_left hh 3) _) _

theorem width_polynomial (C : ℕ) (hu : (L:ℝ) ≤ C * log₂ ↑(n*L))
    (hn : 1 ≤ n) (hl : 1 ≤ L) : 2^(2*L) ≤ (varCount (n*L) L)^(2*C) := by
  have hn' : 0 < n*L := Nat.mul_pos hn hl
  suffices h : (2:ℝ)^(2*L) ≤ (↑(n*L):ℝ)^(2*C) by
    have h1 : 2^(2*L) ≤ (n*L)^(2*C) := by exact_mod_cast h
    apply h1.trans
    apply Nat.pow_le_pow_left
    unfold varCount
    nlinarith [Nat.le_mul_of_pos_right (n*L) hl]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  have ht := mul_le_mul_of_nonneg_right hu (by linarith [log_lower] : (0:ℝ) ≤ Real.log 2)
  unfold log₂ at ht
  rw [mul_assoc,div_mul_cancel₀ _ (by linarith [log_lower])] at ht
  push_cast at ht
  linarith

include G in
theorem star_width_poly (hu : (L:ℝ) ≤ CL * log₂ ↑(n*L)) :
    2^(2*L) ≤ (varCount (n*L) L)^(2*⌈CL⌉₊) := by
  have hn : (1:ℝ) ≤ ↑(n*L) := by exact_mod_cast Nat.mul_pos G.nv G.degree
  have he := mul_le_mul_of_nonneg_right (Nat.le_ceil CL)
    (div_nonneg (Real.log_nonneg hn) (by linarith [log_lower] : (0:ℝ) ≤ Real.log 2))
  exact width_polynomial _ (hu.trans he) G.nv G.degree

end B
end Indep

