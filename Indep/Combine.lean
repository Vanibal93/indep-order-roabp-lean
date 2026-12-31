module
public import Indep.Bridge
public import Indep.Reduction


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real (exp exp_le_exp exp_pos exp_le_one_iff)

theorem mix_failure {V : Type} [Fintype V] [Nonempty V] (bad : V → Prop) (f : V → ℝ)
    {a b : ℝ} (hbad : chance bad ≤ a) (hb : b ≤ 1) (ht : ∀ v, f v ≤ 1)
    (hg : ∀ v, ¬bad v → f v ≤ b) : avg f ≤ a + (1-a)*b := by
  have h (v) : f v ≤ b + (1-b)*flag (bad v) := by
    by_cases h : bad v
    · rw [flag,ite_eq_left h]; linarith [ht v]
    · rw [flag,ite_eq_right h,mul_zero,add_zero]; exact hg _ h
  apply le_trans (avg_mono h)
  rw [avg_add,avg_const,avg_mul]
  change b + (1-b)*chance bad ≤ _
  linarith [mul_le_mul_of_nonneg_left hbad (by linarith : 0 ≤ 1-b)]

def signProb (m : ℕ) := exp (-rate*m)
theorem sign_le (m : ℕ) : signProb m ≤ 1 := by
  apply exp_le_one_iff.mpr
  have := rate_pos
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
theorem count_le (N : ℕ) : crossProb N ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num)

theorem overlap {m N : ℕ} (hm : m ≤ N) :
    exp (-(N:ℝ)/80) ≤ crossProb N * signProb m := by
  rw [crossProb,signProb,← Real.exp_add,exp_le_exp]
  have hh : (m:ℝ) ≤ N := by exact_mod_cast hm
  unfold rate eta
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem total_loss {m N : ℕ} (hm : m ≤ N) :
    exp (-(N:ℝ)/80) + (1-exp (-(N:ℝ)/80)) *
      (crossProb N + (1-crossProb N)*signProb m) ≤ crossProb N + signProb m := by
  have h : 0 ≤ crossProb N + (1-crossProb N)*signProb m :=
    add_nonneg (exp_pos _).le (mul_nonneg (sub_nonneg.mpr (count_le N)) (exp_pos _).le)
  linarith [overlap hm, mul_nonneg (exp_pos (-(N:ℝ)/80)).le h]

variable {n L m b : ℕ} {K : ℝ} {i : Fin 3} {A : ABP n L}
    (D : CutOrder A (i+1) b m)
variable (G : Cycle n L K)

theorem integrate (hb : 0 < b) (mass : m*b ≤ n*L) (small : 20*b ≤ n*L)
    (mix : 256*(b:ℝ)/((n:ℝ)*L) + 16*K/Real.sqrt (L:ℝ) ≤ 1/20)
    (cond : ∀ o x π, (↑(n*L):ℝ)/3072 ≤ Z G o x π (payments D G o) →
      avg (fun s => flag (failure G o x π s D)) ≤ signProb m) :
    joint G (fun o x π s => flag (failure G o x π s D)) ≤ crossProb (n*L) + signProb m := by
  have hm : m ≤ n*L := le_trans (Nat.le_mul_of_pos_right m hb) mass
  refine le_trans ?_ (total_loss hm)
  unfold joint
  apply mix_failure _ _ (owner_failure D G mass small mix)
  · linarith [mul_nonneg (sub_nonneg.mpr (count_le (n*L))) (sub_nonneg.mpr (sign_le m))]
  · intro o; apply avg_le; intro x; apply avg_le; intro π; exact avg_le fun s => flag_le _
  intro o h
  have hw := crossing_tail D G o (not_not.mp h)
  rw [avg_joint] at hw ⊢
  let test (w : Sides G o × Shuffles G o) :=
    Z G o w.1 w.2 (payments D G o) < (↑(n*L):ℝ)/3072
  exact mix_failure test (fun w => avg (fun s => flag (failure G o w.1 w.2 s D))) hw
    (sign_le m) (fun w => avg_le (fun s => flag_le _))
    (fun w hh => cond o w.1 w.2 (le_of_not_gt hh))

end B
end Indep

