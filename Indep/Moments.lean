module
public import Indep.Base
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ w, f w) / Fintype.card Ω

def chance {Ω : Type} [Fintype Ω] (E : Ω → Prop) :=
  avg (fun x => if E x then 1 else 0)

def signSum {k : ℕ} (b : Bits k) : ℝ := ∑ i, if b i then (1:ℝ) else -1

theorem sign_rec (n : ℕ) (f : ℝ → ℝ) :
    avg (fun x : Bits (n+1) => f (signSum x)) =
    (avg (fun x : Bits n => f (1 + signSum x)) +
     avg (fun x : Bits n => f (-1 + signSum x))) / 2 := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
    (fun x => f (signSum x)), Fintype.sum_prod_type, Fintype.sum_bool]
  have step (b : Bool) (x : Bits n) :
      signSum (k := n+1) (Fin.cons b x) = (if b then 1 else -1) + signSum x := by
    unfold signSum
    rw [Fin.sum_univ_succ]
    simp
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, step, ↓reduceIte, Bool.false_eq_true,
    card_bits, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  push_cast
  ring

theorem second_moment (k : ℕ) (a : ℝ) :
    avg (fun x : Bits k => (a + signSum x)^2) = a^2 + k := by
  induction k generalizing a with
  | zero => simp [avg, signSum, Bits]
  | succ n ih =>
    rw [sign_rec n (fun s => (a+s)^2)]
    simp only [← add_assoc, ih, Nat.cast_succ]
    ring

theorem fourth_moment (k : ℕ) (a : ℝ) :
    avg (fun x : Bits k => (a + signSum x)^4) =
      a^4 + 6*a^2*k + 3*(k:ℝ)^2 - 2*k := by
  induction k generalizing a with
  | zero => simp [avg, signSum, Bits]
  | succ n ih =>
    rw [sign_rec n (fun s => (a+s)^4)]
    simp only [← add_assoc, ih, Nat.cast_succ]
    ring

theorem fourth_bound (k : ℕ) (a : ℝ) :
    avg (fun x : Bits k => (a + signSum x)^4) ≤ 3*(a^2 + k)^2 := by
  rw [fourth_moment]
  nlinarith [sq_nonneg (a^2), Nat.cast_nonneg (α := ℝ) k]

/-- A pointwise quadratic minorant for the event, integrated on the cube.
This gives the same constant as Paley–Zygmund without a measure space. -/
theorem shifted_tail {k : ℕ} (hk : 0 < k) (a : ℝ) :
    1/12 ≤ chance (fun x : Bits k => Real.sqrt (k/2 : ℝ) ≤ |a + signSum x|) := by
  let μ : ℝ := a^2+k
  have hp : 0 < μ := by unfold μ; positivity
  let X (x : Bits k) := a + signSum x
  let I (x : Bits k) : ℝ := if Real.sqrt (k/2 : ℝ) ≤ |X x| then 1 else 0
  have pt (x : Bits k) :
      12*μ*(X x)^2 - (X x)^4 - 6*μ^2 ≤ 36*μ^2 * I x := by
    unfold I
    split
    · nlinarith [sq_nonneg ((X x)^2 - 6*μ), sq_nonneg μ]
    · rename_i hx
      have lt : (X x)^2 < k/2 := by
        by_contra! h
        exact hx (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; exact h⟩)
      have hl : (X x)^2 ≤ μ/2 := by unfold μ; nlinarith [sq_nonneg a]
      nlinarith [mul_le_mul_of_nonneg_left hl hp.le, sq_nonneg ((X x)^2)]
  have ag : 12*μ*avg (fun x => (X x)^2) - avg (fun x => (X x)^4) - 6*μ^2 ≤
      36*μ^2 * avg I := by
    have hh := sum_le_sum (s := univ) (fun i _ => pt i)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul, ← mul_sum] at hh
    unfold avg
    have hc : (0:ℝ) < Fintype.card (Bits k) := by simp only [card_bits]; positivity
    field_simp
    linarith
  have se : avg (fun x => (X x)^2) = μ := second_moment k a
  have fo : avg (fun x => (X x)^4) ≤ 3*μ^2 := fourth_bound k a
  rw [se] at ag
  change 1/12 ≤ avg I
  apply le_of_mul_le_mul_left _ (show 0 < 36*μ^2 by positivity)
  linarith

end Indep
