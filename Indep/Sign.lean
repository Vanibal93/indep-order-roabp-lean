module
public import Indep.Owner
public import Indep.Cut

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Real
def eta : ℝ := 1 / 12288
def rho : ℝ := eta / 24 * √(eta / 2)

theorem rho_pos : 0 < rho := by unfold rho eta; positivity

variable {I : Type} [Fintype I] [DecidableEq I]

theorem sign_tail (m b : ℕ) (k : I → ℕ) (a : I → ℝ) (hb : 0 < b)
    (hi : m ≤ 12288 * Fintype.card I) (hk : ∀ i, b ≤ 12288 * k i) :
    chance (fun w : ∀ i, Bits (k i) =>
      ∑ i, |a i + signSum (w i)| < rho * m * √(b:ℝ)) ≤
    exp (-eta * m / 96) := by
  have hη : 0 < eta := by unfold eta; norm_num
  have hm : eta*m ≤ (Fintype.card I : ℝ) := by
    have hv : (m:ℝ) ≤ 12288 * Fintype.card I := by exact_mod_cast hi
    unfold eta
    linarith
  let B (i : I) (x : Bits (k i)) := √((k i:ℝ)/2) ≤ |a i + signSum x|
  have hh := lower_tail B (t := 1/2) (p := 1/12) (by norm_num) (by norm_num)
    (fun i => shifted_tail (k := k i) (by have := hk i; omega) (a i))
  refine le_trans ?_ (le_trans hh (Real.exp_le_exp.mpr (by linarith)))
  apply avg_mono
  intro w
  have hp (i : I) : flag (B i (w i)) * √(eta / 2 * b) ≤ |a i + signSum (w i)| := by
    unfold flag
    split
    · rename_i he
      rw [one_mul]
      apply le_trans _ he
      apply Real.sqrt_le_sqrt
      have hc : (b:ℝ) ≤ 12288*(k i:ℝ) := by exact_mod_cast hk i
      unfold eta
      linarith
    · rw [zero_mul]; exact abs_nonneg _
  have ht := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [← sum_mul] at ht
  split
  · rename_i hlow
    have hlt : ∑ i, flag (B i (w i)) < (1-1/2)*(1/12)*Fintype.card I := by
      by_contra! h
      apply (not_le.mpr hlow)
      calc
        _ = (eta*m/24) * √(eta / 2 * b) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ eta/2)]
          unfold rho
          ring
        _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by linarith :
            eta*m/24 ≤ ∑ i, flag (B i (w i))) (Real.sqrt_nonneg _)) ht
    simp only [hlt, ↓reduceIte, le_refl]
  · split <;> norm_num

omit [Fintype I] [DecidableEq I] in
def groupBits (k : I → ℕ) :
    ((Σ i, Fin (k i)) → Bool) ≃ (∀ i, Bits (k i)) where
  toFun u i j := u ⟨i,j⟩
  invFun v s := v s.1 s.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Retained coins are partitioned by left endpoint. All other signs are
free to determine the shifts, even at a shared owner. -/
theorem exposed_sign_tail {E : Type} [Fintype E] (m b : ℕ) (k : I → ℕ)
    (useCoin : (Σ i, Fin (k i)) ↪ E)
    (shift : ({e : E // e ∉ Set.range useCoin} → Bool) → I → ℝ)
    (hb : 0 < b) (hi : m ≤ 12288 * Fintype.card I) (hk : ∀ i, b ≤ 12288 * k i) :
    chance (fun w : E → Bool =>
      ∑ i, |shift (fun e => w e.val) i +
        signSum (k := k i) (fun j => w (useCoin ⟨i,j⟩))| < rho * m * √(b:ℝ)) ≤
    exp (-eta * m / 96) := by
  let U := {e : E // e ∉ Set.range useCoin} → Bool
  let e : (E → Bool) ≃ (∀ i, Bits (k i)) × U :=
    (separate useCoin).trans (Equiv.prodCongr (groupBits k) (Equiv.refl U))
  let f (w : (∀ i, Bits (k i)) × U) :=
    flag ((∑ i, |shift w.2 i + signSum (w.1 i)|) < rho * m * √(b:ℝ))
  change avg (fun x => f (e x)) ≤ _
  rw [avg_equiv]
  have ha : avg f = avg (fun y : U => avg (fun x => f (x,y))) := by
    unfold avg
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_comm, ← div_div]
    simp only [div_eq_mul_inv, sum_mul]
  rw [ha]
  exact (avg_mono (fun y : U => sign_tail m b k (shift y) hb hi hk)).trans_eq (avg_const _)

end Indep
