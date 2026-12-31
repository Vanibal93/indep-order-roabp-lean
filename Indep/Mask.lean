module
public import Indep.Base

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Matrix
open scoped Kronecker

def mask (a b c : F) := 1 + (1 + a) * (1 + b) * (1 + c)

theorem mask_main (a b c : F) :
    mask a b c * a = a ∧ mask a b c * b = b ∧ mask a b c * c = c := by
  revert a b c
  decide

def avoid {I : Type} [Fintype I] (f : I → F) := ∏ i, (1 + f i)

theorem avoid_hit {I : Type} [Fintype I] (f : I → F) (i : I) (h : f i ≠ 0) :
    avoid f = 0 := by
  have e : f i = 1 := (by decide : ∀ x : F, x ≠ 0 → x = 1) _ h
  exact prod_eq_zero (mem_univ i) (by rw [e, plus_self])

theorem mask_triple {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → F) (g : J → F) (h : K → F) (i : I) (j : J) (k : K) :
    mask (avoid f) (avoid g) (avoid h) * (f i * g j * h k) = 0 := by
  by_cases a : f i = 0
  · simp [a]
  by_cases b : g j = 0
  · simp [b]
  by_cases c : h k = 0
  · simp [c]
  simp [avoid_hit f i a, avoid_hit g j b, avoid_hit h k c, mask, plus_self]

theorem boolean_kills (u B : F) : B * (u^2 - u) = 0 := by revert u B; decide

/-- Match slots at different owners cannot collide. Each local matching
is represented by an injective enumeration of its used ends. -/
theorem global_pair_disjoint {E V : Type} (owner : E → V)
    (r : V → ℕ) (edge : ∀ v, Fin (r v) × Bool → E)
    (ho : ∀ v a, owner (edge v a) = v) (hi : ∀ v, Function.Injective (edge v)) :
    Function.Injective (fun s : Σ v, Fin (r v) × Bool => edge s.1 s.2) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ e
  change edge v a = edge w b at e
  have : v = w := (ho v a).symm.trans ((congrArg owner e).trans (ho w b))
  subst w
  rw [hi v e]

def ones (n : ℕ) : Matrix (Bits n) (Bits n) F := of fun _ _ => 1
abbrev Axes (r s t : ℕ) := Bits r × (Bits s × Bits t)
def H (r s t : ℕ) : Matrix (Axes r s t) (Axes r s t) F :=
  of fun x y => mask (eqBit x.1 y.1) (eqBit x.2.1 y.2.1) (eqBit x.2.2 y.2.2)

theorem ones_nil {n : ℕ} (hn : 0 < n) : ones n * ones n = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [ones, of_apply, Finset.sum_const, card_univ, card_bits,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Matrix.zero_apply]
  have : (2 : F) = 0 := by decide
  rw [this, zero_pow hn.ne']

theorem plus_involution {n : ℕ} (hn : 0 < n) :
    (ones n + 1) * (ones n + 1) = 1 := by
  rw [add_mul, mul_add, ones_nil hn, one_mul, mul_one, zero_add, ← add_assoc]
  have h : ones n + ones n = 0 := by ext; exact plus_self _
  rw [h, zero_add]

theorem mask_expansion (r s t : ℕ) :
    H r s t = ones r ⊗ₖ (ones s ⊗ₖ ones t) +
      (ones r + 1) ⊗ₖ ((ones s + 1) ⊗ₖ (ones t + 1)) := by
  ext i j
  simp [H, mask, kroneckerMap_apply, ones, Matrix.one_apply, eqBit, mul_assoc]
  split_ifs <;> rfl

theorem mask_square {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    H r s t * H r s t = 1 := by
  rw [mask_expansion, add_mul, mul_add, mul_add]
  simp only [← mul_kronecker_mul, plus_involution hr, plus_involution hs,
    plus_involution ht, one_kronecker_one]
  simp only [mul_add, add_mul, mul_one, one_mul, ones_nil hr, ones_nil hs,
    ones_nil ht, zero_add, zero_kronecker, ← add_assoc]
  have h : ones r ⊗ₖ (ones s ⊗ₖ ones t) + ones r ⊗ₖ (ones s ⊗ₖ ones t) = 0 := by
    ext; exact plus_self _
  rw [h, zero_add]

theorem mask_rank {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    (H r s t).rank = 2 ^ (r+s+t) := by
  have h := Matrix.rank_mul_le_left (H r s t) (H r s t)
  rw [mask_square hr hs ht, rank_one] at h
  have e := le_antisymm (Matrix.rank_le_card_width (H r s t)) h
  simpa only [Axes, Fintype.card_prod, card_bits, pow_add, mul_assoc] using e

end Indep
