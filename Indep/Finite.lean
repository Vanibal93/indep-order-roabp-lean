module
public import Indep.Conclusion

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Real

/-- A restricted identity on a cube of variable shape. The data include
one program per term. No resource bound is placed on R, Q, B or u. -/
structure Restricted (I J U : Type) [Fintype I] [Fintype J] [Fintype U] (m : ℕ) where
  r : ℕ
  s : ℕ
  t : ℕ
  A : I → Term (Axes r s t) (Axes r s t) (r+s+t) m
  c : I → Fin 3
  R : Axes r s t → Axes r s t → J → F
  Q : Axes r s t → Axes r s t → J → F
  B : Axes r s t → Axes r s t → U → F
  u : Axes r s t → Axes r s t → U → F
  legal : ∀ x y j, LegalTriple x y (Q x y j)
  align : ∀ i x y, eqBit ((A i).u x) ((A i).v y) = primary x y (c i)
  identity : ∀ x y, 1 =
      (∑ i, (A i).program.eval ((A i).input x y) * primary x y (c i)) +
      (∑ j, R x y j * Q x y j) + (∑ v, B x y v * ((u x y v)^2 - u x y v))

variable {I J U Ω : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype Ω] [Nonempty Ω]
variable {n L W m : ℕ}

def Restricted.empty (D : Restricted I J U m) : Prop := D.r = 0 ∨ D.s = 0 ∨ D.t = 0

/-- Finite conditional reduction. No independence between the bad events
of different orders is assumed. -/
theorem union_rank (c : ℝ) (D : Ω → Restricted I J U m)
    (hw : ∀ x i, ((D x).A i).width ≤ W)
    (mass : chance (fun x => (D x).empty) ≤ 6 * n * exp (-(L:ℝ)/100))
    (tails : ∀ i, chance (fun x => (((D x).A i).imbalance:ℝ) <
      rho * m * √(blockSize W:ℝ)) ≤ exp (-c*m))
    (small : 6 * n * exp (-(L:ℝ)/100) + Fintype.card I * exp (-c*m) < 1) :
    2^(2*m) ≤ Fintype.card I := by
  obtain ⟨x,hx,hg⟩ := select_restriction n L m c (fun x => (D x).empty)
    (fun i x => (((D x).A i).imbalance:ℝ) < rho * m * √(blockSize W:ℝ)) mass tails small
  unfold Restricted.empty at hx
  push Not at hx
  exact certificate_bound (Nat.pos_of_ne_zero hx.1) (Nat.pos_of_ne_zero hx.2.1)
    (Nat.pos_of_ne_zero hx.2.2) (D x).A (D x).c (D x).R (D x).Q (D x).B (D x).u
    (D x).legal (D x).align (D x).identity (fun i =>
      enough_of_imbalance ((D x).A i).pos (hw x i) (le_of_not_gt (hg i)))

theorem finite_lower (c : ℝ) (D : Ω → Restricted I J U m)
    (hw : ∀ x i, ((D x).A i).width ≤ W)
    (mass : chance (fun x => (D x).empty) ≤ 6 * n * exp (-(L:ℝ)/100))
    (tails : ∀ i, chance (fun x => (((D x).A i).imbalance:ℝ) <
      rho * m * √(blockSize W:ℝ)) ≤ exp (-c*m))
    (slack : 6 * n * exp (-(L:ℝ)/100) + exp (-c*m/2) ≤ 1) :
    exp (c*m/2) ≤ Fintype.card I ∨ 2^(2*m) ≤ Fintype.card I := by
  rcases le_or_gt (exp (c*m/2)) (Fintype.card I:ℝ) with h|h
  · exact Or.inl h
  right
  apply union_rank c D hw mass tails
  apply lt_of_lt_of_le _ slack
  apply add_lt_add_right
  have e := mul_lt_mul_of_pos_right h (exp_pos (-c*m))
  rw [← exp_add, show c*m/2 + -c*m = -c*m/2 by ring] at e
  exact e

end Indep
