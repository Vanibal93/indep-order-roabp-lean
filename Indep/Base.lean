module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

abbrev F := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bool

@[simp] theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

theorem plus_self (a : F) : a + a = 0 := by revert a; decide

def eqBit {X : Type} (x y : X) : F := if x = y then 1 else 0

def bit (x : Bool) : F := if x then 1 else 0

theorem data_eq (a b : Bool) : 1 + bit a + bit b = eqBit a b := by
  cases a <;> cases b <;> simp [bit,eqBit,plus_self]

end Indep
