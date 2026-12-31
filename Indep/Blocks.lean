module
public import Indep.Factor

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

abbrev Mat (w : ℕ) := Matrix (Fin w) (Fin w) F
variable {X Y : Type} {w m r p : ℕ}

def widthCost (a b : Fin (m+1) → ℕ) := ∑ j, min (a j) (b j)
def gap {n : ℕ} (a b : Fin n → ℕ) := ∑ j, (a j - b j + (b j - a j))

/-- First m full blocks, followed by a final tail (possibly empty).
Each cut has exactly one state index. -/
theorem block_paths (a b : Fin (m+1) → ℕ) (D : Fin (m+1) → X → Y → Mat w)
    (h : ∀ j u v, Via (2 ^ min (a j) (b j)) (fun x y => D j x y u v))
    (s t : Fin w) :
    Via (w^m * 2^widthCost a b)
      (fun x y => ((List.ofFn (fun j => D j x y)).prod) s t) := by
  induction m generalizing s with
  | zero => simpa [widthCost, List.ofFn_succ] using h 0 s t
  | succ m ih =>
    let R (x : X) (y : Y) := (List.ofFn (fun j : Fin (m+1) => D j.succ x y)).prod
    have e := via_sum (fun u x y => D 0 x y s u * R x y u t)
      (fun u => (h 0 s u).mul (ih (fun j => a j.succ) (fun j => b j.succ)
        (fun j => D j.succ) (fun j => h j.succ) u))
    rw [Fintype.card_fin] at e
    have ce : w^(m+1) * 2^widthCost a b =
        w * (2^min (a 0) (b 0) *
          (w^m * 2^widthCost (fun j : Fin (m+1) => a j.succ) (fun j => b j.succ))) := by
      unfold widthCost
      rw [Fin.sum_univ_succ, pow_add, pow_succ]
      ring
    rw [ce]
    simpa only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, R] using e

theorem gap_accounting (a b : Fin (m+1) → ℕ)
    (mass : 2*r + ∑ j, (a j + b j) = 2*p) :
    2*(r + widthCost a b) + gap a b = 2*p := by
  rw [← mass, mul_add, add_assoc, widthCost, gap, Finset.mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  omega

/-- The diagonal is genuine substitution of fixed bits. No shared
indeterminate is introduced. Off-diagonal values are unrestricted. -/
theorem sliced_via (a b : Fin (m+1) → ℕ) (u : X → Bits r) (v : Y → Bits r)
    (D : Bits r → Fin (m+1) → X → Y → Mat w)
    (h : ∀ z j i k, Via (2^min (a j) (b j)) (fun x y => D z j x y i k))
    (s t : Fin w) (A : X → Y → F)
    (diag : ∀ z x y, u x = z → v y = z →
        A x y = (List.ofFn (fun j => D z j x y)).prod s t) :
    Via (2^r * (w^m * 2^widthCost a b)) (fun x y => A x y * eqBit (u x) (v y)) := by
  have e := via_slices u v
    (fun z x y => (List.ofFn (fun j => D z j x y)).prod s t)
    (fun z => block_paths a b (D z) (h z) s t)
  convert e using 1
  funext i j
  by_cases hxy : u i = v j
  · rw [diag (u i) i j rfl hxy.symm, mul_comm]
  · simp [eqBit,hxy]

/-- Integer form of rank ≤ w^m 2^(p − T/2), without rounding odd T. -/
theorem rank_budget [Fintype Y] {A : X → Y → F} {T : ℕ}
    (a b : Fin (m+1) → ℕ)
    (mass : 2*r + ∑ j, (a j + b j) = 2*p) (ht : T ≤ gap a b)
    (h : Via (2^r * (w^m * 2^widthCost a b)) A) :
    (Matrix.of A).rank ^ 2 * 2^T ≤ (w^m)^2 * 2^(2*p) := by
  have g := gap_accounting a b mass
  calc
    _ ≤ (2^r * (w^m * 2^widthCost a b))^2 * 2^gap a b :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h.rank 2)
        (Nat.pow_le_pow_right (by decide) ht)
    _ = _ := by
      rw [← g, pow_add, pow_mul', pow_add]
      ring

/-- Any partition of an arbitrary read order, constants allowed. A list
position is the program position and not the name of its variable. -/
structure Program (V : Type) (w m : ℕ) where
  blocks : Fin (m+1) → List V
  once : ((List.ofFn blocks).flatten).Nodup
  step : V → Bool → Mat w
  left : Fin (m+1) → Mat w
  right : Fin (m+1) → Mat w
  src : Fin w
  dst : Fin w

variable {V : Type}

def Program.chunk (P : Program V w m) (j : Fin (m+1)) (input : V → Bool) : Mat w :=
  P.left j * ((P.blocks j).map (fun v => P.step v (input v))).prod * P.right j

def Program.eval (P : Program V w m) (input : V → Bool) : F :=
  (List.ofFn (fun j => P.chunk j input)).prod P.src P.dst

/-- A layout records the live projections before any choice of slice.
The agreement hypothesis speaks only about input bits at their positions. -/
structure Layout (P : Program V w m) (u : X → Bits r) (v : Y → Bits r)
    (input : X → Y → V → Bool) where
  a : Fin (m+1) → ℕ
  b : Fin (m+1) → ℕ
  row : ∀ j, X → Bits (a j)
  col : ∀ j, Y → Bits (b j)
  fill : ∀ j, Bits r → Bits (a j) → Bits (b j) → V → Bool
  agree : ∀ z x y, u x = z → v y = z → ∀ j i, i ∈ P.blocks j →
      input x y i = fill j z (row j x) (col j y) i

theorem sliced_rank [Fintype Y] (P : Program V w m) (u : X → Bits r) (v : Y → Bits r)
    (input : X → Y → V → Bool) (L : Layout P u v input)
    (mass : 2*r + ∑ j, (L.a j + L.b j) = 2*p) :
    (Matrix.of (fun x y => P.eval (input x y) * eqBit (u x) (v y))).rank ^ 2 *
      2 ^ (∑ j : Fin m, (L.a j.castSucc - L.b j.castSucc +
        (L.b j.castSucc - L.a j.castSucc))) ≤ (w^m)^2 * 2^(2*p) := by
  apply rank_budget L.a L.b mass
  · unfold gap
    rw [Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  apply sliced_via L.a L.b u v
    (fun z j x y => P.chunk j (L.fill j z (L.row j x) (L.col j y)))
    (fun z j i k => via_local (L.row j) (L.col j)
      (fun s t => P.chunk j (L.fill j z s t) i k)) P.src P.dst
  intro z x y hx hy
  have eq : (fun j => P.chunk j (input x y)) =
      (fun j => P.chunk j (L.fill j z (L.row j x) (L.col j y))) := by
    funext j
    unfold Program.chunk
    rw [List.map_congr_left (l := P.blocks j) (f := fun i => P.step i (input x y i))
      (g := fun i => P.step i (L.fill j z (L.row j x) (L.col j y) i))
      (fun i hi => congrArg (P.step i) (L.agree z x y hx hy j i hi))]
  unfold Program.eval
  rw [eq]

end Indep
