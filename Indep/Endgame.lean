module
public import Indep.Mask
public import Indep.Blocks

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

variable {X Y : Type} {m p r s t : ℕ}

theorem via_sigma {I : Type} [Fintype I] (d : I → ℕ) (A : I → X → Y → F)
    (h : ∀ i, Via (d i) (A i)) : Via (∑ i, d i) (fun x y => ∑ i, A i x y) := by
  unfold Via at h
  choose u v hv using h
  refine via_indices (I := Σ i, Fin (d i)) (by simp [Fintype.card_sigma])
    (fun x ij => u ij.1 x ij.2) (fun ij y => v ij.1 ij.2 y) ?_
  intro x y
  simp only [Fintype.sum_sigma,hv]

/-- A numerical budget expressed before taking logs. This is the exact
integer threshold corresponding to T ≥ 2m log₂(2w) + 2m. -/
def Enough (w m T : ℕ) : Prop := (2^(2*m) * w^m)^2 ≤ 2^T

theorem cost_after_loss {w T : ℕ} (a b : Fin (m+1) → ℕ)
    (mass : 2*r + ∑ j, (a j + b j) = 2*p) (ht : T ≤ gap a b)
    (loss : Enough w m T) :
    2^(2*m) * (2^r * (w^m * 2^widthCost a b)) ≤ 2^p := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have g := gap_accounting a b mass
  calc
    _ = (2^(2*m)*w^m)^2 * 2^(2*(r+widthCost a b)) := by rw [pow_mul' (2:ℕ) 2 (r+widthCost a b), pow_add]; ring
    _ ≤ 2^gap a b * 2^(2*(r+widthCost a b)) :=
      Nat.mul_le_mul_right _ (le_trans loss (Nat.pow_le_pow_right (by decide) ht))
    _ = (2^p)^2 := by rw [mul_comm, ← pow_add, g, pow_mul']

/-- Varying orders, layouts, slice lengths and widths are allowed.
Data on a successful restriction, with the loss condition kept separate. -/
structure Term (X Y : Type) (p m : ℕ) where
  V : Type
  width : ℕ
  program : Program V width m
  r : ℕ
  u : X → Bits r
  v : Y → Bits r
  input : X → Y → V → Bool
  layout : Layout program u v input
  mass : 2*r + ∑ j, (layout.a j + layout.b j) = 2*p

def Term.value (A : Term X Y p m) (x : X) (y : Y) :=
  A.program.eval (A.input x y) * eqBit (A.u x) (A.v y)

def Term.dim (A : Term X Y p m) := 2^A.r * (A.width^m * 2^widthCost A.layout.a A.layout.b)
def Term.imbalance (A : Term X Y p m) :=
  ∑ j : Fin m, (A.layout.a j.castSucc - A.layout.b j.castSucc +
      (A.layout.b j.castSucc - A.layout.a j.castSucc))

theorem Term.pos (A : Term X Y p m) : 0 < A.width :=
  Nat.zero_lt_of_lt A.program.src.isLt

theorem Term.expand (A : Term X Y p m) : Via A.dim A.value := by
  let P := A.program
  let L := A.layout
  apply sliced_via L.a L.b A.u A.v
    (fun z j x y => P.chunk j (L.fill j z (L.row j x) (L.col j y)))
    (fun z j i k => via_local (L.row j) (L.col j)
      (fun s t => P.chunk j (L.fill j z s t) i k)) P.src P.dst
  intro z x y hx hy
  have eq : (fun j => P.chunk j (A.input x y)) =
      (fun j => P.chunk j (L.fill j z (L.row j x) (L.col j y))) := by
    funext j
    unfold Program.chunk
    rw [List.map_congr_left (l := P.blocks j) (f := fun i => P.step i (A.input x y i))
      (g := fun i => P.step i (L.fill j z (L.row j x) (L.col j y) i))
      (fun i hi => congrArg (P.step i) (L.agree z x y hx hy j i hi))]
  exact congrArg (fun f : Fin (m+1) → Mat A.width => (List.ofFn f).prod P.src P.dst) eq

theorem Term.loss (A : Term X Y p m) (h : Enough A.width m A.imbalance) :
    2^(2*m) * A.dim ≤ 2^p := by
  apply cost_after_loss A.layout.a A.layout.b A.mass _ h
  unfold gap Term.imbalance
  rw [Fin.sum_univ_castSucc]
  exact Nat.le_add_right _ _

theorem rank_endgame {I : Type} [Fintype I] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (A : I → Term (Axes r s t) (Axes r s t) (r+s+t) m)
    (masked : ∀ x y, H r s t x y = ∑ i, (A i).value x y)
    (loss : ∀ i, Enough (A i).width m (A i).imbalance) :
    2^(2*m) ≤ Fintype.card I := by
  have h := (via_sigma (fun i => (A i).dim) (fun i => (A i).value)
    (fun i => (A i).expand)).rank
  have e : Matrix.of (fun x y => ∑ i, (A i).value x y) = H r s t := by
    ext x y; exact (masked x y).symm
  rw [e, mask_rank hr hs ht] at h
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(r+s+t))
  calc
    _ ≤ 2^(2*m) * ∑ i, (A i).dim := Nat.mul_le_mul_left _ h
    _ = ∑ i, 2^(2*m) * (A i).dim := mul_sum _ _ _
    _ ≤ ∑ _ : I, 2^(r+s+t) := sum_le_sum (fun i _ => (A i).loss (loss i))
    _ = _ := by simp

def primary (x y : Axes r s t) (c : Fin 3) :=
  if c = 0 then eqBit x.1 y.1 else if c = 1 then eqBit x.2.1 y.2.1 else eqBit x.2.2 y.2.2

theorem keep_primary (x y : Axes r s t) (c : Fin 3) :
    H r s t x y * primary x y c = primary x y c := by
  have h := mask_main (eqBit x.1 y.1) (eqBit x.2.1 y.2.1) (eqBit x.2.2 y.2.2)
  unfold primary
  split
  · exact h.1
  · split
    · exact h.2.1
    · exact h.2.2

def hit {n : ℕ} (x y : Bits n) (i : Fin n) := bit (x i) + bit (y i)

theorem eq_avoid {n : ℕ} (x y : Bits n) : avoid (hit x y) = eqBit x y := by
  by_cases h : x = y
  · subst y; simp [avoid, hit, plus_self, eqBit]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hd : hit x y i ≠ 0 := by
      unfold hit
      cases hx : x i <;> cases hy : y i <;> simp_all [bit]
    rw [avoid_hit _ i hd]
    simp [eqBit,h]

/-- A triple after specialization either vanished or picks one mismatch
per group. Multiple raw triples can map to the same predicate. -/
def LegalTriple (x y : Axes r s t) (q : F) : Prop :=
  q = 0 ∨ ∃ i j k, q = hit x.1 y.1 i * hit x.2.1 y.2.1 j * hit x.2.2 y.2.2 k

theorem kill_triple (x y : Axes r s t) (q : F) (h : LegalTriple x y q) :
    H r s t x y * q = 0 := by
  rcases h with rfl|⟨i,j,k,rfl⟩
  · exact mul_zero _
  · simpa only [H, Matrix.of_apply, eq_avoid] using
      mask_triple (hit x.1 y.1) (hit x.2.1 y.2.1) (hit x.2.2 y.2.2) i j k

/-- Pointwise linear certificate, with no bound on either family of corrections. -/
theorem mask_certificate {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (x y : Axes r s t) (c : I → Fin 3) (A : I → F)
    (R Q : J → F) (B u : U → F) (hq : ∀ j, LegalTriple x y (Q j))
    (cert : 1 = (∑ i, A i * primary x y (c i)) + (∑ j, R j * Q j) +
      (∑ v, B v * ((u v)^2 - u v))) :
    H r s t x y = ∑ i, A i * primary x y (c i) := by
  have hh := congrArg (fun z => H r s t x y * z) cert
  simp only [mul_one, mul_add, mul_sum, boolean_kills, sum_const_zero, add_zero] at hh
  have he (j) : H r s t x y * (R j * Q j) = 0 := by
    rw [mul_left_comm,kill_triple x y _ (hq j),mul_zero]
  have ha (i) : H r s t x y * (A i * primary x y (c i)) = A i * primary x y (c i) := by
    rw [mul_left_comm, keep_primary]
  simpa only [he,ha,sum_const_zero,add_zero] using hh

end Indep
