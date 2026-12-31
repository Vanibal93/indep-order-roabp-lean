module
public import Indep.Instance
public import Indep.Live
public import Indep.Finite

public import Mathlib.Algebra.MvPolynomial.Eval
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial

abbrev Two (L : ℕ) := {s : Finset (Fin (2*L)) // s.card = 2}
abbrev Test (n L : ℕ) := Option (Fin n × Two L)
abbrev Var (n L : ℕ) := Edge n L ⊕ Fin 3 × (Bool ⊕ Test n L)
abbrev Triple (n L : ℕ) := Test n L × Test n L × Test n L
abbrev Poly (n L : ℕ) := MvPolynomial (Var n L) F
def varCount (N L : ℕ) := 6*N*L+9

variable {n L : ℕ} {K : ℝ} (G : Cycle n L K)
theorem variable_count (hl : 0 < L) :
    Fintype.card (Var n L) = varCount (n*L) L := by
  have h : (2*L).choose 2 = L*(2*L-1) := by
    rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simp only [Var, Test, Two, Graph.Edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Fintype.card_finset_len, Fintype.card_fin,h,varCount]
  have hh := Nat.sub_add_cancel (by omega : 1 ≤ 2*L)
  have eq := congrArg (fun m => 3*n*L*m) hh
  nlinarith

def selector (i : Fin 3) (a : Test n L) : Var n L := .inr (i,.inr a)
def privateVar (i : Fin 3) (b : Bool) : Var n L := .inr (i,.inl b)
def edgeVar (e : Edge n L) : Var n L := .inl e

def diff (i : Fin 3) : Test n L → Poly n L
  | none => X (privateVar i true) + X (privateVar i false)
  | some (v,s) => ∑ k ∈ s.val, X (edgeVar (incident G (i,v) k))

def E (i : Fin 3) (a : Test n L) : Poly n L :=
  X (selector i a) * diff G i a

def raw (i : Fin 3) : Poly n L := ∏ a, (1 + E G i a)

/-- The canonical Boolean representative by expansion in the Kronecker basis. -/
def ml (f : Poly n L) : Poly n L :=
  ∑ u : Var n L → F, C (eval u f) * ∏ v, (1 + X v + C (u v))

theorem eval_ml (u : Var n L → F) (f : Poly n L) :
    eval u (ml f) = eval u f := by
  unfold ml
  simp only [map_sum,map_prod,map_add,map_mul,eval_C,eval_X,map_one]
  rw [sum_eq_single u]
  · have e (v) : 1 + u v + u v = 1 := by rw [add_assoc,plus_self,add_zero]
    simp [e]
  · intro x _ hx
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hx
    have e : 1 + u v + x v = 0 := (by decide : ∀ a b : F, b ≠ a → 1+a+b = 0) _ _ hv
    rw [prod_eq_zero (mem_univ v) e, mul_zero]
  · simp

def P (i : Fin 3) := ml (raw G i)
def Q (a : Triple n L) := E G 0 a.1 * E G 1 a.2.1 * E G 2 a.2.2
def boolean (v : Var n L) : Poly n L := X v ^ 2 - X v

theorem eval_P (u : Var n L → F) (i : Fin 3) :
    eval u (P G i) = avoid (fun a => eval u (E G i a)) := by
  rw [P,eval_ml]
  simp only [raw,avoid,map_prod,map_add,map_one]

theorem no_solution (u : Var n L → F) (h : ∀ i, eval u (P G i) = 0)
    (hq : ∀ a, eval u (Q G a) = 0) : False := by
  simp only [eval_P] at h
  exact unsatisfiable _ _ _ (h 0) (h 1) (h 2) fun a b c => by
    simpa only [Q, map_mul] using hq (a,b,c)

structure ABP (n L : ℕ) where
  width : ℕ
  positive : 0 < width
  order : List (Var n L)
  once : order.Nodup
  allVars : ∀ v, v ∈ order
  step : Var n L → Matrix (Fin width) (Fin width) (Polynomial F)
  src : Fin width
  dst : Fin width

def ABP.layer (A : ABP n L) (v : Var n L) :=
  (Polynomial.eval₂RingHom (C : F →+* Poly n L) (X v)).mapMatrix (A.step v)

def ABP.output (A : ABP n L) : Poly n L :=
  (A.order.map A.layer).prod A.src A.dst

/-- Terms are grouped by the unique main placeholder multiplying each term. -/
structure Certificate (G : Cycle n L K) where
  sizes : Fin 3 → ℕ
  main : (i : Fin 3) → Fin (sizes i) → ABP n L
  R : Triple n L → Poly n L
  Bv : Var n L → Poly n L
  identity : 1 = (∑ i, ∑ j, (main i j).output * P G i) +
    (∑ a, R a * Q G a) + (∑ v, Bv v * boolean v)

namespace Certificate
variable {G} (D : Certificate G)
abbrev Idx := Σ i, Fin (D.sizes i)
def term (j : D.Idx) := D.main j.1 j.2
def s := ∑ i, D.sizes i
def W := univ.sup (fun j : D.Idx => (D.term j).width)
def W_tot := ∑ j : D.Idx, (D.term j).width
def paperCost := max D.s D.W

theorem count : Fintype.card D.Idx = D.s := by simp [Idx,Fintype.card_sigma,s]
theorem width_le (j : D.Idx) : (D.term j).width ≤ D.W :=
  le_sup (f := fun j => (D.term j).width) (mem_univ j)

theorem evaluate (u : Var n L → F) :
    1 = (∑ j : D.Idx, eval u (D.term j).output * eval u (P G j.1)) +
      (∑ a, eval u (D.R a) * eval u (Q G a)) +
      (∑ v, eval u (D.Bv v) * ((u v)^2-u v)) := by
  have h := congrArg (eval u) D.identity
  simpa only [term, Idx, Fintype.sum_sigma,map_one,map_sum,map_add,map_mul,map_sub,map_pow,
    boolean,eval_X] using h

theorem nonempty : Nonempty D.Idx := by
  by_contra hn
  have : IsEmpty D.Idx := ⟨fun i => hn ⟨i⟩⟩
  have q (a : Triple n L) : eval (fun _ => (0:F)) (Q G a) = 0 := by simp [Q,E]
  have hv := D.evaluate (fun _ => 0)
  simp only [q,mul_zero, sum_const_zero] at hv
  simp at hv

theorem s_pos : 0 < D.s := D.count ▸ Fintype.card_pos_iff.mpr D.nonempty
theorem W_pos : 0 < D.W := by
  obtain ⟨j⟩ := D.nonempty
  exact (D.term j).positive.trans_le (D.width_le j)
theorem cost_le : D.paperCost ≤ D.W_tot := by
  apply max_le
  · rw [← D.count]
    simpa [W_tot] using (sum_le_sum (s := univ) (f := fun _ => 1)
      (g := fun j => (D.term j).width) (fun j _ => (D.term j).positive))
  · exact Finset.sup_le (fun j hj => single_le_sum (f := fun i => (D.term i).width)
      (fun _ _ => Nat.zero_le _) hj)

end Certificate

end B
end Indep

