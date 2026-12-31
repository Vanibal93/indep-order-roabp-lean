module
public import Indep.Specialize


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (o : Owners n L)
    (x : Sides G o) (π : Shuffles G o) (s : Tickets G o x → Bool)

def live (i : Fin 3) (v : Var n L) : Option Bool :=
  match used G o x π v with
  | none => none
  | some (t,b) => if t.1.1 = i then none else some (decide (s t = b))

theorem coord_onto (i : Fin 3) : Function.Surjective (coord G o x · i) := by
  intro z
  match i with
  | 0 => exact ⟨(z,fun _ => false,fun _ => false),rfl⟩
  | 1 => exact ⟨(fun _ => false,z,fun _ => false),rfl⟩
  | 2 => exact ⟨(fun _ => false,fun _ => false,z),rfl⟩

def fill (i : Fin 3) (z : Bits (length G o x i)) : Grid G o x :=
  Classical.choose (coord_onto G o x i z)

theorem wiring (i : Fin 3) :
    Live.wiring (live G o x π s i) (coord G o x · i) (coord G o x · i)
      (input G o x π s) (fun u => input G o x π s u u)
      (fun w => input G o x π s w w)
      (fun z => input G o x π s (fill G o x i z) (fill G o x i z)) := by
  intro z u w hu hw v
  have hf : coord G o x (fill G o x i z) i = z := Classical.choose_spec (coord_onto G o x i z)
  rcases hused : used G o x π v with _|⟨t,b⟩
  · simp [input,live,hused]
  ·
    by_cases h : t.1.1 = i
    · subst i
      by_cases he : s t = b <;> simp [input,live,hused,he,hu,hw,hf]
    · by_cases he : s t = b <;> simp [input,live,hused,h,he]

def total := length G o x 0 + length G o x 1 + length G o x 2
theorem outside (i : Fin 3) :
    length G o x i + (∑ t : Tickets G o x, if t.1.1 = i then 0 else 1) = total G o x := by
  have h : ∑ t : Tickets G o x, (if t.1.1 = i then 0 else 1 : ℕ) =
      ∑ j : Fin 3, if j = i then 0 else length G o x j := by
    rw [Fintype.sum_sigma,Fintype.sum_prod_type]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hj : j = i <;> simp [hj,length]
  rw [h,Fin.sum_univ_three]
  match i with
  | 0 => simp [total]; omega
  | 1 => simp [total]; omega
  | 2 => simp [total]; omega

variable {b m : ℕ} {i : Fin 3} {A : ABP n L} (D : CutOrder A (i+1) b m)

theorem count_positions (a : Bool) :
    length G o x i + Live.count D.program (live G o x π s i) a = total G o x := by
  suffices Live.count D.program (live G o x π s i) a =
      ∑ t : Tickets G o x, if t.1.1 = i then 0 else 1 by
    rw [this,outside]
  let p (v) := live G o x π s i v == some a
  have h : A.order.toFinset = univ := by ext v; simp [A.allVars]
  have eq : Live.count D.program (live G o x π s i) a =
      ∑ v, if p v then 1 else 0 := by
    change (((List.ofFn D.blocks).flatten).filter p).length = _
    rw [D.flat,← List.toFinset_card_of_nodup (A.once.filter _),List.toFinset_filter,h,
      Finset.card_filter]
  rw [eq, ← Fintype.sum_of_injective (endVar G o x π) (endVar_inj G o x π)
    (fun t => if p (endVar G o x π t) then (1:ℕ) else 0)
    (fun v => if p v then (1:ℕ) else 0) (fun v hv => by simp [p,live,used_free G o x π v hv])
      (fun _ => rfl),Fintype.sum_prod_type]
  refine sum_congr rfl (fun t _ => ?_)
  rw [Fintype.sum_bool]
  by_cases ht : t.1.1 = i <;> cases a <;> cases h : s t <;> simp [p,live,used_end,h,ht]

def term : Term (Grid G o x) (Grid G o x) (total G o x) m where
  V := Var n L
  width := A.width
  program := D.program
  r := length G o x i
  u := (coord G o x · i)
  v := (coord G o x · i)
  input := input G o x π s
  layout := Live.layout D.program _ _ _ _ _ _ _ (wiring G o x π s i)
  mass := by
    simp only [Live.layout,sum_add_distrib,Live.sum_positions]
    have ht := count_positions G o x π s D true
    have hf := count_positions G o x π s D false
    omega

def imbalance : ℕ := Live.imbalance D.program (live G o x π s i)

theorem align (j : Fin 3) (u w : Grid G o x) :
    eqBit (coord G o x u j) (coord G o x w j) = primary u w j := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

open MvPolynomial
variable (C : Certificate G) (hb : 0 < b)
def restrictCert : Restricted C.Idx (Triple n L) (Var n L) (n*L/b) where
  r := length G o x 0
  s := length G o x 1
  t := length G o x 2
  A j := term G o x π s (i := j.1) (cut (C.term j) (j.1+1) hb)
  c j := j.1
  R u w a := eval (assign G o x π s u w) (C.R a)
  Q u w a := eval (assign G o x π s u w) (Q G a)
  B u w v := eval (assign G o x π s u w) (C.Bv v)
  u u w := assign G o x π s u w
  legal := triple_specialized G o x π s
  align j u w := align G o x j.1 u w
  identity := by
    intro u w
    have hc := C.evaluate (assign G o x π s u w)
    simp only [main_specialized] at hc
    refine hc.trans ?_
    congr 2
    exact sum_congr rfl fun j _ => congrArg (· * primary u w j.1)
      ((cut (C.term j) (j.1+1) hb).eval_output (input G o x π s u w))

end B
end Indep

