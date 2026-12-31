module
public import Indep.Sampler


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial
variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (o : Owners n L)
    (x : Sides G o) (π : Shuffles G o) (s : Tickets G o x → Bool)

abbrev Grid := Axes (length G o x 0) (length G o x 1) (length G o x 2)
def coord (u : Grid G o x) : (i : Fin 3) → Bits (length G o x i)
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2

def ticket (i : Fin 3) (j : Fin (length G o x i)) : Tickets G o x :=
  ⟨(i,(numbering G o x i j).1),(numbering G o x i j).2⟩

def idx (t : Tickets G o x) : Fin (length G o x t.1.1) :=
  (numbering G o x t.1.1).symm ⟨t.1.2,t.2⟩

theorem idx_ticket (i : Fin 3) (j : Fin (length G o x i)) :
    idx G o x (ticket G o x i j) = j := (numbering G o x i).symm_apply_apply j

def portOf (t : Tickets G o x) (b : Bool) : Fin (2*L) :=
  slot G o t.1 (π t.1 (pos (x t.1) t.2 b))

theorem portOf_spec (t : Tickets G o x) (b : Bool) :
    incident G t.1 (portOf G o x π t b) = rawEnd G o x π t b :=
  (slot_spec G o _ _).1

theorem different (t : Tickets G o x) :
    portOf G o x π t true ≠ portOf G o x π t false := by
  intro h
  have hh := congrArg (incident G t.1) h
  rw [portOf_spec,portOf_spec] at hh
  have he : (t,true) = (t,false) := rawEnd_inj G o x π hh
  simp at he

def testOf (i : Fin 3) (j : Fin (length G o x i)) : Test n L :=
  let t := ticket G o x i j
  some (t.1.2,⟨{portOf G o x π t true,portOf G o x π t false},card_pair (different G o x π t)⟩)

theorem testOf_inj (i : Fin 3) : Function.Injective (testOf G o x π i) := by
  intro j k h
  obtain ⟨hv,he⟩ := Prod.mk.inj (Option.some.inj h)
  let t := ticket G o x i j
  let r := ticket G o x i k
  have hv' : t.1 = r.1 := Prod.ext rfl hv
  have hm : portOf G o x π t true ∈
      ({portOf G o x π r true,portOf G o x π r false} : Finset _) := by
    have he' : ({portOf G o x π t true,portOf G o x π t false} : Finset _) =
      {portOf G o x π r true,portOf G o x π r false} := congrArg Subtype.val he
    rw [← he']; simp
  have ht (b) (hb : portOf G o x π t true = portOf G o x π r b) : t = r := by
    have h0 : rawEnd G o x π t true = rawEnd G o x π r b := by
      rw [← portOf_spec,← portOf_spec,hv',hb]
    exact congrArg Prod.fst (rawEnd_inj G o x π (a₁ := (t,true)) (a₂ := (r,b)) h0)
  have eq : t = r := (mem_insert.mp hm).elim (ht true)
    (fun h => ht false (mem_singleton.mp h))
  have hidx : (numbering G o x i) j = (numbering G o x i) k := by
    let pr : (t : Tickets G o x) → ColorSlots G o x t.1.1 := fun t => ⟨t.1.2,t.2⟩
    have hh : HEq (pr t) (pr r) := by rw [eq]
    exact eq_of_heq hh
  exact (numbering G o x i).injective hidx

def endVar (p : Tickets G o x × Bool) := edgeVar (rawEnd G o x π p.1 p.2)
theorem endVar_inj : Function.Injective (endVar G o x π) :=
  fun _ _ h => rawEnd_inj G o x π (Sum.inl.inj h)
def used : Var n L → Option (Tickets G o x × Bool) :=
  Function.extend (endVar G o x π) some (fun _ => none)
theorem used_end (p : Tickets G o x × Bool) :
    used G o x π (endVar G o x π p) = some p :=
  (endVar_inj G o x π).extend_apply _ _ _
theorem used_free (v : Var n L) (h : v ∉ Set.range (endVar G o x π)) :
    used G o x π v = none := Function.extend_apply' _ _ _ h

def pinned : Var n L → Bool
  | .inr (i,.inr a) => decide (a ∈ Set.range (testOf G o x π i))
  | _ => false

variable (u w : Grid G o x)

def input (v : Var n L) : Bool :=
  match used G o x π v with
  | none => pinned G o x π v
  | some (t,b) => coord G o x (if s t = b then u else w) t.1.1 (idx G o x t)

theorem input_end (t : Tickets G o x) (b : Bool) :
    input G o x π s u w (edgeVar (rawEnd G o x π t b)) =
      coord G o x (if s t = b then u else w) t.1.1 (idx G o x t) := by
  unfold input
  rw [show edgeVar (rawEnd G o x π t b) = endVar G o x π (t,b) from rfl,used_end]

def assign := bit ∘ input G o x π s u w

theorem eval_test (i : Fin 3) (a : Test n L) :
    eval (assign G o x π s u w) (E G i a) =
      if a ∈ Set.range (testOf G o x π i) then eval (assign G o x π s u w) (diff G i a) else 0 := by
  have h : selector i a ∉ Set.range (endVar G o x π) := by rintro ⟨p,h⟩; cases h
  rw [E,map_mul,eval_X]
  change bit (input G o x π s u w (selector i a)) * _ = _
  rw [input,used_free G o x π _ h]
  simp only [selector,pinned,bit,decide_eq_true_eq]
  split <;> simp_all only [one_mul,zero_mul]

theorem eval_selected (i : Fin 3) (j : Fin (length G o x i)) :
    eval (assign G o x π s u w) (E G i (testOf G o x π i j)) =
      hit (coord G o x u i) (coord G o x w i) j := by
  rw [eval_test,ite_eq_left (Set.mem_range_self j)]
  let t := ticket G o x i j
  change eval _ (∑ k ∈ ({portOf G o x π t true,portOf G o x π t false} : Finset _),
    X (edgeVar (incident G t.1 k))) = _
  rw [sum_pair (different G o x π t),map_add,eval_X,eval_X,portOf_spec,portOf_spec]
  simp only [assign,Function.comp_apply,input_end,t,idx_ticket]
  cases h : s (ticket G o x i j) <;> simp [hit,ticket,add_comm]

theorem main_specialized (i : Fin 3) :
    eval (assign G o x π s u w) (P G i) = primary u w i := by
  rw [eval_P]
  have he := selected_tests (coord G o x u i) (coord G o x w i)
    (fun a => eval (assign G o x π s u w) (E G i a))
    ⟨_, testOf_inj G o x π i⟩ (eval_selected G o x π s u w i)
    (fun a ha => by change a ∉ Set.range (testOf G o x π i) at ha; rw [eval_test,ite_eq_right ha])
  rw [he]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem triple_specialized (a : Triple n L) :
    LegalTriple u w (eval (assign G o x π s u w) (Q G a)) := by
  rw [Q,map_mul,map_mul]
  by_cases h : a.1 ∈ Set.range (testOf G o x π 0)
  · by_cases k : a.2.1 ∈ Set.range (testOf G o x π 1)
    · by_cases l : a.2.2 ∈ Set.range (testOf G o x π 2)
      · obtain ⟨i,hi⟩ := h
        obtain ⟨j,hj⟩ := k
        obtain ⟨q,hq⟩ := l
        right
        exact ⟨i,j,q,by rw [← hi,← hj,← hq,eval_selected,eval_selected,eval_selected]; rfl⟩
      · left; rw [eval_test _ _ _ _ _ _ _ 2,ite_eq_right l,mul_zero]
    · left; rw [eval_test _ _ _ _ _ _ _ 1,ite_eq_right k,mul_zero,zero_mul]
  · left; rw [eval_test _ _ _ _ _ _ _ 0,ite_eq_right h,zero_mul,zero_mul]

end B
end Indep

