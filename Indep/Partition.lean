module
public import Indep.System


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial
variable {n L m b : ℕ} {V : Type}
theorem takePrefix (f : V → Bool) (xs : List V) (b : ℕ) (h : b ≤ xs.countP f) :
    ∃ l t, xs = l ++ t ∧ l.countP f = b := by
  induction xs generalizing b with
  | nil => exact ⟨[],[],rfl,(Nat.eq_zero_of_le_zero h).symm⟩
  | cons x xs ih =>
    by_cases hz : b = 0
    · exact ⟨[],x::xs,rfl,hz.symm⟩
    rw [List.countP_cons] at h
    obtain ⟨l,t,ht,he⟩ := ih (b - if f x then 1 else 0) (by omega)
    refine ⟨x::l,t,by rw [ht]; rfl,?_⟩
    rw [List.countP_cons,he]
    split <;> omega

theorem partition (f : V → Bool) (xs : List V) (h : m*b ≤ xs.countP f) :
    ∃ q : Fin (m+1) → List V, (List.ofFn q).flatten = xs ∧
      (∀ j : Fin m, (q j.castSucc).countP f = b) ∧
      (q (Fin.last m)).countP f + m*b = xs.countP f := by
  induction m generalizing xs with
  | zero => exact ⟨fun _ => xs,by simp [List.ofFn_succ],fun j => Fin.elim0 j,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨l,t,rfl,he⟩ := takePrefix f xs b (by omega)
    rw [List.countP_append,he] at h
    obtain ⟨q,hq,hb,hl⟩ := ih t (by omega)
    refine ⟨Fin.cons l q,?_,?_,?_⟩
    · rw [List.ofFn_succ]
      change l ++ (List.ofFn q).flatten = l ++ t
      rw [hq]
    · intro j
      cases j using Fin.cases with
      | zero => exact he
      | succ j => exact hb j
    · rw [List.countP_append,he,Nat.succ_mul]
      change (q (Fin.last m)).countP f + (m*b+b) = _
      omega

def tag (i : Fin 3) : Var n L → Bool
  | .inl e => decide (e.1 = i)
  | .inr _ => false

def groupEdges (i : Fin 3) (l : List (Var n L)) : Finset (Fin (n*L)) :=
  univ.filter (fun e => edgeVar (i,e) ∈ l)

theorem edge_count (i : Fin 3) (l : List (Var n L)) (h : l.Nodup) :
    (groupEdges i l).card = l.countP (tag i) := by
  let f : Fin (n*L) → Var n L := fun j => edgeVar (i,j)
  have hi : Function.Injective f := fun x y h => (Prod.mk.inj (Sum.inl.inj h)).2
  have hh : (groupEdges i l).image f = (l.filter (tag i)).toFinset := by
    ext v
    rw [List.mem_toFinset,List.mem_filter]
    rcases v with ⟨j,e⟩|v
    · by_cases hji : j = i
      · subst j
        simp [groupEdges,f,edgeVar,tag]
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
      · simp [groupEdges,f,edgeVar,tag,hji,Ne.symm hji]
    · simp [groupEdges,f,edgeVar,tag]
  rw [← card_image_of_injective _ hi,hh,List.toFinset_card_of_nodup (h.filter _),
    List.countP_eq_length_filter]

structure CutOrder (A : ABP n L) (i : Fin 3) (b m : ℕ) where
  blocks : Fin (m+1) → List (Var n L)
  flat : (List.ofFn blocks).flatten = A.order
  full : ∀ j : Fin m, (groupEdges i (blocks j.castSucc)).card = b
  tail : (groupEdges i (blocks (Fin.last m))).card < b

variable (A : ABP n L) (i : Fin 3)

theorem has_cuts (hb : 0 < b) : Nonempty (CutOrder A i b (n*L / b)) := by
  have h : A.order.countP (tag i) = n*L := by
    rw [← edge_count i _ A.once]
    simp [groupEdges,A.allVars]
  obtain ⟨q,eq,full,last⟩ := partition (tag i) A.order
    (by rw [h]; exact Nat.div_mul_le_self _ _ : n*L/b*b ≤ _)
  have hn (j) : (q j).Nodup := by
    have hh := A.once
    rw [← eq] at hh
    exact (List.nodup_flatten.mp hh).1 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  refine ⟨q,eq,fun j => (edge_count i _ (hn _)).trans (full j),?_⟩
  rw [edge_count i _ (hn _)]
  have := Nat.lt_div_mul_add (a := n*L) hb
  omega

def cut (hb : 0 < b) := Classical.choice (has_cuts A i hb)

namespace CutOrder
variable {A i} (D : CutOrder A i b m)

def program : Program (Var n L) A.width m where
  blocks := D.blocks
  once := D.flat.symm ▸ A.once
  step v x := (Polynomial.evalRingHom (bit x)).mapMatrix (A.step v)
  left _ := 1
  right _ := 1
  src := A.src
  dst := A.dst

theorem eval_layer (u : Var n L → Bool) (v : Var n L) :
    (eval (bit ∘ u)).mapMatrix (A.layer v) = D.program.step v (u v) := by
  have hh : (eval (bit ∘ u)).comp (Polynomial.eval₂RingHom
      (C : F →+* Poly n L) (X v)) = Polynomial.evalRingHom (bit (u v)) := by
    ext <;> simp
  ext a b
  exact DFunLike.congr_fun hh (A.step v a b)

theorem eval_output (u : Var n L → Bool) :
    eval (bit ∘ u) A.output = D.program.eval u := by
  change (eval (bit ∘ u)).mapMatrix ((A.order.map A.layer).prod) A.src A.dst = _
  rw [map_list_prod,List.map_map,← D.flat,List.map_flatten,List.prod_flatten,
    List.map_ofFn,List.map_ofFn]
  have e : (eval (bit ∘ u)).mapMatrix ∘ A.layer = fun v => D.program.step v (u v) :=
    funext (D.eval_layer u)
  rw [e]
  simp only [Program.eval,Program.chunk,program, one_mul,mul_one, Function.comp_def]

end CutOrder

end B
end Indep

