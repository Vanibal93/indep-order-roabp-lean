module
public import Indep.Affine


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial
namespace Stars
variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (i : Fin 3)
abbrev Group (n : ℕ) := Option (Fin n)
def group (t : Test n L) : Group n := Option.map Prod.fst t

def place : Var n L → Group n
  | .inl e => some (if e.1 = i then (G.link e.1).left e.2 else (G.link e.1).right e.2)
  | .inr (_, .inl _) => none
  | .inr (_, .inr t) => group t

def data : Group n → Finset (Var n L)
  | none => univ.image (privateVar i)
  | some v => univ.image (fun k => edgeVar (incident G (i,v) k))

variable (j : Group n)

theorem size : (data G i j).card ≤ 2*L := by
  cases j with
  | none =>
    apply card_image_le.trans
    simp
    have := G.degree
    omega
  | some v =>
    apply card_image_le.trans
    simp

theorem located (v : Var n L) (hv : v ∈ data G i j) : place G i v = j := by
  cases j with
  | none =>
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    rfl
  | some u =>
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    change place G i (edgeVar (port G (i,u) (Graph.numbering G (i,u) k))) = some u
    cases Graph.numbering G (i,u) k with
    | inl p => simp [port,edgeVar,place,p.property]
    | inr p =>
      have h : i - 1 ≠ i := (by decide : ∀ i : Fin 3, i - 1 ≠ i) i
      simp [port,edgeVar,place,h,p.property]

theorem sep (t : Test n L) : selector i t ∉ data G i j := by
  cases j <;> simp [data,selector,edgeVar,privateVar]

abbrev Rows := ↥(data G i j) → F
def extend (z : Rows G i j) (v : Var n L) : F := if h : v ∈ data G i j then z ⟨v,h⟩ else 0

def coeff (z : Rows G i j) (v : Var n L) : F × F :=
  if v ∈ data G i j then (1 + extend G i j z v, 1) else
    match v with
    | .inr (k,.inr t) => if k = i then (1,eval (extend G i j z) (diff G i t)) else (1,0)
    | _ => (1,0)

def tests := univ.filter (fun t : Test n L => group t = j)
def sels := (tests (L := L) j).image (selector i)
def tree (z : Rows G i j) :=
  ∏ v ∈ univ.filter (fun v => place G i v = j), Affine.lin v (coeff G i j z v)

theorem split (z : Rows G i j) :
    tree G i j z =
      (∏ v ∈ data G i j, (1 + X v + C (extend G i j z v))) *
      ∏ t ∈ tests j, (1 + X (selector i t) * C (eval (extend G i j z) (diff G i t))) := by
  let f := fun v => Affine.lin v (coeff G i j z v)
  have dis : Disjoint (data G i j) (sels (L := L) i j) := by
    refine disjoint_left.mpr ?_
    intro v hv hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact sep G i j t hv
  have sub : data G i j ∪ sels i j ⊆ univ.filter (fun v => place G i v = j) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hv with h|h
    · exact located G i j v h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ht).2
  have skip (v) (hv : v ∈ univ.filter (fun v => place G i v = j))
      (h : v ∉ data G i j ∪ sels i j) : f v = 1 := by
    have hd : v ∉ data G i j := fun h' => h (mem_union_left _ h')
    have hh := (mem_filter.mp hv).2
    rcases v with e|⟨k,b|t⟩
    · simp [f,Affine.lin,coeff,hd]
    · simp [f,Affine.lin,coeff,hd]
    have hn : k ≠ i := by
      rintro rfl
      exact h (mem_union_right _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩))
    simp [f,Affine.lin,coeff,hd,hn]
  change (∏ v ∈ univ.filter (fun v => place G i v = j), f v) = _
  rw [← prod_subset sub skip,prod_union dis]
  congr 1
  · apply prod_congr rfl
    intro v hv
    simp [f,Affine.lin,coeff,hv,add_right_comm]
  · unfold sels
    have hin : Function.Injective (selector (n := n) (L := L) i) :=
      fun _ _ h => Sum.inr.inj (Prod.mk.inj (Sum.inr.inj h)).2
    rw [prod_image hin.injOn]
    apply prod_congr rfl
    intro t _
    have h : selector i t ∉ data G i j := sep G i j t
    unfold f Affine.lin coeff
    rw [ite_eq_right h]
    simp [selector]


theorem local_eval (u : Var n L → F) (t : Test n L) (h : t ∈ tests j) :
    eval (extend G i j (fun x => u x.val)) (diff G i t) = eval u (diff G i t) := by
  have hp := (mem_filter.mp h).2
  subst j
  rcases t with _|⟨v,p⟩
  · have hs (b) : privateVar i b ∈ data G i none := mem_image.mpr ⟨b,mem_univ _,rfl⟩
    simp [diff,group,extend,hs]
  · simp only [diff,map_sum,eval_X]
    refine sum_congr rfl ?_
    intro k _
    have hs : edgeVar (incident G (i,v) k) ∈ data G i (group (some (v,p))) :=
      mem_image.mpr ⟨k,mem_univ _,rfl⟩
    simp [extend,hs]

theorem evaluate (u : Var n L → F) :
    eval u (∑ z, tree G i j z) = ∏ t ∈ tests j, eval u (1 + E G i t) := by
  rw [map_sum,sum_eq_single (fun v => u v.val)]
  · rw [split,map_mul,map_prod]
    have d (v) (h : v ∈ data G i j) :
        eval u (1 + X v + C (extend G i j (fun x => u x.val) v)) = 1 := by
      simp only [map_add,map_one,eval_X,eval_C,extend,dite_eq_left h,add_assoc,plus_self,add_zero]
    rw [prod_eq_one d,one_mul,map_prod]
    refine prod_congr rfl ?_
    intro t ht
    simp only [E,map_add,map_one,map_mul,eval_C,local_eval G i j u t ht]
  · intro z _ h
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    have he : 1 + u v.val + z v = 0 :=
      (by decide : ∀ a b : F, a ≠ b → 1+b+a = 0) _ _ hv
    rw [split,map_mul,map_prod,prod_eq_zero v.property _, zero_mul]
    simp [extend,v.property,he]
  · simp

theorem primary_formula :
    P G i = Affine.expression (place G i) (coeff G i) := by
  have h (u : Var n L → F) : eval u (raw G i) =
      eval u (Affine.expression (place G i) (coeff G i)) := by
    rw [raw,map_prod,Affine.expression,map_prod,
      ← Finset.prod_fiberwise univ group (fun t => eval u (1 + E G i t))]
    exact prod_congr rfl fun j _ => (evaluate G i j u).symm
  rw [P,← Affine.interpolation (place G i) (coeff G i)]
  unfold ml
  simp_rw [h]

end Stars

end B
end Indep

