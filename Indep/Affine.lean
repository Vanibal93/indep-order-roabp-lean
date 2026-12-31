module
public import Indep.Sizes


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial
namespace Affine
variable {n L : ℕ} {J : Type} [Fintype J] [DecidableEq J]
def lin (v : Var n L) (a : F × F) : Poly n L := C a.1 + X v * C a.2

theorem scalar (v : Var n L) (a : F × F) :
    ∑ b : F, C (a.1 + b * a.2) * (1 + X v + C b) = lin v a := by
  have hu : (univ : Finset F) = {0,1} := by decide
  rw [hu,sum_pair (by decide : (0:F) ≠ 1)]
  have h : (1:Poly n L)+1=0 := by
    simpa using congrArg (C : F →+* Poly n L) (plus_self 1)
  simp only [zero_mul, one_mul, add_zero, map_zero, map_one, map_add, lin]
  rw [add_right_comm (1:Poly n L) (X v) 1, h, zero_add]
  have he : C a.1 * X v + C a.1 * X v = (0:Poly n L) := by
    rw [← add_mul,← map_add,plus_self,map_zero,zero_mul]
  linear_combination he

theorem diagonal (a : Var n L → F × F) :
    ml (∏ v, lin v (a v)) = ∏ v, lin v (a v) := by
  let f (v : Var n L) (b : F) := (C ((a v).1 + b * (a v).2) : Poly n L) * (1 + X v + C b)
  calc
    _ = ∑ z : Var n L → F, ∏ v, f v (z v) := by
      unfold ml
      apply sum_congr rfl
      intro z _
      simp only [f,lin,prod_mul_distrib,map_prod,map_add,map_mul,eval_C,eval_X]
    _ = _ := by rw [← Fintype.prod_sum]; exact prod_congr rfl (fun v _ => scalar v (a v))

def expression (g : Var n L → J) {Z : J → Type} [∀ j, Fintype (Z j)]
    (a : ∀ j, Z j → Var n L → F × F) : Poly n L :=
  ∏ j, ∑ z, ∏ v ∈ univ.filter (fun v => g v = j), lin v (a j z v)

theorem interpolation (g : Var n L → J) {Z : J → Type} [∀ j, Fintype (Z j)]
    (a : ∀ j, Z j → Var n L → F × F) :
    ml (expression g a) = expression g a := by
  have e (z : ∀ j, Z j) :
      (∏ j, ∏ v ∈ univ.filter (fun v => g v = j), lin v (a j (z j) v)) =
        ∏ v, lin v (a (g v) (z (g v)) v) := by
    rw [← Finset.prod_fiberwise univ g (fun v => lin v (a (g v) (z (g v)) v))]
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro v hv
    rw [(mem_filter.mp hv).2]
  unfold expression
  rw [Fintype.prod_sum]
  simp_rw [e]
  unfold ml
  simp only [map_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => diagonal (fun v => a (g v) (z (g v)) v)

end Affine

end B
end Indep

