module
public import Indep.Paths


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open MvPolynomial Paths
namespace Stars
variable {n L : ℕ} {K CL : ℝ} (G : Cycle n L K) (i : Fin 3)

theorem rows_le (j : Group n) : Fintype.card (Rows G i j) ≤ 2^(2*L) := by
  unfold Rows
  rw [Fintype.card_fun,Fintype.card_coe]
  have hh : Fintype.card F = 2 := ZMod.card 2
  rw [hh]
  exact Nat.pow_le_pow_right (by decide) (size G i j)

theorem covers : Function.Surjective (place G i) := by
  rintro (_|v)
  · exact ⟨privateVar i false,rfl⟩
  let k : Fin (2*L) := ⟨0,by have := G.degree; omega⟩
  exact ⟨_,located G i (some v) _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)⟩

def lift (a : F × F) := Polynomial.C a.1 + Polynomial.X * Polynomial.C a.2
theorem lift_eq (v : Var n L) (a : F × F) : value v (lift a) = Affine.lin v a := by
  change Polynomial.eval₂ C (X v) _ = _
  simp [lift,Polynomial.eval₂_add,Polynomial.eval₂_mul,Affine.lin]
  exact mul_comm _ _

theorem primary_abp : ∃ A : ABP n L, A.width = 2^(2*L) ∧ A.output = P G i := by
  let p (j : Group n) (z : Rows G i j) (v) := lift (coeff G i j z v)
  obtain ⟨A,hw,he⟩ := Paths.compile (place G i) (covers G i) p (rows_le G i) (by positivity)
  refine ⟨A,hw,?_⟩
  rw [he,primary_formula]
  simp only [p,lift_eq,vars,Affine.expression]

/-- Node count with binary addition and multiplication. Every finite product
starts with 1 and every sum with 0. The affine leaf uses five nodes. -/
def formulaSize : ℕ :=
  1 + ∑ j : Group n, (2 + Fintype.card (Rows G i j) * (2 + 6*(vars (place G i) j).card))

theorem formula_bound :
    formulaSize G i ≤ 1 + 2*(n+1) + 2^(2*L) * (2*(n+1)+6*varCount (n*L) L) := by
  have ht : ∑ j, (vars (place G i) j).card = varCount (n*L) L := by
    have hh := Finset.sum_fiberwise univ (place G i) (fun _ => (1:ℕ))
    simpa [vars,variable_count G.degree] using hh
  have hg : Fintype.card (Group n) = n+1 := by simp [Group]
  unfold formulaSize
  apply le_trans (Nat.add_le_add_left (sum_le_sum
    (fun j _ => Nat.add_le_add_left (Nat.mul_le_mul_right (2 + 6*(vars (place G i) j).card)
      (rows_le G i j)) 2)) 1)
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,ht,sum_const,card_univ,hg]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

theorem polynomial_formula (hu : (L:ℝ) ≤ CL * log₂ ↑(n*L)) :
    formulaSize G i ≤ 11 * (varCount (n*L) L)^(2*⌈CL⌉₊+1) := by
  let M := varCount (n*L) L
  let w := M^(2*⌈CL⌉₊)
  have h : n+1 ≤ M := by
    unfold M varCount
    have hl := G.degree
    have h1 : n ≤ n*L := Nat.le_mul_of_pos_right n hl
    have h2 : n*L ≤ n*L*L := Nat.le_mul_of_pos_right _ hl
    nlinarith
  have hm : 1 ≤ M := by omega
  have hw : 1 ≤ w := one_le_pow₀ hm
  have he : 2^(2*L) ≤ w := star_width_poly G hu
  rw [pow_succ]
  apply (formula_bound G i).trans
  have t : 2^(2*L) * (2*(n+1)+6*M) ≤ w * (2*M + 6*M) :=
    Nat.mul_le_mul he (by omega)
  change 1 + 2*(n+1) + 2^(2*L) * (2*(n+1)+6*M) ≤ 11*(w*M)
  nlinarith

/-- Number of arithmetic formula nodes for the whole list. Each test has
two data inputs and one selector. A raw triple uses 17 nodes and each
Boolean generator uses five, with binary subtraction allowed. -/
def listingSize :=
  (∑ k : Fin 3, formulaSize G k) + 17 * Fintype.card (Triple n L) + 5 * Fintype.card (Var n L)

theorem listing_bound (hu : (L:ℝ) ≤ CL * log₂ ↑(n*L)) :
    let M := varCount (n*L) L
    listingSize G ≤ 33 * M^(2*⌈CL⌉₊+1) + 17 * M^3 + 5*M := by
  intro M
  have he : (∑ k : Fin 3, formulaSize G k) ≤ 33 * M^(2*⌈CL⌉₊+1) := by
    apply (sum_le_sum (s := univ) (fun k _ => polynomial_formula G k hu)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    unfold M
    exact le_of_eq (by ring)
  have hh := generators_le (n := n) G.degree
  rw [variable_count G.degree] at hh
  unfold listingSize
  rw [variable_count G.degree]
  unfold M at *
  omega

end Stars

namespace Paths
variable {n L a b : ℕ} {K : ℝ} {f g : Poly n L}
def SumOf (w : ℕ) (p : Poly n L) : Prop :=
  ∃ q : Fin w → Var n L → U, p = ∑ z, ∏ v, value v (q z v)

theorem mul (hf : SumOf a f) (hg : SumOf b g) : SumOf (a*b) (f*g) := by
  obtain ⟨p,rfl⟩ := hf
  obtain ⟨q,rfl⟩ := hg
  let e : Fin a × Fin b ≃ Fin (a*b) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun k v => p (e.symm k).1 v * q (e.symm k).2 v,?_⟩
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sum_mul_sum]
  simp only [Equiv.symm_apply_apply,map_mul,prod_mul_distrib]

theorem single (v : Var n L) (p : U) : SumOf 1 (value v p) := by
  refine ⟨fun _ x => if x = v then p else 1,?_⟩
  simp only [Fintype.sum_unique]
  rw [prod_eq_single v]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem var (v : Var n L) : SumOf 1 (X v : Poly n L) := by
  have he : value v Polynomial.X = X v := Polynomial.eval₂_X _ _
  exact he ▸ single v Polynomial.X

theorem pair (v u : Var n L) : SumOf 2 (X v + X u : Poly n L) := by
  obtain ⟨p,hp⟩ := var v
  obtain ⟨q,hq⟩ := var u
  refine ⟨fun k => if k = 0 then p 0 else q 0, ?_⟩
  rw [hp,hq,Fin.sum_univ_two]
  simp

theorem two_inputs (G : Cycle n L K) (i : Fin 3) (a : Test n L) :
    ∃ v u, diff G i a = X v + X u := by
  rcases a with _|⟨j,s⟩
  · exact ⟨_,_,rfl⟩
  · obtain ⟨v,u,h,hs⟩ := Finset.card_eq_two.mp s.property
    rw [diff,hs,sum_pair h]
    exact ⟨_,_,rfl⟩

theorem test (G : Cycle n L K) (i : Fin 3) (a : Test n L) : SumOf 2 (E G i a) := by
  obtain ⟨v,u,h⟩ := two_inputs G i a
  rw [E,h]
  exact mul (var _) (pair _ _)

theorem in_any_order {w : ℕ} (hw : 0 < w) (hf : SumOf w f) (l : List (Var n L))
    (once : l.Nodup) (allVars : ∀ v, v ∈ l) :
    ∃ A : ABP n L, A.width = w ∧ A.order = l ∧ A.output = f := by
  obtain ⟨p,hp⟩ := hf
  let s : Fin w := ⟨0,hw⟩
  have hn := List.ne_nil_of_mem (allVars (privateVar 0 false))
  let ι := Function.Embedding.refl (Fin w)
  obtain ⟨q,hq⟩ := absorb l hn once (fun v => Matrix.diagonal (fun k => p k v))
    (access s ι U) (out s U) (access s ι _) (out s _)
    (by intro v; ext i j; simp [atVar,RingHom.mapMatrix_apply,access,apply_ite (value v)])
    (by intro v; ext i j; simp [atVar,RingHom.mapMatrix_apply,out,apply_ite (value v)])
  refine ⟨⟨w,hw,l,once,allVars,q,s,s⟩,rfl,rfl,?_⟩
  change (l.map (fun v => atVar v (q v))).prod s s = f
  have hu : l.toFinset = univ := by ext; simp [allVars]
  rw [hq,diag,transfer,Matrix.single_apply_same,hp]
  apply sum_congr rfl
  intro z _
  rw [← List.prod_toFinset _ once,hu]
  rfl

theorem triple_abp (G : Cycle n L K) (t : Triple n L) (l : List (Var n L))
    (once : l.Nodup) (allVars : ∀ v, v ∈ l) :
    ∃ A : ABP n L, A.width = 8 ∧ A.order = l ∧ A.output = Q G t :=
  in_any_order (by decide : 0 < 8)
    (mul (mul (test G 0 t.1) (test G 1 t.2.1)) (test G 2 t.2.2)) l once allVars

theorem boolean_abp (v : Var n L) (l : List (Var n L))
    (once : l.Nodup) (allVars : ∀ x, x ∈ l) :
    ∃ A : ABP n L, A.width = 1 ∧ A.order = l ∧ A.output = boolean v := by
  have he : value v (Polynomial.X ^ 2 - Polynomial.X) = boolean v := by
    rw [map_sub,map_pow,boolean]
    rw [show value v Polynomial.X = X v from Polynomial.eval₂_X _ _]
  rw [← he]
  exact in_any_order (by decide) (single _ _) l once allVars

end Paths

end B
end Indep

