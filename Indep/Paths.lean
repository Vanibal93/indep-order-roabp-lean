module
public import Indep.Stars


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

namespace Paths
open MvPolynomial Matrix
variable {n L w : ℕ}
abbrev U := Polynomial F
abbrev Sq (w : ℕ) (R : Type) := Matrix (Fin w) (Fin w) R
def value (v : Var n L) : U →+* Poly n L := Polynomial.eval₂RingHom C (X v)
def atVar (v : Var n L) : Sq w U →+* Sq w (Poly n L) := (value v).mapMatrix

theorem absorb (l : List (Var n L)) (hne : l ≠ []) (ho : l.Nodup)
    (D : Var n L → Sq w U)
    (A B : Sq w U) (a b : Sq w (Poly n L))
    (ha : ∀ v, atVar v A = a) (hb : ∀ v, atVar v B = b) :
    ∃ f : Var n L → Sq w U, (l.map (fun v => atVar v (f v))).prod =
      a * (l.map (fun v => atVar v (D v))).prod * b := by
  induction l generalizing A a with
  | nil => contradiction
  | cons u l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨fun v => A * D v * B,by simp [ha,hb]⟩
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp ho
    obtain ⟨f,hf⟩ := ih h hl 1 1 fun v => map_one _
    refine ⟨fun v => if v = u then A * D v else f v, ?_⟩
    have he : l.map (fun v => atVar v (if v = u then A * D v else f v)) =
        l.map (fun v => atVar v (f v)) := by
      apply List.map_congr_left
      intro v hv
      rw [ite_eq_right (show v ≠ u from fun e => hn (e ▸ hv))]
    simp only [List.map_cons,List.prod_cons,↓reduceIte,he,hf,map_mul,ha,one_mul,mul_assoc]

theorem diag (l : List (Var n L)) (D : Var n L → Fin w → U) :
    (l.map (fun v => atVar v (diagonal (D v)))).prod =
      diagonal (fun k => (l.map (fun v => value v (D v k))).prod) := by
  have hd (v : Var n L) : atVar v (diagonal (D v)) = diagonal (fun k => value v (D v k)) := by
    ext i j
    by_cases h : i = j <;> simp [atVar,RingHom.mapMatrix_apply,h]
  simp_rw [hd]
  induction l with
  | nil => simp [Matrix.diagonal_one]
  | cons v l ih => simp only [List.map_cons,List.prod_cons,ih,diagonal_mul_diagonal]

variable {Z : Type} [Fintype Z]
def access (s : Fin w) (ι : Z ↪ Fin w) (R : Type) [Zero R] [One R] : Sq w R :=
  of fun i k => if s = i ∧ k ∈ Set.range ι then 1 else 0
def out (s : Fin w) (R : Type) [Zero R] [One R] : Sq w R :=
  of fun _ k => if s = k then 1 else 0

theorem transfer {R : Type} [CommSemiring R] (s : Fin w) (ι : Z ↪ Fin w) (d : Fin w → R) :
    access s ι R * diagonal d * out s R =
      Matrix.single s s (∑ z, d (ι z)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, access, out, of_apply, single_apply]
  by_cases hi : s = i
  case neg => simp [hi]
  subst i
  by_cases hj : s = j
  case neg => simp [hj]
  subst j
  simp only [true_and, and_self, ↓reduceIte, mul_one, ite_mul, one_mul, zero_mul]
  symm
  exact Fintype.sum_of_injective ι ι.injective (fun z => d (ι z))
    (fun k => if k ∈ Set.range ι then d k else 0)
    (fun k hk => by simp only [hk, ↓reduceIte])
    (fun z => by have hz : ι z ∈ Set.range ι := ⟨z,rfl⟩; simp only [hz, ↓reduceIte])

theorem block [Nonempty Z] (S : Finset (Var n L)) (hne : S.Nonempty) (s : Fin w)
    (p : Z → Var n L → U) (hw : Fintype.card Z ≤ w) :
    ∃ f : Var n L → Sq w U, (S.toList.map (fun v => atVar v (f v))).prod =
      Matrix.single s s (∑ z, ∏ v ∈ S, value v (p z v)) := by
  have he : Nonempty (Z ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hw)
  let ι := Classical.choice he
  let d (v : Var n L) (k) := p (Function.invFun ι k) v
  have hh : S.toList ≠ [] := by simpa using hne.ne_empty
  obtain ⟨f,hf⟩ := absorb S.toList hh (nodup_toList _)
    (fun v => diagonal (d v)) (access s ι U) (out s U) (access s ι _) (out s _)
    (by intro v; ext i j; simp [atVar,RingHom.mapMatrix_apply,access,apply_ite (value v)])
    (by intro v; ext i j; simp [atVar,RingHom.mapMatrix_apply,out,apply_ite (value v)])
  refine ⟨f,?_⟩
  rw [hf,diag S.toList d,transfer]
  simp only [d,Function.leftInverse_invFun ι.injective _, prod_map_toList]

theorem chain {J : Type} (s : Fin w) (p : J → Poly n L) (l : List J) (h : l ≠ []) :
    (l.map (fun j => Matrix.single s s (p j))).prod = Matrix.single s s (l.map p).prod := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases ht : l = []
    · simp [ht]
    simp only [List.map_cons,List.prod_cons,ih ht,Matrix.single_mul_single_same]

def vars {J : Type} [DecidableEq J] (g : Var n L → J) (j : J) :=
  univ.filter (fun v => g v = j)

theorem compile {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
    {T : J → Type} [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)]
    (g : Var n L → J) (hg : Function.Surjective g)
    (p : ∀ j, T j → Var n L → U) (hw : ∀ j, Fintype.card (T j) ≤ w) (hp : 0 < w) :
    ∃ A : ABP n L, A.width = w ∧
      A.output = ∏ j, ∑ z, ∏ v ∈ vars g j, value v (p j z v) := by
  let s : Fin w := ⟨0,hp⟩
  let js := (univ : Finset J).toList
  let vs := fun j => (vars g j).toList
  have iffV (v) (j) : v ∈ vs j ↔ g v = j := by simp [vs,vars]
  have hn (j) : (vars g j).Nonempty := by
    obtain ⟨v,hv⟩ := hg j
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have nd : (js.map vs).flatten.Nodup := by
    rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      exact nodup_toList _
    rw [List.pairwise_map]
    have hh : js.Nodup := nodup_toList _
    exact hh.imp (by
      intro j k hjk v h1 h2
      exact hjk (((iffV v j).mp h1).symm.trans ((iffV v k).mp h2)))
  have allV (v : Var n L) : v ∈ (js.map vs).flatten :=
    List.mem_flatten.mpr ⟨vs (g v),List.mem_map.mpr ⟨g v,by simp [js],rfl⟩,(iffV _ _).mpr rfl⟩
  choose f hf using fun j => block (vars g j) (hn j) s (p j) (hw j)
  let A : ABP n L := ⟨w,hp,(js.map vs).flatten,nd,allV,fun v => f (g v) v,s,s⟩
  let cost := fun j => ∑ z, ∏ v ∈ vars g j, value v (p j z v)
  have prod (j) : ((vs j).map (fun v => atVar v (f (g v) v))).prod = Matrix.single s s (cost j) := by
    refine Eq.trans ?_ (hf j)
    apply congrArg List.prod
    apply List.map_congr_left
    intro v hv
    rw [(iffV v j).mp hv]
  have nn : js ≠ [] := by simp [js]
  refine ⟨A,rfl,?_⟩
  change ((js.map vs).flatten.map (fun v => atVar v (f (g v) v))).prod s s = _
  rw [List.map_flatten,List.prod_flatten,List.map_map,List.map_map]
  simp only [Function.comp_def,prod]
  rw [chain s cost js nn,Matrix.single_apply_same]
  exact prod_map_toList _ _

end Paths

end B
end Indep

