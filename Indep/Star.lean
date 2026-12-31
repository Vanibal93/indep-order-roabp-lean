module
public import Indep.Blocks
public import Indep.Mask

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Matrix
variable {a c w m : ℕ}

def star (e : Fin c → Fin a × Fin a) (x : Bits a) (t : Bits c) : F :=
  ∏ j, (1 + bit (t j) * (bit (x (e j).1) + bit (x (e j).2)))

theorem star_interpolation (e : Fin c → Fin a × Fin a) (x : Bits a) (t : Bits c) :
    star e x t = ∑ z : Bits a,
      (∏ i, (1 + bit (x i) + bit (z i))) *
      (∏ j, if z (e j).1 = z (e j).2 then (1:F) else 1 + bit (t j)) := by
  rw [sum_eq_single x]
  case h₁ => simp
  case h₀ =>
    intro z _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm h)
    rw [prod_eq_zero (mem_univ i) (by rw [data_eq]; simp [eqBit, hi]), zero_mul]
  simp only [data_eq, eqBit, ↓reduceIte, prod_const_one, one_mul]
  unfold star
  apply prod_congr rfl
  intro j _
  generalize x (e j).1 = l
  generalize x (e j).2 = r
  cases l <;> cases r <;> simp [bit, plus_self]

def leaf (e : Fin c → Fin a × Fin a) (z : Bits a) :
    Fin a ⊕ Fin c → Bool → F
  | .inl i, b => 1 + bit b + bit (z i)
  | .inr j, b => if z (e j).1 = z (e j).2 then 1 else 1 + bit b

theorem star_paths (e : Fin c → Fin a × Fin a) (u : Fin a ⊕ Fin c → Bool) :
    star e (u ∘ Sum.inl) (u ∘ Sum.inr) =
      ∑ z : Bits a, ∏ v, leaf e z v (u v) := by
  simp only [star_interpolation, Fintype.prod_sum_type, Function.comp_apply, leaf]

theorem diagonal_list {I : Type} (l : List I) (d : I → Fin w → F) :
    (l.map (fun i => diagonal (d i))).prod =
      diagonal (fun k => (l.map (fun i => d i k)).prod) := by
  induction l with
  | nil => simp [Matrix.diagonal_one]
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, diagonal_mul_diagonal]

def spread (s : Fin w) (ι : Bits a ↪ Fin w) : Mat w :=
  of fun i k => if s = i ∧ k ∈ Set.range ι then 1 else 0
def gather (s : Fin w) : Mat w := of fun _ j => if s = j then 1 else 0

theorem transfer (s : Fin w) (ι : Bits a ↪ Fin w) (d : Fin w → F) :
    spread s ι * diagonal d * gather s =
      Matrix.single s s (∑ z, d (ι z)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, spread, gather, of_apply, single_apply]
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
    (fun k hk => by simp only [hk, ↓reduceIte]) (fun z => by have hz : ι z ∈ Set.range ι := ⟨z,rfl⟩; simp only [hz, ↓reduceIte])

theorem chain_single (s : Fin w) (p : Fin (m+1) → F) :
    (List.ofFn (fun j => Matrix.single s s (p j))).prod =
    Matrix.single s s (∏ i, p i) := by
  induction m with
  | zero => simp [List.ofFn_succ]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => p i.succ),
      Matrix.single_mul_single_same, Fin.prod_univ_succ p]

abbrev Vars (a c : Fin (m+1) → ℕ) := Σ j, Fin (a j) ⊕ Fin (c j)
def orderBlocks (a c : Fin (m+1) → ℕ) (j : Fin (m+1)) : List (Vars a c) :=
  (univ : Finset (Fin (a j) ⊕ Fin (c j))).toList.map (Sigma.mk j)

theorem order_once (a c : Fin (m+1) → ℕ) :
    ((List.ofFn (orderBlocks a c)).flatten).Nodup := by
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    exact List.Nodup.map (fun _ _ h => by simpa using h) (nodup_toList _)
  · rw [List.pairwise_ofFn]
    intro i j hij x hx hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,e⟩ := List.mem_map.mp hy
    exact hij.ne (congrArg Sigma.fst e.symm)

/-- A disjoint color, including stars of smaller size such as a private pair.
The variables are the tagged disjoint union of the local data and selectors. -/
theorem color_width {L : ℕ} (a c : Fin (m+1) → ℕ) (ha : ∀ j, a j ≤ 2*L)
    (e : ∀ j, Fin (c j) → Fin (a j) × Fin (a j)) :
    ∃ P : Program (Vars a c) (2^(2*L)) m, ∀ u,
      P.eval u = ∏ j, star (e j) (fun i => u ⟨j,.inl i⟩) (fun k => u ⟨j,.inr k⟩) := by
  let w := 2^(2*L)
  let s : Fin w := ⟨0,by unfold w; positivity⟩
  have he (j : Fin (m+1)) : Nonempty (Bits (a j) ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [card_bits, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (ha j))
  let ι := fun j => Classical.choice (he j)
  let P : Program (Vars a c) w m :=
    { blocks := orderBlocks a c
      once := order_once a c
      step := fun v b => diagonal (fun k =>
        leaf (e v.1) (Function.invFun (ι v.1) k) v.2 b)
      left := fun j => spread s (ι j)
      right := fun _ => gather s
      src := s
      dst := s }
  refine ⟨P,fun u => ?_⟩
  let p (j : Fin (m+1)) := star (e j) (fun i => u ⟨j,.inl i⟩) (fun k => u ⟨j,.inr k⟩)
  have cell : (fun j => P.chunk j u) = (fun j => Matrix.single s s (p j)) := by
    funext j
    let input : Fin (a j) ⊕ Fin (c j) → Bool := fun v => u ⟨j,v⟩
    let d := fun v k => leaf (e j) (Function.invFun (ι j) k) v (input v)
    unfold Program.chunk
    simp only [P,orderBlocks,List.map_map,Function.comp_def]
    change spread s (ι j) * (univ.toList.map (fun i => diagonal (d i))).prod *
      gather s = Matrix.single s s (p j)
    rw [diagonal_list, transfer]
    congr 1
    refine Eq.trans ?_ (star_paths (e j) input).symm
    refine sum_congr rfl fun z _ => ?_
    rw [prod_map_toList]
    simp only [d, Function.leftInverse_invFun (ι j).injective z]
  unfold Program.eval
  rw [cell, chain_single]
  exact Matrix.single_apply_same _ _ _

end Indep
