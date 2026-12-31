module
public import Indep.Tail

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Equiv Real

theorem avg_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (g : B → ℝ) :
    avg (fun a => g (e a)) = avg g := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

theorem avg_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → ℝ) : avg (fun x : A × B => f x.1) = avg f := by
  simp only [avg, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Fintype.card_prod, Nat.cast_mul]
  have := Fintype.card_pos (α := B)
  rw [mul_comm (Fintype.card A : ℝ), mul_div_mul_left _ _ (by positivity)]

/-- Uniform bits on any injectively selected set of positions remain
uniform. The complement is a separate, unrestricted factor. -/
def separate {I E Ω : Type} (u : I ↪ E) :
    (E → Ω) ≃ (I → Ω) × ({x : E // x ∉ Set.range u} → Ω) :=
  let e := (sumCongr (Equiv.ofInjective _ u.injective)
    (Equiv.refl _)).trans (sumCompl (fun x => x ∈ Set.range u))
  (arrowCongr e.symm (Equiv.refl Ω)).trans (sumArrowEquivProdArrow _ _ Ω)

theorem project_avg {I E Ω : Type} [DecidableEq I] [Fintype I] [Fintype E] [Fintype Ω] [Nonempty Ω]
    (u : I ↪ E) (f : (I → Ω) → ℝ) :
    avg (fun w : E → Ω => f (w ∘ u)) = avg f :=
  (avg_equiv (separate (Ω := Ω) u) (fun x => f x.1)).trans (avg_pair f)

theorem project_chance {I E Ω : Type} [DecidableEq I] [Fintype I] [Fintype E]
    [Fintype Ω] [Nonempty Ω] (u : I ↪ E) (f : (I → Ω) → Prop) :
    chance (fun w : E → Ω => f (w ∘ u)) = chance f :=
  project_avg u (fun w => flag (f w))

abbrev Vertex (n : ℕ) := Fin 3 × Fin n
abbrev Obs := Bool × Bool

/-- The first bit chooses the endpoint, the second bit the side.
At a vertex, 'want' specifies its ownership bit for each incident edge. -/
def localCount {L : ℕ} (want : Bits (2*L)) (b : Bool) (w : Fin (2*L) → Obs) :=
  ∑ i, flag (w i = (want i,b))

theorem quarter (t : Obs) : chance (fun z : Obs => z = t) = 1/4 := by
  rcases t with ⟨x,y⟩
  cases x <;> cases y <;> norm_num [chance,avg,Obs,Fintype.sum_prod_type,Fintype.sum_bool] <;> decide

theorem vertex_tail {L : ℕ} (want : Bits (2*L)) (b : Bool) :
    chance (fun w : Fin (2*L) → Obs => localCount want b w < 2*L/5) ≤
      exp (-(L:ℝ)/100) := by
  have h := lower_tail (O := fun _ : Fin (2*L) => Obs)
    (fun i z => z = (want i,b)) (t := 1/5) (p := 1/4)
    (by norm_num) (by norm_num) (fun i => (quarter _).ge)
  rw [Fintype.card_fin] at h
  push_cast at h
  rw [show (1-1/5)*(1/4)*(2*(L:ℝ)) = 2*L/5 by ring,
    show -(1/5:ℝ)^2*(1/4)*(2*L)/2 = -(L:ℝ)/100 by ring] at h
  exact h

variable {n L : ℕ} {E : Type}
def pairs (inc : Vertex n → Fin (2*L) ↪ E) (want : Vertex n → Bits (2*L))
    (w : E → Obs) (i : Fin 3) : ℝ :=
  ∑ j, min (localCount (want (i,j)) true (w ∘ inc (i,j)))
           (localCount (want (i,j)) false (w ∘ inc (i,j)))

theorem ownership_chernoff [Fintype E] (inc : Vertex n → Fin (2*L) ↪ E)
    (want : Vertex n → Bits (2*L)) :
    chance (fun w => ∃ i, pairs inc want w i < 2*((n:ℝ)*L)/5) ≤
      6 * n * exp (-(L:ℝ)/100) := by
  let B (s : Vertex n × Bool) (w : E → Obs) :=
    localCount (want s.1) s.2 (w ∘ inc s.1) < 2*L/5
  apply le_trans (chance_union B _ ?_)
  · calc
      _ ≤ ∑ _ : Vertex n × Bool, exp (-(L:ℝ)/100) := by
        refine sum_le_sum fun s _ => ?_
        exact (project_chance (inc s.1) (fun x : Fin (2*L) → Obs =>
          localCount (want s.1) s.2 x < 2*L/5)).le.trans (vertex_tail _ _)
      _ = _ := by simp [Vertex]; ring
  · rintro w ⟨i,hi⟩
    by_contra! hf
    have hh (j : Fin n) (b : Bool) :
        2*(L:ℝ)/5 ≤ localCount (want (i,j)) b (w ∘ inc (i,j)) :=
      le_of_not_gt (hf ((i,j),b))
    apply (not_le.mpr hi)
    calc
      _ = ∑ _ : Fin n, 2*(L:ℝ)/5 := by simp; ring
      _ ≤ _ := sum_le_sum (fun j _ => le_min (hh j true) (hh j false))

/-- If 90 percent of N edges are eligible and the local ownership test
succeeds with probability at least 1/2, fewer than N/3 successes are rare. -/
theorem light_owner_tail {I : Type} [Fintype I] [DecidableEq I]
    (B : I → Bool → Prop) (N : ℕ) (hn : 9*N ≤ 10*Fintype.card I)
    (hp : ∀ i, 1/2 ≤ chance (B i)) :
    chance (fun w : I → Bool => (∑ i, flag (B i (w i))) < (N:ℝ)/3) ≤
      exp (-(N:ℝ)/80) := by
  have hs : 9*(N:ℝ) ≤ 10*Fintype.card I := by exact_mod_cast hn
  have h := lower_tail B (t := 1/4) (by norm_num) (by norm_num) hp
  refine le_trans ?_ (le_trans h (Real.exp_le_exp.mpr ?_))
  · apply avg_mono
    intro w
    split <;> split <;> norm_num1
    linarith
  · linarith

end Indep
