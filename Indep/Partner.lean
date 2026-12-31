module
public import Indep.Owner
public import Indep.Match
public import Indep.Graph

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Matching

theorem uniform_image {A B : Type} [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) (a : A) (b : B) :
    chance (fun f : A ↪ B => f a = b) = 1 / (Fintype.card B : ℝ) := by
  have := Function.Embedding.nonempty_of_card_le h
  have he (c : B) : chance (fun f : A ↪ B => f a = c) = chance (fun f : A ↪ B => f a = b) := by
    let e := Equiv.embeddingCongr (Equiv.refl A) (Equiv.swap b c)
    have h1 (f : A ↪ B) : (e f) a = b ↔ f a = c := by
      change Equiv.swap b c (f a) = b ↔ _
      rw [← Equiv.eq_symm_apply]
      simp
    simpa only [chance, h1] using avg_equiv e (fun f => if f a = b then (1:ℝ) else 0)
  have total : (∑ c, chance (fun f : A ↪ B => f a = c)) = 1 := by
    unfold chance avg
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    have hpos : 0 < Fintype.card (A ↪ B) := Fintype.card_pos
    rw [Fintype.card_embedding_eq] at hpos
    simp [hpos.ne']
  rw [sum_congr rfl (fun c _ => he c),sum_const,card_univ,nsmul_eq_mul] at total
  have hp : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b⟩
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans total)

/-- Given a split, use a uniform injection from the smaller class.
Swapping the roles at a tie gives the same probability for this pair. -/
def splitRate {A B : Type} [Fintype A] [Fintype B] (a : A) (b : B) : ℝ :=
  if Fintype.card A ≤ Fintype.card B then chance (fun f : A ↪ B => f a = b)
  else chance (fun f : B ↪ A => f b = a)

theorem split_formula {A B : Type} [Fintype A] [Fintype B] (a : A) (b : B) :
    splitRate a b = 1 / (max (Fintype.card A) (Fintype.card B) : ℕ) := by
  unfold splitRate
  split
  · rename_i h
    rw [uniform_image h, max_eq_right h]
  · rename_i h
    rw [uniform_image (le_of_not_ge h), max_eq_left (le_of_not_ge h)]

variable {d L : ℕ}

def splitPoint (w : Bits d) (i : Fin d) : {x // w x = w i} := ⟨i,rfl⟩

def rate (i j : Fin d) (w : Bits d) : ℝ :=
  if w i ≠ w j then splitRate (splitPoint w i) (splitPoint w j) else 0

theorem opposite {i j : Fin d} (h : i ≠ j) :
    chance (fun w : Bits d => w i ≠ w j) = 1/2 := by
  let e : Bool ↪ Fin d := ⟨fun b => if b then j else i, by
    intro a b
    cases a <;> cases b <;> simp [h,h.symm]⟩
  have hp := project_chance (Ω := Bool) e (fun w => w false ≠ w true)
  have hh : chance (fun w : Bool → Bool => w false ≠ w true) = 1/2 := by
    let p : Bool × Bool ≃ (Bool → Bool) := {
      toFun := fun t b => if b then t.2 else t.1
      invFun := fun f => (f false, f true)
      left_inv := by intro t; rfl
      right_inv := by intro f; funext b; cases b <;> rfl }
    unfold chance
    rw [← avg_equiv p]
    norm_num [avg,p,Fintype.sum_prod_type,Fintype.sum_bool]
  let C := fun w : Bits d => w i ≠ w j
  let d1 : Fintype (Bits d) := inferInstance
  let d2 : Fintype (Bits d) :=
    @Pi.instFintype (Fin d) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
      _ (fun _ => inferInstance)
  have ee : d1 = d2 := Subsingleton.elim _ _
  change @chance (Bits d) d1 C = _
  rw [ee]
  exact hp.trans hh

theorem pair_probability {i j : Fin d} (h : i ≠ j) (hd : d ≤ 2*L) :
    1/(4*(L:ℝ)) ≤ avg (rate i j) := by
  have hl : 0 < L := by have := i.isLt; omega
  have hh (w : Bits d) : flag (w i ≠ w j) / (2*(L:ℝ)) ≤ rate i j w := by
    unfold flag rate
    split
    · rw [split_formula]
      have ht (x : Fin d) : Fintype.card {k // w k = w x} ≤ d :=
        (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
      have hb (x : Fin d) : 0 < Fintype.card {k // w k = w x} :=
        Fintype.card_pos_iff.mpr ⟨splitPoint w x⟩
      apply one_div_le_one_div_of_le
      · exact_mod_cast lt_of_lt_of_le (hb i) (le_max_left _ _)
      · exact_mod_cast le_trans (max_le (ht i) (ht j)) hd
    · simp
  apply le_trans _ (avg_mono hh)
  have eq : avg (fun w : Bits d => flag (w i ≠ w j) / (2*(L:ℝ))) =
      chance (fun w : Bits d => w i ≠ w j) / (2*(L:ℝ)) := by
    unfold chance avg flag
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  rw [eq,opposite h]
  exact le_of_eq (by ring)


def vertexMass {J : Type} [DecidableEq J] (A : Finset (Fin d)) (block : Fin d → J) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => block j ≠ block i), avg (rate i j)

theorem vertex_lower {J : Type} [DecidableEq J] (A : Finset (Fin d)) (block : Fin d → J)
    (hl : 0 < L) (hd : d ≤ 2*L)
    (light : ∀ i ∈ A, 16*(A.filter (fun j => block j = block i)).card < L) :
    ((if L ≤ 8*A.card then A.card else 0 : ℕ) : ℝ)/64 ≤ vertexMass A block := by
  unfold vertexMass
  split
  · rename_i ha
    calc
      _ = ∑ _ ∈ A, (1:ℝ)/64 := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        let S := A.filter (fun j => block j ≠ block i)
        have hs : (L:ℝ) ≤ 16*(S.card:ℝ) := by
          exact_mod_cast Graph.partner_count A block i ha (light i hi)
        calc
          (1:ℝ)/64 ≤ ∑ _ ∈ S, 1/(4*(L:ℝ)) := by
            rw [sum_const,nsmul_eq_mul]
            field_simp
            linarith
          _ ≤ _ := sum_le_sum (fun j hj =>
            pair_probability (fun h => (mem_filter.mp hj).2 (congrArg block h.symm)) hd)
  · simp only [Nat.cast_zero,zero_div]
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j hj
    exact le_trans (by positivity : (0:ℝ) ≤ 1/(4*(L:ℝ)))
      (pair_probability (fun h => (mem_filter.mp hj).2 (congrArg block h.symm)) hd)

/-- The expected number of unordered candidate pairs under the direct
law, computed as half the sum of their ordered inclusion probabilities. -/
theorem expected_candidates {V J : Type} [Fintype V] [DecidableEq J]
    {N : ℕ} (D : V → ℕ) (A : ∀ v, Finset (Fin (D v))) (block : ∀ v, Fin (D v) → J)
    (hl : 0 < L) (hn : Fintype.card V * L = 2*N) (hd : ∀ v, D v ≤ 2*L)
    (ha : N ≤ 3 * ∑ v, (A v).card)
    (light : ∀ v, ∀ i ∈ A v, 16*((A v).filter (fun j => block v j = block v i)).card < L) :
    (N:ℝ)/1536 ≤ (∑ v, vertexMass (A v) (block v))/2 := by
  have low := Graph.discard_bound (fun v => (A v).card) hn ha
  have lb : (N:ℝ) ≤ 12 * ∑ v, ((if L ≤ 8*(A v).card then (A v).card else 0 : ℕ):ℝ) := by
    exact_mod_cast low
  have ht := sum_le_sum (s := univ) (fun v _ =>
    vertex_lower (A v) (block v) hl (hd v) (light v))
  simp only [div_eq_mul_inv, ← sum_mul] at ht
  linarith

end Matching
end Indep
