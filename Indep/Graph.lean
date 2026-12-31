module
public import Indep.Owner
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Real
namespace Graph
variable {n L : ℕ} {K : ℝ}

/-- Edges are individually named. A link has no parallel edges and the
two shores are distinct by their tags. The only spectral consequence used
is EML, supplied at the interface rather than asserted as a theorem. -/
structure Link (n L : ℕ) (K : ℝ) where
  left : Fin (n*L) → Fin n
  right : Fin (n*L) → Fin n
  simple : Function.Injective (fun e => (left e, right e))
  leftRegular : ∀ v, (univ.filter fun e => left e = v).card = L
  rightRegular : ∀ v, (univ.filter fun e => right e = v).card = L
  mixing : ∀ S U : Finset (Fin n),
    |(((univ.filter fun e => left e ∈ S ∧ right e ∈ U).card : ℕ) : ℝ) -
      L * (S.card:ℝ) * U.card / n| ≤ K * √(L:ℝ) * √((S.card:ℝ)*U.card)

structure Cycle (n L : ℕ) (K : ℝ) where
  nv : 0 < n
  degree : 0 < L
  nonneg : 0 ≤ K
  large : 200 * Real.log ((n:ℝ)*L) ≤ L
  link : Fin 3 → Link n L K

abbrev Edge (n L : ℕ) := Fin 3 × Fin (n*L)

def endpoint (G : Cycle n L K) (e : Edge n L) (b : Bool) : Vertex n :=
  if b then (e.1+1, (G.link e.1).right e.2) else (e.1, (G.link e.1).left e.2)

theorem simple_cycle (G : Cycle n L K) :
    Function.Injective (fun e => (endpoint G e false, endpoint G e true)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  simp [endpoint] at h
  obtain ⟨⟨rfl,hl⟩,_,hr⟩ := h
  rw [(G.link i).simple (a₁ := e) (a₂ := f) (Prod.ext hl hr)]

def heavy (B : Finset (Fin (n*L))) (f : Fin (n*L) → Fin n) :=
  univ.filter fun v => L ≤ 16 * (B.filter (fun e => f e = v)).card

theorem heavy_count (B : Finset (Fin (n*L))) (f : Fin (n*L) → Fin n) :
    (heavy B f).card * L ≤ 16 * B.card := by
  calc
    _ = ∑ _ ∈ heavy B f, L := by simp
    _ ≤ ∑ v ∈ heavy B f, 16 * (B.filter (fun e => f e = v)).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ v, 16 * (B.filter (fun e => f e = v)).card :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum, sum_card_fiberwise_eq_card_filter B univ f]; simp

theorem mixing_numeric {s u b l v k e : ℝ} (hv : 0 < v) (hl : 0 < l)
    (hk : 0 ≤ k) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hs' : s*l ≤ 16*b) (hu' : u*l ≤ 16*b)
    (em : |e - l*s*u/v| ≤ k * √l * √(s*u)) :
    e ≤ b * (256*b/(v*l) + 16*k/√l) := by
  have ht : s*u ≤ (16*b/l)^2 := by
    rw [sq]
    exact mul_le_mul ((le_div_iff₀ hl).mpr hs') ((le_div_iff₀ hl).mpr hu') hu (by positivity)
  have hsqrt : √(s*u) ≤ 16*b/l := sqrt_le_iff.mpr ⟨by positivity,ht⟩
  have e1 : l*s*u/v ≤ b*(256*b/(v*l)) := by
    rw [mul_assoc l s u]
    calc
      _ ≤ l*(16*b/l)^2/v := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hl.le) hv.le
      _ = _ := by field_simp; ring
  have e2 : k * √l * √(s*u) ≤ b*(16*k/√l) := by
    calc
      _ ≤ k * √l * (16*b/l) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = _ := by field_simp; rw [Real.sq_sqrt hl.le]; ring
  linarith [(abs_le.mp em).2]

theorem heavy_mixing (G : Cycle n L K) (i : Fin 3) (B : Finset (Fin (n*L))) :
    let g := G.link i
    let S := heavy B g.left
    let U := heavy B g.right
    (((univ.filter fun e => g.left e ∈ S ∧ g.right e ∈ U).card : ℕ) : ℝ) ≤
      B.card * (256*(B.card:ℝ)/((n:ℝ)*L) + 16*K/√(L:ℝ)) := by
  let g := G.link i
  exact mixing_numeric (by exact_mod_cast G.nv : (0:ℝ) < n)
    (by exact_mod_cast G.degree : (0:ℝ) < L) G.nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast heavy_count B g.left) (by exact_mod_cast heavy_count B g.right)
    (g.mixing (heavy B g.left) (heavy B g.right))

theorem discard_bound {N L : ℕ} {V : Type} [Fintype V] (A : V → ℕ)
    (hn : Fintype.card V * L = 2*N) (ha : N ≤ 3 * ∑ v, A v) :
    N ≤ 12 * ∑ v, if L ≤ 8*A v then A v else 0 := by
  have hh := sum_le_sum (s := univ) fun v _ =>
    show 8*A v ≤ 8*(if L ≤ 8*A v then A v else 0) + L by split <;> omega
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, hn] at hh
  omega

theorem partner_count {E J : Type} [DecidableEq J] (A : Finset E) (block : E → J)
    (e : E) (ha : L ≤ 8*A.card) (hl : 16*(A.filter (fun f => block f = block e)).card < L) :
    L ≤ 16*(A.filter (fun f => block f ≠ block e)).card := by
  have hh := Finset.card_filter_add_card_filter_not (s := A) (fun f => block f = block e)
  change L ≤ 16*(A.filter (fun f => ¬ block f = block e)).card
  omega

theorem matching_expectation {z N l d count : ℝ} (hl : 0 < l)
    (hd : N/12 ≤ d) (hc : d*(l/16) ≤ 2*count) (hz : count*(1/(4*l)) ≤ z) :
    N/1536 ≤ z := by
  apply le_trans _ hz
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd hl.le]

end Graph
end Indep
