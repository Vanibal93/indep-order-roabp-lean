module
public import Indep.Base

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Cut
variable {V E : Type} [Fintype E] (a b : E → V)

/-- Parallel edges have distinct indices in E. -/
def gain (s : Finset V) (c : V → Bool) (e : E) : ℤ :=
  if a e ∈ s ∧ b e ∈ s then (if c (a e) ≠ c (b e) then 1 else -1) else 0

def paint (c : V → Bool) (v : V) (t : Bool) (w : V) := if w = v then t else c w

omit [Fintype E] in
theorem step_gain (v : V) (s : Finset V) (hv : v ∉ s) (c : V → Bool)
    (e : E) (hne : a e ≠ b e) :
    gain a b (insert v s) (paint c v true) e +
    gain a b (insert v s) (paint c v false) e = 2 * gain a b s c e := by
  by_cases ha : a e = v
  · have hb : b e ≠ v := by grind
    cases h : c (b e) <;> simp [gain, paint, ha, hb, hv, h] <;> split <;> decide
  by_cases hb : b e = v
  · cases h : c (a e) <;> simp [gain, paint, ha, hb, hv, h] <;> split <;> decide
  simp [gain, paint, ha, hb]
  split_ifs <;> decide

theorem greedy (hne : ∀ e, a e ≠ b e) (s : Finset V) :
    ∃ c : V → Bool, 0 ≤ ∑ e, gain a b s c e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp [gain]⟩
  | @insert v s hv ih =>
    obtain ⟨c,hc⟩ := ih
    have step := sum_congr (s₁ := (univ : Finset E)) rfl
      (fun i _ => step_gain a b v s hv c i (hne i))
    rw [sum_add_distrib, ← mul_sum] at step
    rcases le_total (∑ e, gain a b (insert v s) (paint c v true) e)
      (∑ e, gain a b (insert v s) (paint c v false) e) with h|h
    · exact ⟨paint c v false, by linarith⟩
    · exact ⟨paint c v true, by linarith⟩

def cross (c : V → Bool) : Finset E := univ.filter (fun e => c (a e) ≠ c (b e))

theorem half [Fintype V] (hne : ∀ e, a e ≠ b e) :
    ∃ c : V → Bool, Fintype.card E ≤ 2 * (cross a b c).card := by
  obtain ⟨c,h⟩ := greedy a b hne univ
  have step : ∀ e, gain a b univ c e =
      2 * (if c (a e) ≠ c (b e) then (1:ℤ) else 0) - 1 := by
    intro e
    simp only [gain, mem_univ, and_self, ↓reduceIte]
    split <;> decide
  simp only [step, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h
  refine ⟨c,?_⟩
  unfold cross
  exact_mod_cast sub_nonneg.mp h

def left (c : V → Bool) (e : E) := if c (a e) then a e else b e
def degree [DecidableEq V] (c : V → Bool) (v : V) :=
  ((cross a b c).filter (fun e => left a b c e = v)).card

theorem left_count [DecidableEq V] [Fintype V] (c : V → Bool) :
    ∑ j, degree a b c j = (cross a b c).card := by
  unfold degree
  rw [sum_card_fiberwise_eq_card_filter (cross a b c) univ (left a b c)]
  simp

theorem on_left [DecidableEq V] (c : V → Bool) {v : V} (hv : 0 < degree a b c v) :
    c v = true := by
  obtain ⟨e,h⟩ := card_pos.mp hv
  simp only [mem_filter, cross, mem_univ, true_and] at h
  rw [← h.2]
  unfold left
  cases ha : c (a e) <;> cases hb : c (b e) <;> simp_all

theorem many {m B : ℕ} (hB : 0 < B) (k : Fin m → ℕ) (hk : ∀ i, k i ≤ B)
    (ht : 2*m*B ≤ 12288 * ∑ j, k j) :
    m ≤ 12288 * (univ.filter (fun i => B ≤ 12288 * k i)).card := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    show 12288 * k i ≤ B + (if B ≤ 12288 * k i then 1 else 0) * (12288 * B) from by
      have := hk i
      split <;> simp <;> omega)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← sum_mul, sum_boole] at h
  apply le_of_mul_le_mul_right _ hB
  push_cast at h
  nlinarith

end Cut
end Indep
