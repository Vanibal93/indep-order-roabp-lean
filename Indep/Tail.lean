module
public import Indep.Moments

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Real
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  have := Fintype.card_pos (α := Ω)
  field_simp

theorem chance_union (B : I → Ω → Prop) (A : Ω → Prop)
    (h : ∀ x, A x → ∃ i, B i x) :
    chance A ≤ ∑ i, chance (B i) := by
  calc
    _ ≤ avg (fun x => ∑ i, flag (B i x)) := by
      apply avg_mono
      intro x
      have nn (i : I) (_ : i ∈ univ) : 0 ≤ flag (B i x) := by unfold flag; split <;> norm_num
      split
      · rename_i hx
        obtain ⟨i,hi⟩ := h x hx
        simpa [flag, hi] using single_le_sum nn (mem_univ i)
      · exact sum_nonneg nn
    _ = _ := by unfold chance avg flag; rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]

theorem avg_prod [DecidableEq I] {O : I → Type} [∀ i, Fintype (O i)]
    (g : ∀ i, O i → ℝ) :
    avg (fun w : ∀ i, O i => ∏ i, g i (w i)) = ∏ i, avg (g i) := by
  unfold avg
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]

theorem exp_minus {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t^2/2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos t)]
  have hn : 0 ≤ 1 - t + t^2/2 := by nlinarith [sq_nonneg (t-1)]
  nlinarith [mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg ht) hn, sq_nonneg (t^2)]

theorem bernoulli_mgf [Nonempty Ω] (B : Ω → Prop) {t p : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : p ≤ chance B) :
    avg (fun x => exp (-t * flag (B x))) ≤ exp (p * (-t + t^2/2)) := by
  have e : avg (fun x => exp (-t * flag (B x))) =
      1 + (exp (-t) - 1) * chance B := by
    have aux (x : Ω) : exp (-t * flag (B x)) = 1 + (exp (-t) - 1) * flag (B x) := by
      unfold flag
      split <;> simp
    simp only [avg, aux, sum_add_distrib, ← mul_sum, add_div]
    rw [show (∑ _ : Ω, (1:ℝ)) / Fintype.card Ω = 1 from avg_const 1, mul_div_assoc]
    rfl
  rw [e]
  have hp' : 0 ≤ chance B := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intros
    split <;> norm_num
  have ht2 : -t + t^2/2 ≤ 0 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right (exp_minus ht) hp'
  have hc := mul_le_mul_of_nonpos_left hp ht2
  linarith [add_one_le_exp (p * (-t + t^2/2))]

omit [Fintype I] in
theorem nnprod {s : Finset I} {f g : I → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    simp only [forall_mem_insert] at hn hle
    exact mul_le_mul hle.1 (ih hn.2 hle.2) (prod_nonneg hn.2) (hn.1.trans hle.1)

/-- Multiplicative lower tail for independent trials, including unequal
sample spaces, tested with a common lower bound on success probability. -/
theorem lower_tail [DecidableEq I] {O : I → Type} [∀ i, Fintype (O i)]
    [∀ i, Nonempty (O i)] (B : ∀ i, O i → Prop) {p t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : ∀ i, p ≤ chance (B i)) :
    chance (fun w : ∀ i, O i => (∑ i, flag (B i (w i))) <
      (1-t)*p*Fintype.card I) ≤ exp (-t^2*p*Fintype.card I/2) := by
  let z := (1-t)*p*Fintype.card I
  let M (i : I) (v : O i) := exp (-t * flag (B i v))
  have pp : 0 < exp (-t * z) := exp_pos _
  apply le_of_mul_le_mul_left _ pp
  calc
    _ ≤ avg (fun w : ∀ i, O i => ∏ i, M i (w i)) := by
      unfold chance avg
      rw [← mul_div_assoc, mul_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine sum_le_sum fun w _ => ?_
      dsimp [M]
      rw [← Real.exp_sum, ← mul_sum]
      split
      · rename_i hx
        rw [mul_one]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.le (neg_nonpos.mpr ht))
      · rw [mul_zero]; exact (exp_pos _).le
    _ = ∏ i, avg (M i) := avg_prod M
    _ ≤ ∏ _ : I, exp (p * (-t+t^2/2)) := by
      apply nnprod
      · intro i _
        exact div_nonneg (sum_nonneg (fun j _ => (exp_pos _).le)) (by positivity)
      · exact fun i _ => bernoulli_mgf (B i) ht ht' (hp i)
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_add, sum_const, card_univ, nsmul_eq_mul]
      unfold z
      congr 1
      ring

end Indep
