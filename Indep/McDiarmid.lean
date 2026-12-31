module
public import Indep.Hoeffding

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Real
namespace Bounded
variable {n : ℕ}

def Osc (Ω : Fin n → Type) (f : (∀ i, Ω i) → ℝ) (c : Fin n → ℝ) :=
  ∀ (i : Fin n) (x y : ∀ j, Ω j), (∀ j, j ≠ i → x j = y j) → f x - f y ≤ c i

theorem avg_cons (Ω : Fin (n+1) → Type) [∀ i, Fintype (Ω i)]
    (f : (∀ i, Ω i) → ℝ) :
    avg f = avg (fun a : Ω 0 => avg (fun x => f (Fin.cons a x))) := by
  rw [← avg_equiv (Fin.consEquiv Ω) f]
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card (Ω 0) : ℝ), ← div_div]
  simp only [div_eq_mul_inv, sum_mul]
  rfl

theorem avg_lower {A : Type} [Fintype A] [Nonempty A] (f g : A → ℝ)
    (c : ℝ) (h : ∀ x, f x - g x ≤ c) : avg f - avg g ≤ c := by
  have hh := (avg_mono h).trans_eq (avg_const c)
  simpa only [avg, sum_sub_distrib, sub_div] using hh

theorem product_mgf (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (f : (∀ i, Ω i) → ℝ) (c : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (h : Osc Ω f c) :
    avg (fun x => exp (t*f x)) ≤ exp (t*avg f + t^2*(∑ i, (c i)^2)/8) := by
  induction n with
  | zero =>
    let z : ∀ i, Ω i := fun i => Fin.elim0 i
    have e : f = fun _ => f z := funext fun y =>
      congrArg f (funext fun i => Fin.elim0 i : y = z)
    rw [e, avg_const, avg_const]
    simp
  | succ n ih =>
    let R := fun j : Fin n => Ω j.succ
    let g (a : Ω 0) (x : ∀ i, R i) := f (Fin.cons a x)
    let G (a : Ω 0) := avg (g a)
    let d : Fin n → ℝ := fun i => c i.succ
    have hc (a) : Osc R (g a) d := by
      intro i x y he
      apply h i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa [R] using he j (by simpa using hj)
    have hr (a b) : G a - G b ≤ c 0 := by
      apply avg_lower
      intro x
      apply h 0
      intro j hj
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ j => simp
    rw [avg_cons Ω (fun x => exp (t*f x)), avg_cons Ω f, Fin.sum_univ_succ]
    let u := t^2 * (∑ i, (d i)^2) / 8
    calc
      _ ≤ avg (fun a => exp (t*G a + u)) := avg_mono (fun a => ih R (g a) d (hc a))
      _ = avg (fun a => exp (t*G a)) * exp u := by
        simp only [avg, exp_add, ← sum_mul]
        ring
      _ ≤ exp (t*avg G + t^2*(c 0)^2/8) * exp u :=
        mul_le_mul_of_nonneg_right (one_step G ht hr) (exp_pos u).le
      _ = _ := by
        rw [← exp_add]
        change exp (t*avg G + t^2*(c 0)^2/8 + u) =
          exp (t*avg G + t^2*((c 0)^2 + ∑ i, (d i)^2)/8)
        unfold u
        congr 1
        ring

theorem mcdiarmid (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (f : (∀ i, Ω i) → ℝ) (c : Fin n → ℝ) (h : Osc Ω f c)
    {D t : ℝ} (hd : 0 < D) (hb : (∑ i, (c i)^2) ≤ D) (ht : 0 ≤ t) :
    chance (fun w => f w ≤ avg f - t) ≤ exp (-2*t^2 / D) := by
  let v := 4*t/D
  have hv : 0 ≤ v := by unfold v; positivity
  let g := fun x => - f x
  have hg : Osc Ω g c := by
    intro i x y hxy
    simp only [g,neg_sub_neg]
    exact h i y x (fun j hj => (hxy j hj).symm)
  have hneg : avg g = -avg f := by simp [avg, g, sum_neg_distrib, neg_div]
  apply le_of_mul_le_mul_left _ (exp_pos (v*(avg g+t)))
  calc
    _ ≤ avg (fun w => exp (v * g w)) := by
      unfold chance
      conv_lhs => arg 2; unfold avg
      rw [← mul_div_assoc, mul_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro w _
      split
      · rename_i hw
        rw [mul_one]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hv
        rw [hneg]
        unfold g
        change f w ≤ avg f - t at hw
        linarith
      · rw [mul_zero]; exact (exp_pos _).le
    _ ≤ _ := product_mgf Ω g c hv hg
    _ ≤ exp (v*avg g + v^2*D/8) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg v)]
    _ = _ := by
      rw [← exp_add]
      unfold v
      congr 1
      field_simp
      ring

theorem crossing_deviation (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (Z : (∀ i, Ω i) → ℝ) (c : Fin n → ℝ) (h : Osc Ω Z c)
    {N : ℝ} (hn : 0 < N) (hc : (∑ i, (c i)^2) ≤ 30*N)
    (he : N/1536 ≤ avg Z) :
    chance (fun w => Z w < N/3072) ≤ exp (-N/(15*3072^2)) := by
  have ht := mcdiarmid Ω Z c h (by positivity : 0 < 30*N) hc (by positivity : 0 ≤ N/3072)
  refine le_trans ?_ (le_trans ht ?_)
  · apply avg_mono
    intro x
    split <;> split <;> norm_num
    linarith
  · apply Real.exp_le_exp.mpr
    exact le_of_eq (by field_simp; ring)

end Bounded
end Indep
