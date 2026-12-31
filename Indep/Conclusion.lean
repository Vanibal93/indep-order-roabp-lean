module
public import Indep.Endgame
public import Indep.Graph
public import Indep.Sign

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
variable {r s t m : ℕ}

/-- Post-restriction bound for a jointly linear certificate. The two correction
families are arbitrary functions on the restricted cube. -/
theorem certificate_bound (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (A : I → Term (Axes r s t) (Axes r s t) (r+s+t) m)
    (c : I → Fin 3) (R Q : Axes r s t → Axes r s t → J → F)
    (B u : Axes r s t → Axes r s t → U → F)
    (legal : ∀ x y j, LegalTriple x y (Q x y j))
    (align : ∀ i x y, eqBit ((A i).u x) ((A i).v y) = primary x y (c i))
    (identity : ∀ x y, 1 =
      (∑ i, (A i).program.eval ((A i).input x y) * primary x y (c i)) +
      (∑ j, R x y j * Q x y j) + (∑ v, B x y v * ((u x y v)^2 - u x y v)))
    (good : ∀ i, Enough (A i).width m (A i).imbalance) :
    2^(2*m) ≤ Fintype.card I := by
  refine rank_endgame hr hs ht A ?_ good
  intro x y
  simpa only [Term.value,align] using
    mask_certificate x y c (fun i => (A i).program.eval ((A i).input x y))
      (R x y) (Q x y) (B x y) (u x y) (legal x y) (identity x y)

open Real

theorem select_restriction {Ω : Type} [Fintype Ω] [Nonempty Ω] (n L m : ℕ) (c : ℝ)
    (bad : Ω → Prop) (fail : I → Ω → Prop)
    (mass : chance bad ≤ 6 * n * exp (-(L:ℝ)/100))
    (each : ∀ i, chance (fail i) ≤ exp (-c*m))
    (small : 6 * n * exp (-(L:ℝ)/100) + Fintype.card I * exp (-c*m) < 1) :
    ∃ w, ¬ bad w ∧ ∀ i, ¬ fail i w := by
  by_contra! ha
  let event : Option I → Ω → Prop := fun i => i.elim bad fail
  have h := chance_union event (fun _ => True) (by
    intro x _
    by_cases hx : bad x
    · exact ⟨none,hx⟩
    obtain ⟨i,hi⟩ := ha x hx
    exact ⟨some i,hi⟩)
  have he := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  rw [Fintype.sum_option] at h
  change chance (fun _ : Ω => True) ≤ chance bad + ∑ i, chance (fail i) at h
  have h1 : chance (fun _ : Ω => True) = 1 := by
    simpa only [chance,↓reduceIte] using (avg_const (Ω := Ω) 1)
  exact (not_le.mpr small) (h1 ▸ h.trans (add_le_add mass he))

def u₀ (W : ℕ) : ℝ := log (2*(W:ℝ)) / log 2
def C₀ : ℕ := ⌈16 / rho^2⌉₊
def blockSize (W : ℕ) : ℕ := ⌈(C₀:ℝ) * u₀ W ^ 2⌉₊
def blockCount (N W : ℕ) : ℕ := N / blockSize W

theorem scale {W : ℕ} (h : 1 ≤ W) :
    2 * u₀ W + 2 ≤ rho * √(blockSize W : ℝ) := by
  have hp := rho_pos
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hw : (1:ℝ) ≤ W := by exact_mod_cast h
  have hl : 1 ≤ u₀ W :=
    (le_div_iff₀ hlog).mpr (by rw [one_mul]; exact log_le_log (by norm_num) (by linarith))
  have hC : 16 ≤ (C₀:ℝ)*rho^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hb : (C₀:ℝ) * u₀ W ^ 2 ≤ (blockSize W:ℝ) := Nat.le_ceil _
  have hs : (4*u₀ W)^2 ≤ (rho * √(blockSize W:ℝ))^2 := by
    rw [mul_pow rho, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (u₀ W)),
      mul_le_mul_of_nonneg_left hb (sq_nonneg rho)]
  have hh : 4*u₀ W ≤ rho * √(blockSize W:ℝ) :=
    le_of_sq_le_sq hs (by positivity)
  linarith

theorem enough_of_imbalance {w W T : ℕ} (hw : 0 < w) (hW : w ≤ W)
    (h : rho * m * √(blockSize W:ℝ) ≤ T) : Enough w m T := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hW' : (w:ℝ) ≤ W := by exact_mod_cast hW
  have hpos : 0 < log 2 := log_pos (by norm_num)
  have hl := log_le_log hw' hW'
  have hs := mul_le_mul_of_nonneg_left (scale (le_trans hw hW)) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hh : (2 * u₀ W + 2) * m ≤ (T : ℝ) := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hh hpos.le
  unfold u₀ at hp
  rw [log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le hw' hW'))] at hp
  field_simp at hp
  suffices hreal : ((2:ℝ)^(2*m) * (w:ℝ)^m)^2 ≤ 2^T by
    unfold Enough
    exact_mod_cast hreal
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end Indep
