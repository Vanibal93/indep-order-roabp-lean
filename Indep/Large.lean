module
public import Indep.Scale


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real
def threshold (K : ℝ) : ℕ :=
  ⌈max 13 (max (exp ((640*K)^2)) ((10000000*factor)^3))⌉₊

theorem large {K : ℝ} {N : ℕ} (h : threshold K ≤ N) :
    (13:ℝ) ≤ N ∧ (640*K)^2 ≤ log N ∧ 10000000 * factor ≤ root N := by
  have hh : max 13 (max (exp ((640*K)^2)) ((10000000*factor)^3)) ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h)
  rw [max_le_iff,max_le_iff] at hh
  have hf := factor_pos
  exact ⟨hh.1,(le_log_iff_exp_le (by linarith [hh.1] : (0:ℝ)<N)).mpr hh.2.1,
    (root_cube (by positivity : 0 ≤ 10000000*factor)).symm.le.trans
      (root_mono (by positivity) hh.2.2)⟩

variable {n L W : ℕ} {K CL : ℝ}
theorem mixing_ready (G : Cycle n L K) (h : threshold K ≤ n*L)
    (hw : 1 ≤ W) (low : (W:ℝ) < power (root ↑(n*L))) :
    20*blockSize W ≤ n*L ∧
    256*(blockSize W:ℝ)/((n:ℝ)*L) + 16*K/√(L:ℝ) ≤ 1/20 := by
  obtain ⟨hN,hk,hr⟩ := large h
  have hb := (blocks_large (by have := factor_pos; linarith : 5120 * factor ≤ root ↑(n*L)) hw low).1
  have hl := G.large
  rw [Nat.cast_mul] at hk hb hN
  have hp : (0:ℝ) < L := by exact_mod_cast G.degree
  have hk' : 640*K ≤ √(L:ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_sqrt hp.le]
    nlinarith [sq_nonneg (640*K)]
  have h1 : 256*(blockSize W:ℝ)/((n:ℝ)*L) ≤ 1/40 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h2 : 16*K/√(L:ℝ) ≤ 1/40 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · have : 20*(blockSize W:ℝ) ≤ (n:ℝ)*L := by linarith
    exact_mod_cast this
  · linarith

theorem mass_small (G : Cycle n L K) (h : threshold K ≤ n*L) :
    6 * n * exp (-(L:ℝ)/100) < 1/2 := by
  have hN := (large h).1
  rw [Nat.cast_mul] at hN
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast G.degree
  have hp : 0 < (n:ℝ)*L := by linarith
  have he : exp (-(L:ℝ)/100) ≤ (((n:ℝ)*L)^2)⁻¹ := by
    rw [← exp_log hp, ← exp_natCast_mul, ← exp_neg,exp_le_exp]
    push_cast
    linarith [G.large]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem dimension {N : ℕ} (hN : (13:ℝ) ≤ N) (hl : 1 ≤ L) (hu : (L:ℝ) ≤ CL * log₂ N)
    (hC : 0 ≤ CL) :
    root (varCount N L / log₂ (varCount N L)) ≤ (6*CL+9) * root N := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hm : (N:ℝ) ≤ varCount N L := by
    unfold varCount
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have h2 : 0 < log 2 := by linarith [log_lower]
  have hh : log₂ N ≤ log₂ (varCount N L) :=
    div_le_div_of_nonneg_right (log_le_log (by linarith) hm) h2.le
  have hp : 1 ≤ log₂ N :=
    (le_div_iff₀ h2).mpr (by rw [one_mul]; exact log_le_log (by norm_num) (by linarith))
  have hz : 0 < log₂ (varCount N L) := by linarith
  have hL := hu.trans (mul_le_mul_of_nonneg_left hh hC)
  have hnum : (varCount N L:ℝ)/log₂ (varCount N L) ≤ (6*CL + 9) * N := by
    apply (div_le_iff₀ hz).mpr
    have ha := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    have hb : (1:ℝ) ≤ N * log₂ (varCount N L) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    unfold varCount at *
    push_cast at *
    nlinarith
  have ht : 1 ≤ 6*CL+9 := by linarith
  have ht' : 6*CL+9 ≤ (6*CL+9)^3 := by
    simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)
  have hr := root_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hb := hnum.trans (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg N))
  have hx := root_mono (by positivity) hb
  rwa [← cube_root (Nat.cast_nonneg N : (0:ℝ) ≤ N), ← mul_pow, root_cube (by positivity)] at hx

theorem payoff_N {N : ℕ} (hr : 10000000*factor ≤ root N)
    (hw : 1 ≤ W) (s : ℕ) (choice :
      (W:ℝ) < power (root N) → exp (rate * blockCount N W)/4 ≤ (s:ℝ)) :
    power (rate * root N / (2*factor)) ≤ (max s W:ℕ) := by
  have hf := factor_pos
  have hn := root_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  rcases le_or_gt (power (root N)) (W:ℝ) with high|low
  · apply le_trans _ (high.trans (by exact_mod_cast le_max_right s W))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    rw [div_le_iff₀ (by positivity)]
    have : rate ≤ 2*factor := by unfold factor; linarith [rate_small,Nat.cast_nonneg (α := ℝ) C₀]
    nlinarith
  apply le_trans _ ((choice low).trans (by exact_mod_cast le_max_left s W))
  have hcount := (blocks_large (by have := factor_pos; linarith : 5120 * factor ≤ root N) hw low).2
  have hp := rate_pos
  have hm : (10000000:ℝ) ≤ blockCount N W := by
    apply le_of_mul_le_mul_left _ hf
    linarith
  have hlog : log 4 ≤ rate * blockCount N W / 2 := by
    have h4 : log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      push_cast
      linarith [log_upper]
    apply h4.trans
    unfold rate eta
    linarith
  have hloss : log 2 * (rate * root N / (2*factor)) ≤
      rate * blockCount N W / 2 := by
    have hr' : rate * root N / (2*factor) ≤ rate * blockCount N W / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hcount hp.le]
    have e := mul_le_mul_of_nonneg_left hr' (by linarith [log_lower] : 0 ≤ log 2)
    exact e.trans (mul_le_of_le_one_left (by positivity) log_upper)
  rw [power,Real.rpow_def_of_pos (by norm_num),le_div_iff₀ (by norm_num)]
  conv_lhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [← exp_add,exp_le_exp]
  linarith

theorem payoff {N : ℕ} (hN : (13:ℝ) ≤ N) (hr : 10000000*factor ≤ root N)
    (hl : 1 ≤ L) (hu : (L:ℝ) ≤ CL * log₂ N) (hC : 0 ≤ CL)
    (hw : 1 ≤ W) (s : ℕ) (choice :
      (W:ℝ) < power (root N) → exp (rate * blockCount N W)/4 ≤ (s:ℝ)) :
    power (exponent CL * root (varCount N L / log₂ (varCount N L))) ≤ (max s W:ℕ) := by
  have hf := factor_pos
  have he := exponent_pos hC
  have hh := mul_le_mul_of_nonneg_left (dimension hN hl hu hC) he.le
  have eq : exponent CL * ((6*CL+9)*root N) = rate * root N / (2*factor) := by
    unfold exponent
    field_simp
  rw [eq] at hh
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hh).trans
    (payoff_N hr hw s choice)

end B
end Indep

