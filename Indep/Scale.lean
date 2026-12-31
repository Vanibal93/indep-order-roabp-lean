module
public import Indep.System

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real
def root (x : ℝ) := x ^ (1/3 : ℝ)
def rate : ℝ := eta / 96
def factor : ℝ := 8 * ((C₀ : ℝ)+1)
def log₂ (x : ℝ) := log x / log 2
def power (x : ℝ) := (2:ℝ) ^ x
def exponent (CL : ℝ) := rate / (2 * factor * (6*CL + 9))

theorem cube_root {x : ℝ} (h : 0 ≤ x) : (root x)^3 = x := by
  rw [root, ← Real.rpow_mul_natCast h]
  norm_num

theorem root_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg h _
theorem root_mono {x y : ℝ} (h : 0 ≤ x) (e : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow h e (by norm_num)
theorem root_cube {x : ℝ} (h : 0 ≤ x) : root (x^3) = x := by
  rw [root, ← Real.rpow_natCast_mul h]; norm_num
theorem rate_pos : 0 < rate := by norm_num [rate,eta]
theorem factor_pos : 0 < factor := by unfold factor; positivity
theorem rate_small : rate ≤ 1 := by norm_num [rate,eta]
theorem exponent_pos {CL : ℝ} (h : 0 ≤ CL) : 0 < exponent CL := by
  have := rate_pos
  have := factor_pos
  unfold exponent
  positivity

theorem rho_bound : rho ≤ 1/24 := by
  have hη : 0 < eta := by norm_num [eta]
  have h : √(eta/2) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num [eta]⟩
  unfold rho
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ eta / 24)).trans (by norm_num [eta])

theorem C₀_bound : 9216 ≤ C₀ := by
  have hp := rho_pos
  have h : (9216:ℝ) ≤ (C₀:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [rho_bound]
  exact_mod_cast h

theorem block_lower {W : ℕ} (hw : 1 ≤ W) : C₀ ≤ blockSize W := by
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  have h1 : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hl : 1 ≤ u₀ W :=
    (le_div_iff₀ hlog).mpr (by rw [one_mul]; exact log_le_log (by norm_num) (by linarith))
  have h : (C₀:ℝ) ≤ (blockSize W:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  exact_mod_cast h

theorem block_pos {W : ℕ} (hw : 1 ≤ W) : 0 < blockSize W :=
  lt_of_lt_of_le (by have := C₀_bound; omega) (block_lower hw)

theorem crosses_dominate {N W : ℕ} (hw : 1 ≤ W) :
    Real.exp (-(N:ℝ)/(15*3072^2)) ≤ exp (-rate * blockCount N W) := by
  have hh : 9216 * blockCount N W ≤ N :=
    (Nat.mul_le_mul_right _ (C₀_bound.trans (block_lower hw))).trans
      (Nat.mul_div_le N (blockSize W))
  have h : 9216 * (blockCount N W : ℝ) ≤ N := by exact_mod_cast hh
  rw [exp_le_exp]
  unfold rate eta
  linarith

theorem log_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h
  linarith

theorem log_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem block_upper {N W : ℕ} (hn : 1 ≤ root N) (hw : 1 ≤ W)
    (low : (W:ℝ) < power (root N)) :
    2 * (blockSize W:ℝ) ≤ factor * (root N)^2 := by
  have hp : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hw' : (0:ℝ) < W := by linarith
  have hl : 0 < log 2 := by linarith [log_lower]
  rw [power,Real.rpow_def_of_pos (by norm_num)] at low
  have ll := (log_lt_iff_lt_exp hw').mpr low
  have hu : u₀ W ≤ 2 * root N := by
    unfold u₀
    rw [div_le_iff₀ hl,log_mul (by norm_num) hw'.ne']
    nlinarith
  have hnu : 0 ≤ u₀ W :=
    div_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ 2*W)) hl.le
  have hc : (blockSize W:ℝ) < (C₀:ℝ) * u₀ W ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  unfold factor
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnu hu 2) (Nat.cast_nonneg C₀ : (0:ℝ) ≤ C₀)]

theorem blocks_large {N W : ℕ} (hn : 5120 * factor ≤ root N) (hw : 1 ≤ W)
    (low : (W:ℝ) < power (root N)) :
    10240 * (blockSize W:ℝ) ≤ N ∧ root N ≤ factor * blockCount N W := by
  have h1 : 1 ≤ root N := by unfold factor at hn; linarith [Nat.cast_nonneg (α := ℝ) C₀]
  have hp : 0 < root N := by linarith
  have h := block_upper h1 hw low
  have hc := cube_root (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hb : 10240 * (blockSize W:ℝ) ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (root N))]
  refine ⟨hb,?_⟩
  have hh : (N:ℝ) < (blockCount N W:ℝ)*blockSize W + blockSize W := by
    exact_mod_cast Nat.lt_div_mul_add (a := N) (block_pos hw)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < root N ^ 2)
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (blockCount N W) :
    (0:ℝ) ≤ blockCount N W)]

end B
end Indep

