module
public import Indep.Offset
public import Indep.Combine


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real (exp)
variable {n L W : ℕ} {K CL : ℝ} (G : Cycle n L K)

theorem block_budget {N W : ℕ} (hw : 1 ≤ W) :
    C₀ * blockCount N W ≤ N ∧ blockCount N W ≤ N / C₀ := by
  have h : C₀ * blockCount N W ≤ N :=
    (Nat.mul_le_mul_right _ (block_lower hw)).trans (Nat.mul_div_le N (blockSize W))
  have hp : 0 < C₀ := by have := C₀_bound; omega
  exact ⟨h, (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm ..).le.trans h)⟩

theorem strict_dominance {N W : ℕ} (hn : 0 < N) (hw : 1 ≤ W) :
    exp (-(N:ℝ)/(15*3072^2)) < exp (-eta * (blockCount N W:ℝ) / 96) := by
  have hh : 9216 * blockCount N W ≤ N :=
    (Nat.mul_le_mul_right _ C₀_bound).trans (block_budget hw).1
  have h : 9216 * (blockCount N W : ℝ) ≤ N := by exact_mod_cast hh
  rw [Real.exp_lt_exp]
  unfold eta
  linarith [(Nat.cast_pos.mpr hn : (0:ℝ) < N)]

theorem unconditional (hN : threshold K ≤ n*L) (hw : 1 ≤ W)
    (low : (W:ℝ) < power (root ↑(n*L))) (A : ABP n L) (i : Fin 3)
    (D : CutOrder A (i+1) (blockSize W) (blockCount (n*L) W)) :
    joint G (fun o x π s => flag (failure G o x π s D)) ≤
      crossProb (n*L) + signProb (blockCount (n*L) W) := by
  have hb := block_pos hw
  have mass : blockCount (n*L) W * blockSize W ≤ n*L := Nat.div_mul_le_self _ _
  obtain ⟨sm,mix⟩ := mixing_ready G hN hw low
  exact integrate D G hb mass sm mix fun o x π => orientation_bound D G o x π hb mass

theorem unconditional_per_order_tail (hN : threshold K ≤ n*L) (hw : 1 ≤ W)
    (low : (W:ℝ) < power (root ↑(n*L))) (A : ABP n L) (i : Fin 3) :
    let N := n*L
    let m := blockCount N W
    let D := cut A (i+1) (block_pos hw)
    joint G (fun o x π s => flag ((imbalance G o x π s D : ℝ) < 2*m*u₀ W + 2*m)) ≤
      exp (-(N:ℝ)/(15*3072^2)) + exp (-eta*m/96) ∧
    exp (-(N:ℝ)/(15*3072^2)) + exp (-eta*m/96) ≤ 2 * exp (-eta*m/96) := by
  intro N m D
  have hr : -eta*(m:ℝ)/96 = -rate*m := by unfold rate; ring
  rw [hr]
  constructor
  · apply le_trans _ (unconditional G hN hw low A i D)
    unfold joint
    refine avg_mono (fun o => avg_mono (fun x => avg_mono (fun π => avg_mono (fun s => ?_))))
    unfold flag failure
    have hs : 2*m*u₀ W + 2*m ≤ rho*m*Real.sqrt (blockSize W:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (scale hw) (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    change (if (imbalance G o x π s D:ℝ) < 2*m*u₀ W + 2*m then (1:ℝ) else 0) ≤
      if (imbalance G o x π s D:ℝ) < rho*m*Real.sqrt (blockSize W:ℝ) then (1:ℝ) else 0
    split <;> split <;> norm_num
    linarith
  · exact (add_le_add_left (crosses_dominate (N := N) hw) _).trans_eq (two_mul _).symm

theorem all_orders (hN : threshold K ≤ n*L) (hw : 1 ≤ W)
    (low : (W:ℝ) < power (root ↑(n*L))) :
    TailBound G (blockSize W) (blockCount (n*L) W) := by
  intro A i D
  refine (unconditional G hN hw low A i D).trans ?_
  unfold signProb crossProb
  linarith [crosses_dominate (N := n*L) hw]

theorem bound_in_N (hN : threshold K ≤ n*L) (C : Certificate G) :
    (2:ℝ) ^ (rate * (↑(n*L):ℝ) ^ (1/3:ℝ) / (2*factor)) ≤ (max C.s C.W:ℕ) :=
  payoff_N (large hN).2.2 C.W_pos C.s
    (fun h => cost_from_tails G C hN (all_orders G hN C.W_pos h))

theorem paper_bound (hC : 0 ≤ CL) (hL : (L:ℝ) ≤ CL * log₂ ↑(n*L))
    (hN : threshold K ≤ n*L) (C : Certificate G) :
    power (exponent CL * root (varCount (n*L) L / log₂ (varCount (n*L) L))) ≤ (C.paperCost:ℝ) :=
  conditional_main G hC hL hN C (all_orders G hN C.W_pos)

/-- The explicit exponent applies both to the max measure and to the
sum of widths. The graph interface uses the mixing inequality directly. -/
theorem main_indep_order_roabp_ips_f2 (hC : 0 ≤ CL)
    (hL : (L:ℝ) ≤ CL * log₂ ↑(n*L)) (hN : threshold K ≤ n*L) (C : Certificate G) :
    let M := 6*(n*L)*L+9
    0 < exponent CL ∧ Fintype.card (Var n L) = M ∧
      (2:ℝ) ^ (exponent CL * ((M:ℝ) / log₂ M) ^ (1/3:ℝ)) ≤ (max C.s C.W:ℕ) ∧
      (2:ℝ) ^ (exponent CL * ((M:ℝ) / log₂ M) ^ (1/3:ℝ)) ≤ (C.W_tot:ℝ) := by
  have h := paper_bound G hC hL hN C
  exact ⟨exponent_pos hC, variable_count G.degree, h, h.trans (Nat.cast_le.mpr C.cost_le)⟩

end B
end Indep

