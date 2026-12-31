module
public import Indep.Mass


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real (exp)
variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (o : Owners n L)
    (x : Sides G o) (π : Shuffles G o) (s : Tickets G o x → Bool)

variable {b m : ℕ}
def failure {A : ABP n L} {i : Fin 3} (D : CutOrder A (i+1) b m) :=
  (imbalance G o x π s D : ℝ) < rho * m * Real.sqrt (b:ℝ)
def TailBound (b m : ℕ) := ∀ (A : ABP n L) (i : Fin 3) (D : CutOrder A (i+1) b m),
  joint G (fun o x π s => flag (failure G o x π s D)) ≤ 2 * exp (-rate * m)

theorem select {I : Type} [Fintype I]
    (bad : I → (o : Owners n L) → (x : Sides G o) → Shuffles G o → (Tickets G o x → Bool) → Prop)
    (tails : ∀ i, joint G (fun o x π s => flag (bad i o x π s)) ≤ 2*exp (-rate*m))
    (small : 6 * n * exp (-(L:ℝ)/100) + 2*Fintype.card I*exp (-rate*m) < 1) :
    ∃ o x π s, ¬ missing G o x ∧ ∀ i, ¬ bad i o x π s := by
  by_contra! h
  have pt (o x π s) : (1:ℝ) ≤ flag (missing G o x) +
      ∑ i, flag (bad i o x π s) := by
    by_cases he : missing G o x
    · simpa only [flag,he,↓reduceIte,le_add_iff_nonneg_right] using
        (sum_nonneg (s := univ) (fun i _ => flag_nonneg (bad i o x π s)))
    obtain ⟨i,hi⟩ := h o x π s he
    apply le_add_of_nonneg_of_le (flag_nonneg _)
    simpa only [flag,hi,↓reduceIte] using single_le_sum (fun j _ => flag_nonneg (bad j o x π s))
      (mem_univ i)
  have hh := avg_mono (fun o => avg_mono (fun x => avg_mono (fun π => avg_mono (pt o x π))))
  simp only [avg_const,avg_add,avg_sum] at hh
  have hb := sum_le_sum (s := univ) (fun i _ => tails i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  unfold joint at hb
  linarith [joint_mass G]

include G in
theorem union_small (hN : threshold K ≤ n*L) {s : ℕ}
    (hs : (s:ℝ) < exp (rate*m)/4) :
    6 * n * exp (-(L:ℝ)/100) + 2*s*exp (-rate*m) < 1 := by
  have hh := mul_lt_mul_of_pos_right hs (Real.exp_pos (-rate*m))
  rw [div_mul_eq_mul_div,← Real.exp_add,show rate*m + -rate*m = 0 by ring,Real.exp_zero] at hh
  linarith [mass_small G hN]

theorem rank_conflict {s : ℕ} (hs : (s:ℝ) < exp (rate*m)/4) (hh : 2^(2*m) ≤ s) : False := by
  have h : exp (rate*m) ≤ ((2^(2*m):ℕ):ℝ) := by
    have he : ((2^(2*m):ℕ):ℝ) = exp ((2*(m:ℝ)) * Real.log 2) := by
      rw [show 2*(m:ℝ) = ↑(2*m:ℕ) by push_cast; rfl,Real.exp_natCast_mul,
        Real.exp_log (by norm_num)]
      push_cast
      rfl
    rw [he, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right rate_small (Nat.cast_nonneg m : (0:ℝ) ≤ m),
      mul_le_mul_of_nonneg_right log_lower (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have h' : exp (rate*m) ≤ (s:ℝ) := h.trans (by exact_mod_cast hh)
  linarith [Real.exp_pos (rate*m)]

theorem cost_from_tails (C : Certificate G) (hN : threshold K ≤ n*L)
    (ht : TailBound G (blockSize C.W) (blockCount (n*L) C.W)) :
    exp (rate * blockCount (n*L) C.W)/4 ≤ (C.s:ℝ) := by
  by_contra! hs
  let b := blockSize C.W
  let m := blockCount (n*L) C.W
  have hb : 0 < b := block_pos C.W_pos
  let D (i : C.Idx) := cut (C.term i) (i.1+1) hb
  obtain ⟨o,x,π,s,hx,hg⟩ := select G
    (fun j o x π s => failure G o x π s (D j))
    (fun i => ht (C.term i) i.1 (D i))
    (by rw [C.count]; exact union_small G hN hs)
  let R := restrictCert G o x π s C hb
  have hp (i) : 0 < length G o x i := Nat.pos_of_ne_zero (fun e => hx ⟨i,e⟩)
  have hl (i : C.Idx) : Enough (R.A i).width m (R.A i).imbalance :=
    enough_of_imbalance (m := m) (C.term i).positive (C.width_le i) (le_of_not_gt (hg i))
  have h := certificate_bound (hp 0) (hp 1) (hp 2) R.A R.c R.R R.Q R.B R.u
    R.legal R.align R.identity hl
  exact rank_conflict hs (h.trans_eq C.count)

theorem conditional_main {CL : ℝ} (hC : 0 ≤ CL) (hL : (L:ℝ) ≤ CL * log₂ ↑(n*L))
    (hN : threshold K ≤ n*L) (C : Certificate G)
    (tails : (C.W:ℝ) < power (root ↑(n*L)) →
      TailBound G (blockSize C.W) (blockCount (n*L) C.W)) :
    power (exponent CL * root (varCount (n*L) L / log₂ (varCount (n*L) L))) ≤ (C.paperCost:ℝ) :=
  payoff (large hN).1 (large hN).2.2 G.degree hL hC C.W_pos C.s
    (fun h => cost_from_tails G C hN (tails h))

end B
end Indep

