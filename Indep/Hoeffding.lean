module
public import Indep.Owner
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

open Real
namespace Bounded
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Finite Hoeffding lemma. Control the tilted variance by c²/4 and
integrate the derivative inequalities twice. -/
theorem one_step (f : Ω → ℝ) {c t : ℝ} (ht : 0 ≤ t) (h : ∀ u v, f u - f v ≤ c) :
    avg (fun w => exp (t*f w)) ≤ exp (t*avg f + t^2*c^2/8) := by
  let Z (x : ℝ) := ∑ i, exp (x*f i)
  let A (x : ℝ) := ∑ i, exp (x*f i)*f i
  let B (x : ℝ) := ∑ i, exp (x*f i)*f i*f i
  have zp (x) : 0 < Z x := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have dz (x) : HasDerivAt Z (A x) x := by
    apply HasDerivAt.fun_sum (A := fun i y => exp (y*f i))
    intro i _
    simpa using ((hasDerivAt_id' x).mul_const (f i)).exp
  have da (x) : HasDerivAt A (B x) x := by
    apply HasDerivAt.fun_sum (A := fun i y => exp (y*f i)*f i)
    intro i _
    simpa using (((hasDerivAt_id' x).mul_const (f i)).exp.mul_const (f i))
  obtain ⟨j,_,hj⟩ := exists_min_image univ f univ_nonempty
  have var (x : ℝ) : (B x * Z x - A x * A x) / Z x ^ 2 ≤ c^2/4 := by
    have hh := sum_le_sum (s := univ) (fun i _ =>
      show exp (x*f i)*f i*f i ≤
        (2*f j + c) * (exp (x*f i)*f i) - (f j * (f j+c)) * exp (x*f i) by
        have h1 := mul_nonneg (sub_nonneg.mpr (hj i (mem_univ i)))
          (show 0 ≤ f j + c - f i by linarith [h i j])
        nlinarith only [mul_nonneg (exp_pos (x*f i)).le h1])
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hh
    change B x ≤ (2*f j+c)*A x - f j*(f j+c)*Z x at hh
    rw [div_le_iff₀ (pow_pos (zp x) _)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (zp x).le,
      sq_nonneg (A x - (f j+c/2)*Z x)]
  have slope : Monotone (fun x => x*(c^2/4) - A x / Z x) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun x => 1*(c^2/4) - (B x * Z x - A x * A x) / Z x ^ 2)
    · exact fun x => ((hasDerivAt_id' x).mul_const _).fun_sub
        ((da x).div (dz x) (zp x).ne')
    · intro x
      change 0 ≤ 1*(c^2/4) - (B x * Z x - A x * A x) / Z x ^ 2
      rw [one_mul]; exact sub_nonneg.mpr (var x)
  have z0 : Z 0 = Fintype.card Ω := by simp [Z]
  have a0 : A 0 / Z 0 = avg f := by rw [z0]; simp [A,avg]
  let g (x : ℝ) := x*avg f + x^2*c^2/8 - log (Z x)
  have dg (x) : HasDerivAt g (avg f + x*c^2/4 - A x / Z x) x := by
    have he := (((hasDerivAt_id' x).mul_const (avg f)).fun_add
      ((((hasDerivAt_id' x).pow 2).mul_const (c^2)).div_const 8)).fun_sub
      ((dz x).log (zp x).ne')
    convert he using 1
    ring
  have mon : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (dg x).continuousAt.continuousWithinAt)
      (fun x _ => (dg x).hasDerivWithinAt) ?_
    intro x hx
    have h0 : 0 ≤ x := interior_subset hx
    have hy := slope h0
    dsimp only at hy
    rw [a0] at hy
    linarith
  have endpts := mon (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici 0 from ht) ht
  have hcard : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  change Z t / Fintype.card Ω ≤ _
  rw [← Real.log_le_iff_le_exp (div_pos (zp t) hcard), Real.log_div (zp t).ne' hcard.ne']
  unfold g at endpts
  rw [z0] at endpts
  linarith

end Bounded
end Indep
