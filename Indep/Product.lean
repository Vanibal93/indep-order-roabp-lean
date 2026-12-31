module
public import Indep.LocalMGF


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real (exp exp_pos exp_le_exp)
variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (o : Owners n L)
    (x : Sides G o) (π : Shuffles G o) (s : Tickets G o x → Bool)

abbrev Scores := ∀ v, Local.Pay (d G o v)

def Z (q : Scores G o) := ∑ v, Local.score (q v) (x v) (π v)

theorem product_mgf (q : Scores G o) (hq : ∀ v, Local.Valid (q v))
    {t : ℝ} (ht : 0 ≤ t) :
    avg (fun x => avg (fun π => exp (-t * Z G o x π q))) ≤
      exp (-t * (∑ v, Local.mean (q v)) + t^2*(30*((n*L:ℕ):ℝ))/8) := by
  have he (x : Sides G o) : avg (fun π => exp (-t * Z G o x π q)) =
      ∏ v, avg (fun p => exp (-t * Local.score (q v) (x v) p)) := by
    simp only [Z,mul_sum,Real.exp_sum]
    exact avg_prod (fun v p => exp (-t * Local.score (q v) (x v) p))
  simp only [he]
  rw [avg_prod (O := fun v => Bits (d G o v)) (fun v x =>
    avg (fun p => exp (-t * Local.score (q v) x p)))]
  calc
    _ ≤ ∏ v, exp (-t * Local.mean (q v) + t^2*(10*(d G o v:ℝ))/8) := by
      apply nnprod
      · intro v _
        apply div_nonneg _ (by positivity)
        apply sum_nonneg
        intro a _
        exact div_nonneg (sum_nonneg (fun _ _ => (exp_pos _).le)) (by positivity)
      · exact fun v _ => Local.local_mgf (hq v) ht
    _ = _ := by
      rw [← Real.exp_sum,sum_add_distrib,← mul_sum]
      have hs : ∑ v, (d G o v:ℝ) = 3 * ((n*L:ℕ):ℝ) := by exact_mod_cast total_d G o
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hs]
      congr 1
      ring

def crossProb (N : ℕ) := exp (-(N:ℝ)/(15*3072^2))

theorem shuffle_deviation (q : Scores G o) (hq : ∀ v, Local.Valid (q v))
    (he : ((n*L:ℕ):ℝ)/1536 ≤ ∑ v, Local.mean (q v)) :
    avg (fun x => avg (fun π => flag (Z G o x π q < ((n*L:ℕ):ℝ)/3072))) ≤
      crossProb (n*L) := by
  let t : ℝ := 4/(30*3072)
  have ht : 0 ≤ t := by unfold t; norm_num
  let N : ℝ := ↑(n*L)
  apply le_of_mul_le_mul_left _ (exp_pos (-t*(N/3072)))
  rw [← avg_mul]
  refine le_trans ?_ ((product_mgf G o q hq ht).trans ?_)
  · refine avg_mono (fun x => ?_)
    rw [← avg_mul]
    refine avg_mono (fun π => ?_)
    unfold flag
    split
    · rename_i hh
      rw [mul_one,exp_le_exp]
      exact mul_le_mul_of_nonpos_left hh.le (by linarith)
    · rw [mul_zero]; exact (exp_pos _).le
  · rw [crossProb, ← Real.exp_add, exp_le_exp]
    unfold t N
    linarith

theorem pair_sum {k L : ℕ} (q : Local.Pay k) (hq : Local.Valid q) (A : Finset (Fin k))
    {J : Type} [DecidableEq J] (block : Fin k → J)
    (light : ∀ i ∈ A, 16*(A.filter (fun j => block j = block i)).card < L)
    (pay : ∀ i ∈ A, ∀ j ∈ A, block j ≠ block i → q i j = 1) :
    ((if L ≤ 8*A.card then A.card else 0 : ℕ):ℝ)*L ≤
      16 * ∑ i, ∑ j, q i j := by
  have nn (i : Fin k) : 0 ≤ ∑ j, q i j := sum_nonneg fun _ _ => (hq.bounds _ _).1
  split
  · rename_i ha
    calc
      _ = ∑ _i ∈ A, (L:ℝ) := by simp
      _ ≤ ∑ i ∈ A, 16 * ∑ j, q i j := by
        refine sum_le_sum fun i hi => ?_
        let S := A.filter (fun j => block j ≠ block i)
        have hp : (L:ℝ) ≤ 16 * S.card := by exact_mod_cast partner_count A block i ha (light i hi)
        have hc : (S.card:ℝ) = ∑ j ∈ S, q i j := by
          calc
            _ = ∑ _j ∈ S, (1:ℝ) := by simp
            _ = _ := sum_congr rfl (fun j hj =>
              (pay i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2).symm)
        rw [hc] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun _ _ _ => (hq.bounds _ _).1)) (by norm_num))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)) (by norm_num)
  · rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => nn i))

theorem vertex_credit {k L : ℕ} (q : Local.Pay k) (hq : Local.Valid q) (A : Finset (Fin k))
    {J : Type} [DecidableEq J] (block : Fin k → J) (hl : 0 < L) (hd : k ≤ 2*L)
    (light : ∀ i ∈ A, 16*(A.filter (fun j => block j = block i)).card < L)
    (pay : ∀ i ∈ A, ∀ j ∈ A, block j ≠ block i → q i j = 1) :
    ((if L ≤ 8*A.card then A.card else 0 : ℕ):ℝ) ≤ 128 * Local.mean q := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < L)
  linarith [pair_sum q hq A block light pay,Local.mean_lower hq hd]

end B
end Indep

