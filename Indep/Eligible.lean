module
public import Indep.Graph

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Graph
variable {n L m b : ℕ} {K : ℝ} (G : Cycle n L K) (i : Fin 3)

def both (B : Finset (Fin (n*L))) : Finset (Fin (n*L)) :=
  let g := G.link i
  univ.filter fun e => g.left e ∈ heavy B g.left ∧ g.right e ∈ heavy B g.right

def eligible (B : Fin m → Finset (Fin (n*L))) (tail : Finset (Fin (n*L))) :=
  (univ : Finset (Fin (n*L))) \ (tail ∪ univ.biUnion (fun j => both G i (B j)))

theorem ninety (B : Fin m → Finset (Fin (n*L))) (tail : Finset (Fin (n*L)))
    (size : ∀ j, (B j).card = b) (mass : m*b ≤ n*L) (small : 20*tail.card ≤ n*L)
    (mix : 256*(b:ℝ)/((n:ℝ)*L) + 16*K/Real.sqrt (L:ℝ) ≤ 1/20) :
    9*(n*L) ≤ 10*(eligible G i B tail).card := by
  have h (j : Fin m) : 20*(both G i (B j)).card ≤ b := by
    have hh : ((both G i (B j)).card:ℝ) ≤
        (B j).card * (256*((B j).card:ℝ)/((n:ℝ)*L) + 16*K/Real.sqrt (L:ℝ)) :=
      heavy_mixing G i (B j)
    rw [size] at hh
    have hf := hh.trans (mul_le_mul_of_nonneg_left mix (Nat.cast_nonneg b))
    have : 20*((both G i (B j)).card:ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hs := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  let bad := univ.biUnion (fun j => both G i (B j))
  have hb : bad.card ≤ ∑ j, (both G i (B j)).card := card_biUnion_le
  have hu := card_union_le tail bad
  change 9*(n*L) ≤ 10*(univ \ (tail ∪ bad)).card
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

def lightAt (B : Finset (Fin (n*L))) (e : Fin (n*L)) (owner : Bool) : Prop :=
  if owner then (G.link i).right e ∉ heavy B (G.link i).right
  else (G.link i).left e ∉ heavy B (G.link i).left

theorem eligible_trial (B : Fin m → Finset (Fin (n*L))) (tail : Finset (Fin (n*L)))
    (e : ↥(eligible G i B tail)) (j : Fin m) :
    1/2 ≤ chance (lightAt G i (B j) e.val) := by
  have hn : e.val ∉ both G i (B j) := by
    intro ha
    exact (mem_sdiff.mp e.property).2 (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ j,ha⟩))
  simp only [both,mem_filter,mem_univ,true_and] at hn
  simp only [chance,avg,Fintype.sum_bool,Fintype.card_bool,lightAt,↓reduceIte,Bool.false_eq_true]
  split <;> split <;> norm_num
  tauto

theorem owner_light (B : Fin m → Finset (Fin (n*L))) (tail : Finset (Fin (n*L)))
    (size : ∀ j, (B j).card = b) (mass : m*b ≤ n*L) (small : 20*tail.card ≤ n*L)
    (mix : 256*(b:ℝ)/((n:ℝ)*L) + 16*K/Real.sqrt (L:ℝ) ≤ 1/20)
    (block : ↥(eligible G i B tail) → Fin m) :
    chance (fun w : ↥(eligible G i B tail) → Bool =>
      (∑ e, flag (lightAt G i (B (block e)) e.val (w e))) < ((n*L:ℕ):ℝ)/3) ≤
        Real.exp (-((n*L:ℕ):ℝ)/80) := by
  exact light_owner_tail (fun e => lightAt G i (B (block e)) e.val)
    (n*L) (by rw [Fintype.card_coe]; exact ninety G i B tail size mass small mix)
    (fun e => eligible_trial G i B tail e (block e))

end Graph
end Indep
