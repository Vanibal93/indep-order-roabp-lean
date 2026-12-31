module
public import Indep.McDiarmid
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Fisher
open Equiv
abbrev Draw : (n : ℕ) → Fin n → Type
  | 0 => Fin.elim0
  | n+1 => Fin.cases (Fin (n+1)) (Draw n)

/-- Successively choose one position in the remaining suffix. A bijection
proves uniformity without independent random positions in the output. -/
def shuffle : (n : ℕ) → ((i : Fin n) → Draw n i) ≃ Equiv.Perm (Fin n)
  | 0 => Equiv.ofUnique _ _
  | n+1 => (Fin.consEquiv (Draw (n+1))).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin (n+1))) (shuffle n)).trans Equiv.Perm.decomposeFin.symm)

variable {n : ℕ}
theorem head_value (x : ∀ i, Draw (n+1) i) : shuffle (n+1) x 0 = x 0 := by
  exact Equiv.Perm.decomposeFin_symm_apply_zero (x 0) (shuffle n (fun i => x i.succ))

theorem tail_value (x : ∀ i, Draw (n+1) i) (j : Fin n) :
    shuffle (n+1) x j.succ =
      Equiv.swap (0 : Fin (n+1)) (x 0) (shuffle n (fun i => x i.succ) j).succ := by
  exact Equiv.Perm.decomposeFin_symm_apply_succ _ _ _

theorem swap_sensitivity (i : Fin n) (x y : ∀ i, Draw n i)
    (h : ∀ j, j ≠ i → x j = y j) :
    ∃ u v w : Fin n, ∀ j, j ≠ u → j ≠ v → j ≠ w → shuffle n x j = shuffle n y j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have he : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) :=
        funext (fun i => h _ (Fin.succ_ne_zero i))
      let rest : Equiv.Perm (Fin (n+1)) :=
        Equiv.Perm.decomposeFin.symm (0,shuffle n (fun i => x i.succ))
      refine ⟨0,rest.symm (x 0),rest.symm (y 0),?_⟩
      intro j hj hu hv
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ j =>
        have eq : rest j.succ = (shuffle n (fun i => x i.succ) j).succ := by
          simp [rest,Equiv.Perm.decomposeFin_symm_apply_succ]
        erw [Ne,Equiv.eq_symm_apply, eq] at hu hv
        erw [tail_value, tail_value, ← he, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hu,
          swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hv]
    | succ i =>
      have hz := h 0 (Fin.succ_ne_zero i).symm
      obtain ⟨u,v,w,hs⟩ := ih i (fun j => x j.succ) (fun j => y j.succ)
        (fun j hj => h j.succ (by simpa using hj))
      refine ⟨u.succ,v.succ,w.succ,?_⟩
      intro j hu hv hw
      cases j using Fin.cases with
      | zero => rw [head_value, head_value,hz]
      | succ j =>
        rw [tail_value,tail_value,hz,hs j (by simpa using hu)
          (by simpa using hv) (by simpa using hw)]

/-- Slot j has a unique pair label. Scores of inactive slots are zero.
The locality hypothesis says only the two slots of a pair affect its score. -/
theorem score_change {J : Type} [Fintype J] (label : Fin n → J)
    (score : Equiv.Perm (Fin n) → J → ℝ)
    (range : ∀ p j, 0 ≤ score p j ∧ score p j ≤ 1)
    (locality : ∀ p q j, (∀ i, label i = j → p i = q i) → score p j = score q j)
    (i : Fin n) (x y : ∀ i, Draw n i) (h : ∀ j, j ≠ i → x j = y j) :
    (∑ j, score (shuffle n x) j) - (∑ j, score (shuffle n y) j) ≤ 3 := by
  obtain ⟨u,v,w,hh⟩ := swap_sensitivity i x y h
  let S : Finset J := {label u,label v,label w}
  have h1 (j : J) : score (shuffle n x) j - score (shuffle n y) j ≤
      if j ∈ S then 1 else 0 := by
    split
    · linarith [(range (shuffle n x) j).2,(range (shuffle n y) j).1]
    · rename_i hj
      have e (k) (hk : label k = j) : shuffle n x k = shuffle n y k := by
        apply hh <;> intro he <;> subst k <;> subst j <;> simp [S] at hj
      rw [locality _ _ j e, sub_self]
  rw [← sum_sub_distrib]
  apply le_trans (sum_le_sum (s := univ) (fun j _ => h1 j))
  rw [sum_boole]
  have hcard : S.card ≤ 3 := by
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    simp
  have ff : univ.filter (fun j => j ∈ S) = S := by ext; simp
  rw [ff]
  exact_mod_cast hcard

theorem count_sensitivity (d a b : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (h : a ≤ b+1) (h' : b ≤ a+1) :
    (∑ i ∈ Finset.range (min a (d-a)), f i) -
    (∑ i ∈ Finset.range (min b (d-b)), f i) ≤ 1 := by
  have H : min a (d-a) = min b (d-b) + 1 ∨ min a (d-a) = min b (d-b) ∨
      min b (d-b) = min a (d-a) + 1 := by omega
  rcases H with h1|h1|h1
  · rw [h1,sum_range_succ]; linarith [(hf (min b (d-b))).2]
  · rw [h1,sub_self]; norm_num
  · rw [h1,sum_range_succ]; linarith [(hf (min a (d-a))).1]

theorem square_budget (N : ℕ) (coin : Fin n → Prop)
    (h1 : (univ.filter coin).card ≤ 3*N)
    (h3 : (univ.filter (fun i => ¬coin i)).card ≤ 3*N) :
    (∑ i, (if coin i then (1:ℝ) else 3)^2) ≤ 30*N := by
  rw [← sum_filter_add_sum_filter_not univ coin]
  have ht : (∑ i ∈ univ.filter coin, (if coin i then (1:ℝ) else 3)^2) =
      (univ.filter coin).card := by
    rw [← mul_one (((univ.filter coin).card:ℝ)), ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
  have hnt : (∑ i ∈ univ.filter (fun i => ¬coin i), (if coin i then (1:ℝ) else 3)^2) =
      (univ.filter (fun i => ¬coin i)).card * (9:ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]; norm_num
  rw [ht,hnt]
  have t1 : ((univ.filter coin).card:ℝ) ≤ 3*N := by exact_mod_cast h1
  have t3 : ((univ.filter (fun i => ¬coin i)).card:ℝ) ≤ 3*N := by exact_mod_cast h3
  linarith

end Fisher
end Indep
