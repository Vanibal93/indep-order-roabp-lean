module
public import Indep.Slots
public import Indep.Shuffle


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

namespace Local
open Fisher Real
variable {k : ℕ} {q : Pay k}

theorem bit_change (x y : Bits k) (i : Fin k) (h : ∀ j, j ≠ i → x j = y j) (b : Bool) :
    numBits x b ≤ numBits y b + 1 := by
  apply le_trans _ (card_insert_le i (univ.filter (fun j => y j = b)))
  apply card_le_card
  intro j hj
  by_cases hj' : j = i
  · exact mem_insert.mpr (.inl hj')
  · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, (h j hj').symm.trans (mem_filter.mp hj).2⟩))

theorem slot_change (hq : Valid q) (x : Bits k)
    (i : Fin k) (a b : ∀ i, Draw k i) (h : ∀ j, j ≠ i → a j = b j) :
    score q x (shuffle k a) - score q x (shuffle k b) ≤ 3 := by
  by_cases hr : pairsAt x = 0
  · have ht : IsEmpty (Fin (pairsAt x)) := by rw [hr]; infer_instance
    simp [score]
  let label (j : Fin k) : Fin (pairsAt x) :=
    if h : j.val / 2 < pairsAt x then ⟨_,h⟩ else ⟨0,by omega⟩
  have hl (j : Fin (pairsAt x)) (c : Bool) : label (pos x j c) = j := by
    have he : (pos x j c).val / 2 = j.val := by
      cases c <;> simp only [pos,Bool.toNat_true,Bool.toNat_false] <;> omega
    unfold label
    rw [dite_eq_left (by rw [he]; exact j.isLt)]
    exact Fin.ext he
  let f (p : Equiv.Perm (Fin k)) (j : Fin (pairsAt x)) :=
    q (p (pos x j true)) (p (pos x j false))
  exact Fisher.score_change label f (fun p j => hq.bounds _ _) (fun p p' j he => by
    unfold f
    rw [he _ (hl j true),he _ (hl j false)]) i a b h

theorem draw_finite (k : ℕ) (i : Fin k) : Nonempty (Fintype (Draw k i)) ∧ Nonempty (Draw k i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      change Nonempty (Fintype (Fin (k+1))) ∧ Nonempty (Fin (k+1))
      exact ⟨⟨inferInstance⟩,inferInstance⟩
    | succ j => exact ih j

theorem neg_mgf {Ω : Fin k → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (f : (∀ i, Ω i) → ℝ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : Bounded.Osc Ω f (fun _ => c)) :
    avg (fun x => exp (-t * f x)) ≤ exp (-t * avg f + t^2*(k*c^2)/8) := by
  have hn : Bounded.Osc Ω (fun x => -f x) (fun _ => c) := by
    intro i a b he
    have hh := h i b a (fun j hj => (he j hj).symm)
    linarith
  have hm := Bounded.product_mgf Ω _ _ ht hn
  have he : avg (fun x => - f x) = - avg f := by simp [avg, ← neg_div]
  simpa only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,neg_mul,mul_neg] using hm

theorem shuffle_mgf (hq : Valid q) (x : Bits k) {t : ℝ} (ht : 0 ≤ t) :
    avg (fun p => exp (-t * score q x p)) ≤
      exp (-t * avg (score q x) + t^2*(k*3^2)/8) := by
  let : ∀ i, Fintype (Draw k i) := fun i => Classical.choice (draw_finite k i).1
  have : ∀ i, Nonempty (Draw k i) := fun i => (draw_finite k i).2
  rw [← avg_equiv (shuffle k) (fun p => exp _),← avg_equiv (shuffle k) (score q x)]
  exact neg_mgf (fun a => score q x (shuffle k a)) 3 ht (slot_change hq x)

theorem side_change (hq : Valid q) :
    Bounded.Osc (fun _ : Fin k => Bool) (fun x => avg (score q x)) (fun _ => 1) := by
  intro i x y h
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := common_mean hq
  change avg (score q x) - avg (score q y) ≤ 1
  rw [score_mean he x,score_mean he y]
  have ht : pairsAt x ≤ pairsAt y + 1 := by
    have h1 := bit_change x y i h true
    have h2 := bit_change x y i h false
    unfold pairsAt
    omega
  have hc : (pairsAt x:ℝ) ≤ pairsAt y + 1 := by exact_mod_cast ht
  nlinarith [mul_le_mul_of_nonneg_right hc hz]

theorem local_mgf (hq : Valid q) {t : ℝ} (ht : 0 ≤ t) :
    avg (fun x => avg (fun p => exp (-t * score q x p))) ≤
      exp (-t * mean q + t^2*(10*k)/8) := by
  have hh := neg_mgf (fun x => avg (score q x)) 1 ht (side_change hq)
  refine le_trans (avg_mono (fun x => shuffle_mgf hq x ht)) ?_
  simp only [add_comm (-t * _) (t^2 * _ / 8), Real.exp_add,avg_mul]
  apply le_trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add]
  apply le_of_eq
  unfold mean
  congr 1
  ring

end Local

end B
end Indep

