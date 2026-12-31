module
public import Indep.Imbalance


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

namespace Offset
variable {m : ℕ} {E P : Type} [Fintype E] [Fintype P] (a b : E → Fin m) (u : E ↪ P)
    (c : Fin m → Bool) (S : Finset (Fin m))

def remaining := {p : P // p ∉ Set.range ((Cut.index a b c S).trans u)}

omit [Fintype P] in
theorem retained (e : E) (h : u e ∈ Set.range ((Cut.index a b c S).trans u)) :
    e ∈ Cut.cross a b c := by
  obtain ⟨⟨j,k⟩,hk⟩ := h
  have he : (Cut.enumerate a b c j.val k).val = e := u.injective hk
  rw [← he]
  exact (mem_filter.mp (Cut.enumerate a b c j.val k).property).1

omit [Fintype P] in
theorem includes (j : ↥S) (e : E) (h : e ∈ Cut.fiber a b c j.val) :
    u e ∈ Set.range ((Cut.index a b c S).trans u) := by
  let g := Cut.enumerate a b c j.val
  exact ⟨⟨j,g.symm ⟨e,h⟩⟩,congrArg u (congrArg Subtype.val (g.apply_symm_apply _))⟩

def shift (f : Fin m → P → Bool → ℝ) (z : remaining a b u c S → Bool) (j : ↥S) : ℝ :=
  ∑ p, if h : p ∉ Set.range ((Cut.index a b c S).trans u) then f j.val p (z ⟨p,h⟩) else 0

theorem split_sum (f : Fin m → P → Bool → ℝ) (w : P → Bool) (j : ↥S)
    (h : ∀ e ∈ Cut.cross a b c, f j.val (u e) (w (u e)) =
      if e ∈ Cut.fiber a b c j.val then (if w (u e) then (1:ℝ) else -1) else 0) :
    (∑ p, f j.val p (w p)) =
      shift a b u c S f (fun p => w p.val) j +
        ∑ e ∈ Cut.fiber a b c j.val, if w (u e) then (1:ℝ) else -1 := by
  rw [add_comm,← sub_eq_iff_eq_add,shift,← sum_sub_distrib,
    show Cut.fiber a b c j.val = univ.filter (fun e => e ∈ Cut.fiber a b c j.val) by ext; simp,
    sum_filter]
  symm
  apply Fintype.sum_of_injective u u.injective
  · intro p hp
    have hh : p ∉ Set.range ((Cut.index a b c S).trans u) := by
      rintro ⟨t,rfl⟩
      exact hp ⟨_,rfl⟩
    rw [dite_eq_left hh,sub_self]
  intro e
  by_cases hused : u e ∈ Set.range ((Cut.index a b c S).trans u)
  · rw [dite_eq_right (not_not.mpr hused),sub_zero,h e (retained a b u c S e hused)]
  · rw [dite_eq_left hused,sub_self,ite_eq_right (mt (includes a b u c S j e) hused)]

theorem flag_mono {x y z : ℝ} (h : x ≤ y) : flag (y < z) ≤ flag (x < z) := by
  unfold flag
  split <;> split <;> norm_num
  linarith


theorem concentrates (T : (P → Bool) → ℝ) (R : (Fin m → Bool) → Equiv.Perm (P → Bool))
    (F : (Fin m → Bool) → Fin m → P → Bool → ℝ)
    (total : ∀ c w, T (R c w) = ∑ j, |∑ t, F c j t (w t)|)
    (turn : ∀ c : Fin m → Bool, ∀ j, c j = true → ∀ e ∈ Cut.cross a b c,
      ∀ v : Bool, F c j (u e) v =
        if e ∈ Cut.fiber a b c j then (if v then (1:ℝ) else -1) else 0)
    (B : ℕ) (hb : 0 < B) (hne : ∀ e, a e ≠ b e)
    (size : m * B ≤ 3072 * Fintype.card E)
    (cap : ∀ c j, Cut.degree a b c j ≤ B) :
    avg (fun w => flag (T w < rho * m * Real.sqrt (B:ℝ))) ≤ Real.exp (-rate * m) := by
  obtain ⟨c,S,_,_,high,tail⟩ := Cut.cut_tail a b u B hb hne size cap
  let f := F c
  let δ := Offset.shift a b u c S f
  have htail := tail δ
  rw [show -eta * (m:ℝ) / 96 = -rate * m by unfold rate; ring] at htail
  rw [← avg_equiv (R c)]
  apply le_trans _ htail
  apply avg_mono
  intro w
  have hh (j : ↥S) : (∑ t, f j.val t (w t)) = δ (fun p => w p.val) j +
      ∑ e ∈ Cut.fiber a b c j.val, if w (u e) then (1:ℝ) else -1 :=
    Offset.split_sum a b u c S f w j
      (fun e he => turn c j.val (high j.val j.property).1 e he (w (u e)))
  have hle : (∑ j : ↥S, |δ (fun p => w p.val) j +
      ∑ e ∈ Cut.fiber a b c j.val, if w (u e) then (1:ℝ) else -1|) ≤
        (T (R c w)) := by
    simp only [← hh,total c w]
    have e : (∑ j : ↥S, |∑ t, f j.val t (w t)|) = ∑ j ∈ S, |∑ t, f j t (w t)| :=
      Finset.sum_attach S (fun j => |∑ t, f j t (w t)|)
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)
  exact flag_mono hle

end Offset

variable {n L m b : ℕ} {K : ℝ} {i : Fin 3} {A : ABP n L}
    (D : CutOrder A (i+1) b m)
variable (G : Cycle n L K) (o : Owners n L) (x : Sides G o) (π : Shuffles G o)

def contributionAt (c : Fin m → Bool) (j : Fin m) (t : Tickets G o x) (v : Bool) :=
  effect D G o x π j t (flipIf (normalize D G o x π c t) v)

theorem decide_irrel {p : Prop} {a b c : ℝ} {d e : Decidable p}
    (h : c = @ite ℝ p d a b) : c = @ite ℝ p e a b := by
  rw [Subsingleton.elim e d]
  exact h

theorem orientation_bound (hb : 0 < b) (mass : m*b ≤ n*L)
    (good : ((n*L:ℕ):ℝ)/3072 ≤ Z G o x π (payments D G o)) :
    avg (fun s => flag (failure G o x π s D)) ≤ Real.exp (-rate * m) := by
  let a := site D G o x π true
  let z := site D G o x π false
  let u := coin D G o x π
  have size : m*b ≤ 3072 * Fintype.card (Crossing D G o x π) := by
    rw [Z_count,div_le_iff₀ (by norm_num),mul_comm _ (3072:ℝ)] at good
    exact mass.trans (by exact_mod_cast good)

  let T (s : Tickets G o x → Bool) := (imbalance G o x π s D:ℝ)
  have ht := Offset.concentrates a z u T (relabel D G o x π) (contributionAt D G o x π)
    (fun c w => actual_imbalance D G o x π (relabel D G o x π c w))
    (fun c j hj t he v => decide_irrel (side_effect D G o x π c j hj t he v))
    b hb (different_blocks D G o x π) size (capacity D G o x π)
  let d1 : Fintype (Tickets G o x → Bool) := inferInstance
  let d2 : Fintype (Tickets G o x → Bool) :=
    @Pi.instFintype (Tickets G o x) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
      _ (fun _ => inferInstance)
  change @avg _ d1 _ ≤ _
  rw [show d1 = d2 from Subsingleton.elim _ _]
  exact ht
end B
end Indep
