module
public import Indep.Counted


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

variable {n L m b : ℕ} {K : ℝ} {i : Fin 3} {A : ABP n L}
    (D : CutOrder A (i+1) b m)
variable (G : Cycle n L K) (o : Owners n L) (x : Sides G o) (π : Shuffles G o)

def contribution (j : Fin m) (t : Tickets G o x) (u a : Bool) : ℝ :=
  if piece D (rawEnd G o x π t a) = j.castSucc ∧ t.1.1 ≠ i
    then if u = a then 1 else -1 else 0
def effect (j : Fin m) (t : Tickets G o x) (u : Bool) :=
  contribution D G o x π j t u true + contribution D G o x π j t u false

variable (s : Tickets G o x → Bool)
def count (j : Fin m) (a : Bool) :=
  (Live.positions D.program (live G o x π s i) j.castSucc a).card
def mark (j : Fin m) (a : Bool) (v : Var n L) :=
  flag (v ∈ D.blocks j.castSucc ∧ live G o x π s i v = some a)

theorem positions_iff {V : Type} {w m : ℕ} (P : Program V w m) (side : V → Option Bool)
    (j : Fin (m+1)) (a : Bool) (v : V) :
    v ∈ Live.positions P side j a ↔ v ∈ P.blocks j ∧ side v = some a := by
  rw [Live.positions,List.mem_toFinset,List.mem_filter]
  simp

theorem count_sum (j : Fin m) (a : Bool) :
    (count D G o x π s j a:ℝ) = ∑ v, mark D G o x π s j a v := by
  let p (v : Var n L) := v ∈ D.blocks j.castSucc ∧ live G o x π s i v = some a
  have h : Live.positions D.program (live G o x π s i) j.castSucc a = univ.filter p := by
    ext v
    rw [positions_iff,mem_filter,and_iff_right (mem_univ _)]
    rfl
  rw [count,h,card_filter,Nat.cast_sum]
  refine sum_congr rfl (fun v _ => ?_)
  change _ = flag (p v)
  unfold flag p
  split <;> simp

theorem end_mark (j : Fin m) (t : Tickets G o x) (a : Bool) :
    contribution D G o x π j t (s t) a =
      mark D G o x π s j true (endVar G o x π (t,a)) -
      mark D G o x π s j false (endVar G o x π (t,a)) := by
  have he : endVar G o x π (t,a) ∈ D.blocks j.castSucc ↔
      piece D (rawEnd G o x π t a) = j.castSucc := (piece_eq D _ _).symm
  simp only [mark,he,live,used_end,contribution]
  by_cases h : piece D (rawEnd G o x π t a) = j.castSucc <;>
    by_cases hv : t.1.1 = i <;> by_cases ht : s t = a <;> simp [h,hv,ht,flag]

theorem signed_sum (j : Fin m) :
    (count D G o x π s j true:ℝ) - (count D G o x π s j false:ℝ) =
      ∑ t, effect D G o x π j t (s t) := by
  rw [count_sum,count_sum,← sum_sub_distrib]
  have he := Fintype.sum_of_injective (endVar G o x π) (endVar_inj G o x π)
    (fun p => contribution D G o x π j p.1 (s p.1) p.2)
    (fun v => mark D G o x π s j true v - mark D G o x π s j false v)
    (fun v hv => by simp [mark,flag,live,used_free G o x π v hv])
    (fun p => end_mark D G o x π s j p.1 p.2)
  rw [← he,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,effect]

theorem nat_gap (a b : ℕ) : ((a-b+(b-a):ℕ):ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]

theorem actual_imbalance :
    (imbalance G o x π s D:ℝ) = ∑ j, |∑ t, effect D G o x π j t (s t)| := by
  unfold imbalance Live.imbalance
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [nat_gap,← signed_sum]
  rfl

theorem side_effect (c : Fin m → Bool) (j : Fin m) (hj : c j = true)
    (t : Crossing D G o x π)
    (ht : t ∈ Cut.cross (site D G o x π true) (site D G o x π false) c) (u : Bool) :
    effect D G o x π j t.val (flipIf (normalize D G o x π c t.val) u) =
      if t ∈ Cut.fiber (site D G o x π true) (site D G o x π false) c j
      then (if u then (1:ℝ) else -1) else 0 := by
  have hh := (mem_filter.mp ht).2
  have he : normalize D G o x π c t.val = c (site D G o x π true t) := by
    rw [normalize,dite_eq_left t.property]
  have hf : t ∈ Cut.fiber (site D G o x π true) (site D G o x π false) c j ↔
      Cut.left (site D G o x π true) (site D G o x π false) c t = j := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨ht,h⟩⟩
  simp only [effect,contribution,other_color D G o x π t,ne_eq,not_false_eq_true,and_true,
    site_piece D G o x π _ t,Fin.castSucc_inj,he,hf,Cut.left]
  cases h1 : c (site D G o x π true t) <;>
    cases h2 : c (site D G o x π false t) <;> simp [h1,h2] at hh
  · have h : site D G o x π true t ≠ j := fun eq => by rw [eq,hj] at h1; contradiction
    cases u <;> simp [h,flipIf]
  · have h : site D G o x π false t ≠ j := fun eq => by rw [eq,hj] at h2; contradiction
    cases u <;> simp [h,flipIf]

end B
end Indep

