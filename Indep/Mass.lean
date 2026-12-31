module
public import Indep.Wiring
public import Indep.Large


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

open Real (exp)
theorem avg_sum {V Y : Type} [Fintype V] [Fintype Y] (f : V → Y → ℝ) :
    avg (fun v => ∑ y, f v y) = ∑ y, avg (fun v => f v y) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, ← sum_mul]

theorem avg_add {V : Type} [Fintype V] (f g : V → ℝ) :
    avg (fun v => f v + g v) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem avg_mul {V : Type} [Fintype V] (f : V → ℝ) (c : ℝ) :
    avg (fun v => c * f v) = c * avg f := by
  unfold avg; rw [← mul_sum,mul_div_assoc]

theorem avg_joint {V Y : Type} [Fintype V] [Fintype Y] (f : V → Y → ℝ) :
    avg (fun v => avg (f v)) = avg (fun p : V × Y => f p.1 p.2) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div]
  simp only [div_eq_mul_inv,← sum_mul]

theorem swap_avg {V Y : Type} [Fintype V] [Fintype Y] (f : V → Y → ℝ) :
    avg (fun v => avg (f v)) = avg (fun y => avg (fun v => f v y)) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

theorem avg_le {V : Type} [Fintype V] [Nonempty V] {f : V → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ c) : avg f ≤ c := (avg_mono h).trans_eq (avg_const c)

variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (o : Owners n L)
    (x : Sides G o) (π : Shuffles G o) (s : Tickets G o x → Bool)

theorem slot_of_owner (v : Vertex n) (k : Fin (2*L))
    (h : o (incident G v k) = side G v k) : k ∈ Set.range (slot G o v) := by
  have hh : owner G o (incident G v k) = v := by rw [owner,h,incident_endpoint]
  let j := (listing G o v).symm ⟨incident G v k,hh⟩
  exact ⟨j, (incident G v).injective ((slot_spec G o v j).1.trans
    (congrArg Subtype.val ((listing G o v).apply_symm_apply _)))⟩

theorem num_reindex (c : Owners n L) (v : Vertex n) (b : Bool) :
    (numBits (sideEquiv G o c v) b : ℝ) = localCount (side G v) b
     ((fun e => (o e,c e)) ∘ incident G v) := by
  rw [numBits,card_filter,Nat.cast_sum]
  apply Fintype.sum_of_injective (slot G o v) (slot_inj G o v)
  · intro k hk
    have ho : o (incident G v k) ≠ side G v k := fun hh => hk (slot_of_owner G o v k hh)
    simp [flag,ho]
  intro j
  change ((if c (edge G o v j) = b then 1 else 0 : ℕ) : ℝ) = _
  simp [flag,(slot_spec G o v j).1,(slot_spec G o v j).2]

theorem length_reindex (c : Owners n L) (i : Fin 3) :
    (length G o (sideEquiv G o c) i : ℝ) =
      pairs (incident G) (side G) (fun e => (o e,c e)) i := by
  simp only [length,Nat.cast_sum,pairs,pairsAt,Nat.cast_min,num_reindex]

def missing := ∃ i, length G o x i = 0
def packObs : (Owners n L × Owners n L) ≃ (Edge n L → Obs) where
  toFun p e := (p.1 e,p.2 e)
  invFun z := (fun e => (z e).1,fun e => (z e).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem joint_mass :
    avg (fun o => avg (fun x => flag (missing G o x))) ≤ 6 * n * exp (-(L:ℝ)/100) := by
  let B (w : Edge n L → Obs) := ∃ i, pairs (incident G) (side G) w i < 2*((n:ℝ)*L)/5
  have he : avg (fun w => flag (B w)) ≤ 6 * n * exp (-(L:ℝ)/100) := by
    let d1 : Fintype (Edge n L → Obs) := inferInstance
    let d2 : Fintype (Edge n L → Obs) :=
      @Pi.instFintype (Edge n L) (fun _ => Obs) (fun a b => Classical.propDecidable (a = b))
        _ (fun _ => inferInstance)
    change @avg _ d1 _ ≤ _
    rw [show d1 = d2 from Subsingleton.elim _ _]
    exact cycle_ownership G
  rw [← avg_equiv packObs] at he
  refine le_trans ?_ he
  rw [← avg_joint (fun o c => flag (B (packObs (o,c))))]
  apply avg_mono
  intro o
  rw [← avg_equiv (sideEquiv G o)]
  apply avg_mono
  intro c
  by_cases h : missing G o (sideEquiv G o c)
  · have hh : B (packObs (o,c)) := by
      obtain ⟨i,hi⟩ := h
      refine ⟨i,?_⟩
      change pairs _ _ (fun e => (o e,c e)) i < _
      rw [← length_reindex,hi,Nat.cast_zero]
      have := G.nv
      have := G.degree
      positivity
    simp [flag,h,hh]
  · exact (show flag (missing G o (sideEquiv G o c)) = 0 by simp [flag,h]).le.trans (flag_nonneg _)

end B
end Indep

