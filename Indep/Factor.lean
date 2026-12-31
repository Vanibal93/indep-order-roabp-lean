module
public import Indep.Base

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

variable {X Y : Type} {a b : ℕ} {f g : X → Y → F}

/-- An explicit separated expansion. This is proved for the restricted
programs below, never postulated as a property of an roABP. -/
def Via (d : ℕ) (f : X → Y → F) : Prop :=
  ∃ (u : X → Fin d → F) (v : Fin d → Y → F), ∀ x y, f x y = ∑ i, u x i * v i y

theorem via_indices {I : Type} [Fintype I] (e : Fintype.card I = a)
    (u : X → I → F) (v : I → Y → F)
    (h : ∀ x y, f x y = ∑ i, u x i * v i y) : Via a f := by
  let p := (Fintype.equivFinOfCardEq e).symm
  refine ⟨fun x i => u x (p i), fun i y => v (p i) y, ?_⟩
  intro x y
  exact (h x y).trans (p.sum_comp (fun i => u x i * v i y)).symm

theorem Via.rank [Fintype Y] (h : Via a f) : (Matrix.of f).rank ≤ a := by
  obtain ⟨u, v, h⟩ := h
  have e : Matrix.of f = Matrix.of u * Matrix.of v := by
    ext i j
    exact h i j
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (Matrix.of u))

theorem Via.mul (h : Via a f) (k : Via b g) :
    Via (a*b) (fun x y => f x y * g x y) := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨s,t,k⟩ := k
  refine via_indices (I := Fin a × Fin b) (by simp)
    (fun x ij => u x ij.1 * s x ij.2) (fun ij y => v ij.1 y * t ij.2 y) ?_
  intro x y
  simp only [h, k, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem via_sum {I : Type} [Fintype I] (p : I → X → Y → F)
    (h : ∀ i, Via a (p i)) :
    Via (Fintype.card I * a) (fun x y => ∑ i, p i x y) := by
  unfold Via at h
  choose u v hv using h
  refine via_indices (I := I × Fin a) (by simp)
    (fun x ij => u ij.1 x ij.2) (fun ij y => v ij.1 ij.2 y) ?_
  intro x y
  simp only [Fintype.sum_prod_type, hv]

theorem Via.scale (h : Via a f) (u : X → F) (v : Y → F) :
    Via a (fun x y => u x * v y * f x y) := by
  obtain ⟨s,t,h⟩ := h
  refine ⟨fun x i => u x * s x i, fun i y => v y * t i y, ?_⟩
  intro x y
  simp only [h, mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem via_local (x : X → Bits a) (y : Y → Bits b)
    (L : Bits a → Bits b → F) :
    Via (2 ^ min a b) (fun i j => L (x i) (y j)) := by
  rcases le_total a b with hab|hba
  · rw [min_eq_left hab]
    exact via_indices (card_bits a) (fun i k => eqBit (x i) k)
      (fun k j => L k (y j)) (by intros; simp [eqBit])
  · rw [min_eq_right hba]
    exact via_indices (card_bits b) (fun i k => L (x i) k)
      (fun k j => eqBit k (y j)) (by intros; simp [eqBit])

theorem via_slices {r : ℕ} (x : X → Bits r) (y : Y → Bits r)
    (p : Bits r → X → Y → F) (h : ∀ z, Via a (p z)) :
    Via (2^r * a) (fun i j => eqBit (x i) (y j) * p (x i) i j) := by
  have v := via_sum (fun (z : Bits r) i j =>
    eqBit (x i) z * eqBit z (y j) * p z i j)
    (fun z => (h z).scale (fun i => eqBit (x i) z) (fun j => eqBit z (y j)))
  rw [card_bits] at v
  simp [eqBit, ite_mul] at v ⊢
  convert v using 1
  funext i j
  split <;> simp_all

end Indep
