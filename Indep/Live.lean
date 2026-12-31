module
public import Indep.Blocks

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Live
variable {V X Y : Type} {w m p r : ℕ} (P : Program V w m) (side : V → Option Bool)

/-- A live position reads a row or column bit. All other positions are
constant once the diagonal value z is fixed. -/
def positions (j : Fin (m+1)) (b : Bool) : Finset V :=
  ((P.blocks j).filter (fun i => side i == some b)).toFinset

def count (b : Bool) := (((List.ofFn P.blocks).flatten).filter
  (fun i => side i == some b)).length

theorem sum_positions (b : Bool) :
    (∑ j, (positions P side j b).card) = count P side b := by
  unfold count
  rw [List.filter_flatten,List.length_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  have hn := (List.nodup_flatten.mp P.once).1 (P.blocks j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact List.toFinset_card_of_nodup (hn.filter _)

def num (S : Finset V) : ↥S ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

def readBits (S : Finset V) (x : V → Bool) : Bits S.card :=
  fun i => x ((num S).symm i).val

def fillBits (S T : Finset V) (x : Bits S.card) (y : Bits T.card)
    (d : V → Bool) (i : V) : Bool :=
  if h : i ∈ S then x (num S ⟨i,h⟩)
  else if h : i ∈ T then y (num T ⟨i,h⟩)
  else d i

variable (u : X → Bits r) (v : Y → Bits r) (input : X → Y → V → Bool)
    (row : X → V → Bool) (col : Y → V → Bool) (fixed : Bits r → V → Bool)

def wiring : Prop :=
  ∀ z x y, u x = z → v y = z → ∀ i,
    input x y i = if side i = some true then row x i else
      if side i = some false then col y i else fixed z i

def layout (h : wiring side u v input row col fixed) : Layout P u v input where
  a j := (positions P side j true).card
  b j := (positions P side j false).card
  row j x := readBits (positions P side j true) (row x)
  col j y := readBits (positions P side j false) (col y)
  fill j z x y := fillBits (positions P side j true) (positions P side j false) x y (fixed z)
  agree := by
    intro z x y hx hy j i hi
    rw [h z x y hx hy i]
    unfold fillBits readBits
    have hs (b : Bool) : i ∈ positions P side j b ↔ side i = some b := by
      simp [positions,hi]
    split
    · rename_i hr
      rw [dite_eq_left ((hs true).mpr hr),Equiv.symm_apply_apply]
    · rename_i hr
      rw [dite_eq_right (mt (hs true).mp hr)]
      split
      · rename_i hc
        rw [dite_eq_left ((hs false).mpr hc),Equiv.symm_apply_apply]
      · rename_i hc
        rw [dite_eq_right (mt (hs false).mp hc)]

def imbalance : ℕ :=
  ∑ j : Fin m, ((positions P side j.castSucc true).card - (positions P side j.castSucc false).card +
    ((positions P side j.castSucc false).card - (positions P side j.castSucc true).card))

/-- The order, tags and resulting imbalance are fixed before slicing.
Other-graph live positions use exactly the same row and column tags. -/
theorem order_rank [Fintype Y] (h : wiring side u v input row col fixed)
    (mass : 2*r + (count P side true + count P side false) = 2*p) :
    (Matrix.of (fun x y => P.eval (input x y) * eqBit (u x) (v y))).rank ^ 2 *
      2^(imbalance P side) ≤ (w^m)^2 * 2^(2*p) := by
  apply sliced_rank P u v input (layout P side u v input row col fixed h)
  simp only [layout,sum_add_distrib,sum_positions,mass]

end Live
end Indep
