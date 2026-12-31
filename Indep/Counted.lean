module
public import Indep.Bridge
public import Indep.Cross
public import Indep.Reduction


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

def counted (t : Tickets G o x) :=
  crosses D (rawEnd G o x π t true) (rawEnd G o x π t false)
abbrev Crossing := {t // counted D G o x π t}

theorem Z_count :
    Z G o x π (payments D G o) = Fintype.card (Crossing D G o x π) := by
  have hh : Z G o x π (payments D G o) = ∑ t, flag (counted D G o x π t) := by
    rw [Fintype.sum_sigma]
    rfl
  rw [hh,Fintype.card_subtype,card_filter,Nat.cast_sum]
  exact sum_congr rfl fun j _ => by by_cases h : counted D G o x π j <;> simp [flag,h]

def coin : Crossing D G o x π ↪ Tickets G o x := ⟨Subtype.val,Subtype.val_injective⟩
def site (c : Bool) (t : Crossing D G o x π) : Fin m :=
  ⟨(piece D (rawEnd G o x π t.val c)).val, by
    cases c
    · exact t.property.2.2.2.1
    · exact t.property.2.2.1⟩

theorem site_piece (c : Bool) (t : Crossing D G o x π) :
    piece D (rawEnd G o x π t.val c) = (site D G o x π c t).castSucc := rfl

theorem opposite_tag (t : Crossing D G o x π) (c : Bool) :
    (rawEnd G o x π t.val c).1 = i+1 := by
  cases c
  · exact t.property.2.1
  · exact t.property.1

theorem other_color (t : Crossing D G o x π) : t.val.1.1 ≠ i := by
  have he : owner G o (rawEnd G o x π t.val true) = t.val.1 := owned_by G o _ _
  have h := congrArg Prod.fst he
  have h1 : i+1 ≠ i := (by decide : ∀ a : Fin 3, a+1 ≠ a) _
  have h2 : i+1+1 ≠ i := (by decide : ∀ a : Fin 3, a+1+1 ≠ a) _
  rw [← h]
  unfold owner endpoint
  split <;> simp [opposite_tag,h1,h2]

theorem different_blocks (t : Crossing D G o x π) :
    site D G o x π true t ≠ site D G o x π false t :=
  fun he => t.property.2.2.2.2 (congrArg Fin.castSucc he)

theorem in_block (c : Bool) (t : Crossing D G o x π) :
    (rawEnd G o x π t.val c).2 ∈ block D (site D G o x π c t) := by
  rw [block_iff]
  have he : (i+1,(rawEnd G o x π t.val c).2) = rawEnd G o x π t.val c :=
    Prod.ext (opposite_tag D G o x π t c).symm rfl
  rw [he,site_piece]

theorem capacity (c : Fin m → Bool) (j : Fin m) :
    Cut.degree (site D G o x π true) (site D G o x π false) c j ≤ b := by
  let a := site D G o x π true
  let z := site D G o x π false
  let p (t : Crossing D G o x π) := c (a t)
  let f (t : Crossing D G o x π) := (rawEnd G o x π t.val (p t)).2
  apply le_trans _ (D.full j).le
  apply card_le_card_of_injOn f
  · intro t ht
    have h : Cut.left a z c t = j := (mem_filter.mp ht).2
    have he : site D G o x π (p t) t = j := by
      unfold Cut.left at h
      unfold p
      cases hh : c (a t) <;> simp [hh] at h <;> exact h
    exact he ▸ in_block D G o x π (p t) t
  · intro r _ t _ h
    have he : rawEnd G o x π r.val (p r) = rawEnd G o x π t.val (p t) :=
      Prod.ext ((opposite_tag D G o x π _ _).trans (opposite_tag D G o x π _ _).symm) h
    have hp : (r.val,p r) = (t.val,p t) := rawEnd_inj G o x π he
    exact Subtype.ext (Prod.mk.inj hp).1

def flipIf (c : Bool) (b : Bool) := if c then b else !b
def normalize (c : Fin m → Bool) (t : Tickets G o x) :=
  if h : counted D G o x π t then c (site D G o x π true ⟨t,h⟩) else true

def relabel (c : Fin m → Bool) : Equiv.Perm (Tickets G o x → Bool) where
  toFun w t := flipIf (normalize D G o x π c t) (w t)
  invFun w t := flipIf (normalize D G o x π c t) (w t)
  left_inv w := by funext t; cases hh : normalize D G o x π c t <;> simp [flipIf,hh]
  right_inv w := by funext t; cases hh : normalize D G o x π c t <;> simp [flipIf,hh]

end B
end Indep

