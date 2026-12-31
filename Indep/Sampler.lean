module
public import Indep.Partition


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

variable {n L : ℕ} {K : ℝ} (G : Cycle n L K)
abbrev Owners (n L : ℕ) := Edge n L → Bool
variable (o : Owners n L)
def owner (e : Edge n L) := endpoint G e (o e)
abbrev Owned (v : Vertex n) := {e // owner G o e = v}
def d (v : Vertex n) := Fintype.card (Owned G o v)
def listing (v : Vertex n) : Fin (d G o v) ≃ Owned G o v :=
  (Fintype.equivFin _).symm
def edge (v : Vertex n) (j : Fin (d G o v)) := (listing G o v j).val
def enumerate : (Σ v, Fin (d G o v)) ≃ Edge n L :=
  (Equiv.sigmaCongrRight (listing G o)).trans (Equiv.sigmaFiberEquiv (owner G o))

theorem owned_by (v : Vertex n) (j : Fin (d G o v)) : owner G o (edge G o v j) = v :=
  (listing G o v j).property

theorem total_d : ∑ v, d G o v = 3*(n*L) := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,Edge,Fintype.card_prod] using
    Fintype.card_congr (enumerate G o)

theorem has_port (e : Edge n L) (b : Bool) :
    ∃ j, incident G (endpoint G e b) j = e ∧ side G (endpoint G e b) j = b := by
  rcases e with ⟨i,x⟩
  cases b
  · let v := (i,(G.link i).left x)
    let a : Ports G v := .inl ⟨x,rfl⟩
    refine ⟨(numbering G v).symm a,?_⟩
    change port G v (numbering G v ((numbering G v).symm a)) = _ ∧
      (numbering G v ((numbering G v).symm a)).isRight = _
    rw [Equiv.apply_symm_apply]; exact ⟨rfl,rfl⟩
  · let v := (i+1,(G.link i).right x)
    have hv : v.1 - 1 = i := (by decide : ∀ j : Fin 3, j+1-1 = j) _
    let a : Ports G v := .inr ⟨x,by rw [hv]⟩
    refine ⟨(numbering G v).symm a,?_⟩
    change port G v (numbering G v ((numbering G v).symm a)) = _ ∧
      (numbering G v ((numbering G v).symm a)).isRight = _
    rw [Equiv.apply_symm_apply]
    exact ⟨Prod.ext hv rfl,rfl⟩

theorem port_exists (v : Vertex n) (j : Fin (d G o v)) :
    ∃ k, incident G v k = edge G o v j ∧ side G v k = o (edge G o v j) := by
  have h := has_port G (edge G o v j) (o (edge G o v j))
  have he := owned_by G o v j
  unfold owner at he
  rw [he] at h
  exact h

def slot (v : Vertex n) (j : Fin (d G o v)) := Classical.choose (port_exists G o v j)
theorem slot_spec (v : Vertex n) (j : Fin (d G o v)) :
    incident G v (slot G o v j) = edge G o v j ∧ side G v (slot G o v j) = o (edge G o v j) :=
  Classical.choose_spec (port_exists G o v j)
theorem edge_inj (v : Vertex n) : Function.Injective (edge G o v) :=
  fun _ _ h => (listing G o v).injective (Subtype.ext h)
theorem slot_inj (v : Vertex n) : Function.Injective (slot G o v) := by
  intro i j h
  apply edge_inj G o v
  rw [← (slot_spec G o v i).1,← (slot_spec G o v j).1,h]
theorem owned_le (v : Vertex n) : d G o v ≤ 2*L := by
  simpa using Fintype.card_le_of_injective _ (slot_inj G o v)

abbrev Sides := ∀ v, Bits (d G o v)
abbrev Shuffles := ∀ v, Equiv.Perm (Fin (d G o v))
def sideEquiv : (Edge n L → Bool) ≃ Sides G o :=
  (Equiv.arrowCongr (enumerate G o).symm (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun v (_ : Fin (d G o v)) => Bool))

def numBits {k : ℕ} (x : Bits k) (b : Bool) := (univ.filter (fun i => x i = b)).card
def pairsAt {k : ℕ} (x : Bits k) := min (numBits x true) (numBits x false)
theorem split_count {k : ℕ} (x : Bits k) : numBits x true + numBits x false = k := by
  have hh := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  simpa [numBits] using hh
theorem twice_pairs {k : ℕ} (x : Bits k) : 2*pairsAt x ≤ k := by
  have := split_count x
  unfold pairsAt
  omega

def pos {k : ℕ} (x : Bits k) (i : Fin (pairsAt x)) (b : Bool) : Fin k :=
  ⟨2*i.val + b.toNat,by have := twice_pairs x; cases b <;> simp <;> omega⟩
theorem pos_inj {k : ℕ} (x : Bits k) :
    Function.Injective (fun p : Fin (pairsAt x) × Bool => pos x p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [pos] at hv ⊢ <;> omega

variable (x : Sides G o) (π : Shuffles G o)
abbrev Tickets := Σ v, Fin (pairsAt (x v))
def length (i : Fin 3) := ∑ a : Fin n, pairsAt (x (i,a))
abbrev ColorSlots (i : Fin 3) := Σ a : Fin n, Fin (pairsAt (x (i,a)))
def numbering (i : Fin 3) : Fin (length G o x i) ≃ ColorSlots G o x i :=
  (Fintype.equivFinOfCardEq (by simp [ColorSlots,length,Fintype.card_sigma])).symm

def rawEnd (t : Tickets G o x) (b : Bool) : Edge n L :=
  edge G o t.1 (π t.1 (pos (x t.1) t.2 b))

theorem rawEnd_inj : Function.Injective (fun p : Tickets G o x × Bool => rawEnd G o x π p.1 p.2) := by
  rintro ⟨⟨v,a⟩,i⟩ ⟨⟨w,b⟩,j⟩ h
  change edge G o v (π v (pos (x v) a i)) = edge G o w (π w (pos (x w) b j)) at h
  have he := congrArg (owner G o) h
  rw [owned_by,owned_by] at he
  subst w
  have heq : (a,i) = (b,j) := pos_inj (x v) ((π v).injective (edge_inj G o v h))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  rfl

/-- The count bits are read only through their local population counts.
The final orientation at each ticket is sampled after the shuffle. -/
def joint (f : (o : Owners n L) → (x : Sides G o) → Shuffles G o →
    (Tickets G o x → Bool) → ℝ) : ℝ :=
  avg fun o => avg fun x => avg fun π => avg fun signs => f o x π signs

theorem joint_one : joint G (fun _ _ _ _ => 1) = 1 := by
  simp only [joint,avg_const]

end B
end Indep

