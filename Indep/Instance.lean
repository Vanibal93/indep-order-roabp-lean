module
public import Indep.Graph
public import Indep.Endgame
public import Indep.Match

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

theorem test_witness {I : Type} [Fintype I] {f : I → F} (h : avoid f = 0) :
    ∃ i, f i = 1 := by
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp h
  exact ⟨i,(by decide : ∀ a : F, 1 + a = 0 → a = 1) _ hi⟩

/-- The test types include any auxiliary private tests. -/
theorem unsatisfiable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → F) (g : J → F) (h : K → F) (hf : avoid f = 0)
    (hg : avoid g = 0) (hh : avoid h = 0) (triple : ∀ i j k, f i * g j * h k = 0) :
    False := by
  obtain ⟨i,hi⟩ := test_witness hf
  obtain ⟨j,hj⟩ := test_witness hg
  obtain ⟨k,hk⟩ := test_witness hh
  simpa [hi,hj,hk] using triple i j k

theorem selected_tests {I : Type} [Fintype I] {r : ℕ} (x y : Bits r)
    (f : I → F) (sel : Fin r ↪ I) (active : ∀ i, f (sel i) = hit x y i)
    (pinned : ∀ i ∉ Set.range sel, f i = 0) : avoid f = eqBit x y := by
  rw [← eq_avoid]
  exact (Fintype.prod_of_injective sel sel.injective (fun i => 1 + hit x y i)
    (fun i => 1 + f i) (fun i hi => by rw [pinned i hi, add_zero])
    (fun i => by rw [active])).symm

namespace Matching
variable {d r : ℕ}

def ends (t : Direct d r) (a : Fin r ≃ ↥t.1.val) (i : Fin r × Bool) : Fin d :=
  if i.2 then (a i.1).val else (t.2 (a i.1)).val

theorem ends_disjoint (t : Direct d r) (a : Fin r ≃ ↥t.1.val) :
    Function.Injective (ends t a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  cases x <;> cases y <;> simp only [ends, Bool.false_eq_true, ↓reduceIte] at he
  · rw [a.injective (t.2.injective (Subtype.ext he))]
  · exact False.elim ((t.2 (a i)).property (he.symm ▸ (a j).property))
  · exact False.elim ((t.2 (a j)).property (he ▸ (a i).property))
  · rw [a.injective (Subtype.ext he)]

end Matching

namespace Graph
variable {n L : ℕ} {K : ℝ} (G : Cycle n L K)

abbrev Ports (v : Vertex n) :=
  {e // (G.link v.1).left e = v.2} ⊕ {e // (G.link (v.1-1)).right e = v.2}

def numbering (v : Vertex n) : Fin (2*L) ≃ Ports G v :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype,
        (G.link v.1).leftRegular, (G.link (v.1-1)).rightRegular, two_mul])).symm

def port (v : Vertex n) : Ports G v → Edge n L
  | .inl x => (v.1,x.val)
  | .inr x => (v.1-1,x.val)

theorem unique_port (v : Vertex n) : Function.Injective (port G v) := by
  have h : v.1 ≠ v.1 - 1 := (by decide : ∀ i : Fin 3, i ≠ i-1) _
  rintro (i|i) (j|j) he <;> simp [port,h,Ne.symm h] at he
  · rw [Subtype.ext he]
  · rw [Subtype.ext he]

def incident (v : Vertex n) : Fin (2*L) ↪ Edge n L :=
  (numbering G v).toEmbedding.trans ⟨port G v,unique_port G v⟩

def side (v : Vertex n) (i : Fin (2*L)) : Bool := (numbering G v i).isRight

theorem incident_endpoint (v : Vertex n) (i : Fin (2*L)) :
    endpoint G (incident G v i) (side G v i) = v := by
  change endpoint G (port G v (numbering G v i)) (numbering G v i).isRight = v
  cases numbering G v i with
  | inl x => simp [port,endpoint,x.property]
  | inr x => simp [port,endpoint,x.property, (by decide : ∀ i : Fin 3, i - 1 + 1 = i)]

theorem cycle_ownership :
    letI : DecidableEq (Edge n L) := fun a b => Classical.propDecidable (a = b)
    chance (fun w => ∃ i, pairs (incident G) (side G) w i < 2*((n:ℝ)*L)/5) ≤
      6 * n * Real.exp (-(L:ℝ)/100) :=
  ownership_chernoff (incident G) (side G)

end Graph
end Indep
