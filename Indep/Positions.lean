module
public import Indep.Product
public import Indep.Eligible


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

variable {n L m b : ℕ} {K : ℝ} {i : Fin 3} {A : ABP n L}
    (D : CutOrder A (i+1) b m)

theorem piece_exists (e : Edge n L) : ∃ j, edgeVar e ∈ D.blocks j := by
  have h := A.allVars (edgeVar e)
  rw [← D.flat,List.mem_flatten] at h
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  exact ⟨j,he⟩

def piece (e : Edge n L) := Classical.choose (piece_exists D e)

theorem mem_piece (e : Edge n L) : edgeVar e ∈ D.blocks (piece D e) :=
  Classical.choose_spec (piece_exists D e)

theorem piece_disjoint {j k : Fin (m+1)} (h : j < k) : List.Disjoint (D.blocks j) (D.blocks k) := by
  have hn := A.once
  rw [← D.flat] at hn
  have hh := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hn).2
    j.val k.val (by rw [List.length_ofFn]; exact j.isLt) (by rw [List.length_ofFn]; exact k.isLt) h
  simpa only [List.getElem_ofFn,Fin.eta] using hh

theorem piece_eq (e : Edge n L) (j : Fin (m+1)) : piece D e = j ↔ edgeVar e ∈ D.blocks j := by
  constructor
  · intro h; rw [← h]; exact mem_piece D e
  intro hj
  rcases lt_trichotomy (piece D e) j with h|h|h
  · exact False.elim ((List.disjoint_left.mp (piece_disjoint D h)) (mem_piece D e) hj)
  · exact h
  · exact False.elim ((List.disjoint_left.mp (piece_disjoint D h)) hj (mem_piece D e))

def block (j : Fin m) := groupEdges (i+1) (D.blocks j.castSucc)
def rest := groupEdges (i+1) (D.blocks (Fin.last m))

theorem block_iff (e : Fin (n*L)) (j : Fin m) :
    e ∈ block D j ↔ piece D (i+1,e) = j.castSucc := by
  rw [piece_eq,block,groupEdges,mem_filter]
  exact and_iff_right (mem_univ _)

variable (G : Cycle n L K) (o : Owners n L)

abbrev Eligible := ↥(eligible G (i+1) (block D) (rest D))
def full (e : Eligible D G) : Fin m :=
  ⟨(piece D (i+1,e.val)).val, by
    have h : piece D (i+1,e.val) ≠ Fin.last m := by
      intro hh
      have ht : e.val ∈ rest D := mem_filter.mpr ⟨mem_univ _,(piece_eq D _ _).mp hh⟩
      exact (mem_sdiff.mp e.property).2 (mem_union_left _ ht)
    have := Fin.val_ne_of_ne h
    simp only [Fin.val_last] at this
    omega⟩

theorem at_full (e : Eligible D G) : piece D (i+1,e.val) = (full D G e).castSucc := rfl

def pick : Eligible D G ↪ Edge n L :=
  ⟨fun e => (i+1,e.val),fun _ _ h => Subtype.ext (Prod.mk.inj h).2⟩

def success (e : Eligible D G) : Prop :=
  lightAt G (i+1) (block D (full D G e)) e.val (o (pick D G e))
def marked (e : Edge n L) : Prop := ∃ t, pick D G t = e ∧ success D G o t
def lightSet (v : Vertex n) := univ.filter (fun j => marked D G o (edge G o v j))

theorem light_total :
    (∑ e, flag (success D G o e)) = ∑ v, ((lightSet D G o v).card:ℝ) := by
  have eq : (∑ e, flag (success D G o e)) = ∑ e, flag (marked D G o e) := by
    apply Fintype.sum_of_injective (pick D G) (pick D G).injective
    · intro e he
      have hn : ¬ marked D G o e := fun ⟨t,ht,_⟩ => he ⟨t,ht⟩
      simp [flag,hn]
    intro t
    have h : marked D G o (pick D G t) ↔ success D G o t := by
      constructor
      · rintro ⟨u,he,hu⟩; rw [← (pick D G).injective he]; exact hu
      · exact fun h => ⟨t,rfl,h⟩
    rw [h]
  rw [eq,← Equiv.sum_comp (enumerate G o) (fun e => flag (marked D G o e)),Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  change (∑ j, flag (marked D G o (edge G o v j))) = _
  unfold flag lightSet
  rw [card_filter,Nat.cast_sum]
  exact sum_congr rfl (fun j _ => by by_cases h : marked D G o (edge G o v j) <;> simp [h])

def ownersOK := (↑(n*L):ℝ)/3 ≤ ∑ v, ((lightSet D G o v).card:ℝ)

theorem owner_failure (hfull : m*b ≤ n*L) (ht : 20*b ≤ n*L)
    (mix : 256*(b:ℝ)/((n:ℝ)*L) + 16*K/Real.sqrt (L:ℝ) ≤ 1/20) :
    chance (fun o => ¬ ownersOK D G o) ≤ Real.exp (-((n*L:ℕ):ℝ)/80) := by
  have sm : 20 * (rest D).card ≤ n*L :=
    (Nat.mul_le_mul_left _ D.tail.le).trans ht
  have he := owner_light G (i+1) (block D) (rest D) D.full hfull sm mix (full D G)
  have hh := project_chance (Ω := Bool) (pick D G) (fun w =>
    (∑ e, flag (lightAt G (i+1) (block D (full D G e)) e.val (w e))) < (↑(n*L):ℝ)/3)
  let d1 : Fintype (Owners n L) := inferInstance
  let d2 : Fintype (Owners n L) :=
    @Pi.instFintype (Edge n L) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
      _ (fun _ => inferInstance)
  change @chance _ d1 _ ≤ _
  rw [show d1 = d2 from Subsingleton.elim _ _]
  simp only [ownersOK,not_le,← light_total]
  exact hh.le.trans he

def crosses (e f : Edge n L) : Prop :=
  e.1 = i+1 ∧ f.1 = i+1 ∧ (piece D e).val < m ∧ (piece D f).val < m ∧ piece D e ≠ piece D f

def payments : Scores G o := fun v a c =>
  flag (crosses D (edge G o v a) (edge G o v c))

theorem valid (v : Vertex n) : Local.Valid (payments D G o v) where
  diag j := by simp [payments,crosses,flag]
  bounds _ _ := ⟨flag_nonneg _,flag_le _⟩

theorem marked_full {e : Edge n L} (h : marked D G o e) :
    e.1 = i+1 ∧ (piece D e).val < m := by
  obtain ⟨t,rfl,_⟩ := h
  exact ⟨rfl,(full D G t).isLt⟩

end B
end Indep

