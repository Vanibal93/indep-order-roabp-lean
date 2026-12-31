module
public import Indep.Counted


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

namespace Law
open Matching
variable {k : ℕ} (x : Bits k)
def slotMap : Pos k (pairsAt x) → Fin k
  | .inl i => pos x i false
  | .inr (.inl i) => pos x i true
  | .inr (.inr j) => ⟨2*pairsAt x + j.val, by omega⟩

theorem slot_bijective : Function.Bijective (slotMap x) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have h := twice_pairs x
  constructor
  · rintro (i|i|i) (j|j|j) he <;> have hv := congrArg Fin.val he <;>
      simp only [slotMap,pos,Bool.toNat_true,Bool.toNat_false] at hv <;>
      first | solve | omega | congr 1; omega | congr 2; omega
  · simp [Pos]
    omega

def physical : Pos k (pairsAt x) ≃ Fin k := Equiv.ofBijective _ (slot_bijective x)
def firstIsX : Bool := decide (numBits x true ≤ numBits x false)
def swapBits : Equiv.Perm (Bits (pairsAt x)) where
  toFun w i := flipIf (firstIsX x) (w i)
  invFun w i := flipIf (firstIsX x) (w i)
  left_inv w := by funext i; cases firstIsX x <;> simp [flipIf]
  right_inv w := by funext i; cases firstIsX x <;> simp [flipIf]

abbrev Toss := Equiv.Perm (Fin k) × Bits (pairsAt x)
def adjust : Toss x ≃ Shuffle k (pairsAt x) :=
  Equiv.prodCongr (Equiv.equivCongr (physical x).symm (Equiv.refl _)) (swapBits x)

abbrev Results := Σ t : Direct k (pairsAt x), Ways t
def decode : Toss x ≃ Results x :=
  (adjust x).trans (Equiv.ofBijective _ (shuffle_partition (twice_pairs x))).symm

theorem decode_eq (p : Toss x) : pack (decode x p).1 (decode x p).2 = adjust x p :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ (shuffle_partition (twice_pairs x))) _

theorem paired_positions (p : Toss x) (i : Fin (pairsAt x)) :
    let t := decode x p
    let b := flipIf (firstIsX x) (p.2 i)
    p.1 (pos x i b) = (t.2.1 i).val ∧
    p.1 (pos x i (!b)) = (t.1.2 (t.2.1 i)).val := by
  have ha := unpack_first (decode x p).1 (decode x p).2 i
  have hb := unpack_second (decode x p).1 (decode x p).2 i
  rw [decode_eq] at ha hb
  change p.1 (physical x (flip k (swapBits x p.2) (.inl i))) = _ at ha
  change p.1 (physical x (flip k (swapBits x p.2) (.inr (.inl i)))) = _ at hb
  change p.1 (pos x i (swapBits x p.2 i)) = _ ∧ p.1 (pos x i (!(swapBits x p.2 i))) = _
  cases he : swapBits x p.2 i <;> simp only [Matching.flip,he,Bool.false_eq_true,↓reduceIte] at ha hb <;>
    exact ⟨ha,hb⟩

theorem leftovers (p : Toss x) (i : Fin (k - 2*pairsAt x)) :
    p.1 (slotMap x (.inr (.inr i))) = ((decode x p).2.2.1 i).val.val := by
  have h := pack_recover (decode x p).1 (decode x p).2 (.inr (.inr i))
  rw [decode_eq] at h
  exact h

theorem range_mass {X : Type} [Fintype X] (s : Set X) [Fintype s] :
    chance (fun t => t ∈ s) = (Fintype.card s:ℝ) / Fintype.card X := by
  classical
  unfold chance avg
  rw [Fintype.card_subtype,card_filter,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h]

theorem outcome_mass (t : Direct k (pairsAt x)) :
    chance (fun p : Toss x => (decode x p).1 = t) =
      (1:ℝ)/Fintype.card (Direct k (pairsAt x)) := by
  have eq (p : Toss x) : (decode x p).1 = t ↔ adjust x p ∈ Set.range (pack t) := by
    constructor
    · rintro rfl; exact ⟨_,decode_eq x p⟩
    · rintro ⟨w,hw⟩
      exact event_unique _ _ _ _ ((decode_eq x p).trans hw.symm)
  have hs := split_count x
  have h := matching_law (r := pairsAt x) (numBits x true) (by omega : numBits x true ≤ k)
    (by unfold pairsAt; omega) t
  rw [← h.1.symm, ← h.2]
  have ha : chance (fun p : Toss x => (decode x p).1 = t) =
      avg (fun p => flag (adjust x p ∈ Set.range (pack t))) := by
    unfold chance flag
    congr 1
    funext p
    by_cases he : (decode x p).1 = t
    · rw [ite_eq_left he,ite_eq_left ((eq p).mp he)]
    · rw [ite_eq_right he,ite_eq_right (mt (eq p).mpr he)]
  rw [ha,avg_equiv (adjust x) (fun z => flag (z ∈ Set.range (pack t)))]
  exact range_mass _

variable {n L : ℕ} {K : ℝ} (G : Cycle n L K) (o : Owners n L)
    (x : Sides G o) (π : Shuffles G o) (s : Tickets G o x → Bool)

def jointDecode : (Shuffles G o × (Tickets G o x → Bool)) ≃ (∀ v, Results (x v)) :=
  let e : (Shuffles G o × (Tickets G o x → Bool)) ≃ (∀ v, Toss (x v)) := {
    toFun := fun z v => (z.1 v,fun j => z.2 ⟨v,j⟩)
    invFun := fun y => (fun v => (y v).1,fun p => (y p.1).2 p.2)
    left_inv := by intro p; rfl
    right_inv := by intro y; rfl }
  e.trans (Equiv.piCongrRight (fun v => decode (x v)))

theorem independent_matching_law (f : (∀ v, Results (x v)) → ℝ) :
    avg (fun π => avg (fun s => f (jointDecode G o x (π,s)))) = avg f := by
  rw [avg_joint]
  exact avg_equiv (jointDecode G o x) f


def minority (i : Bits k) : Finset (Fin k) := univ.filter (fun j => i j = firstIsX i)

theorem minority_card (i : Bits k) : (minority i).card = pairsAt i := by
  unfold minority firstIsX pairsAt
  by_cases h : numBits i true ≤ numBits i false
  · rw [min_eq_left h,decide_eq_true h]
    rfl
  · rw [min_eq_right (le_of_not_ge h),decide_eq_false h]
    rfl

abbrev atCount (d r : ℕ) := {i : Bits d // numBits i true = r}

def chooseSmall (d r : ℕ) (w : atCount d r) : Small d (min r (d-r)) :=
  ⟨minority w.val,by
    have he := split_count w.val
    have hh := w.property
    rw [minority_card,pairsAt]
    omega⟩

theorem small_inj (d r : ℕ) : Function.Injective (chooseSmall d r) := by
  intro w z eq
  have hs : minority w.val = minority z.val := congrArg Subtype.val eq
  have he : firstIsX w.val = firstIsX z.val := by
    have h1 := split_count w.val
    have h2 := split_count z.val
    have h3 := w.property
    have h4 := z.property
    unfold firstIsX
    rw [show numBits w.val false = numBits z.val false by omega,h3,h4]
  apply Subtype.ext
  funext j
  have hh : j ∈ minority w.val ↔ j ∈ minority z.val := by rw [hs]
  simp only [minority,mem_filter,mem_univ,true_and,he] at hh
  cases hw : w.val j <;> cases hz : z.val j <;> cases hx : firstIsX z.val <;> simp_all

theorem small_surj (d r : ℕ) (hr : r ≤ d) : Function.Surjective (chooseSmall d r) := by
  intro s
  let f : Bits d := fun j => decide (j ∈ s.val)
  have h : numBits f true = min r (d-r) := by
    simpa [numBits,f] using s.property
  by_cases hm : r ≤ d-r
  · rw [min_eq_left hm] at h
    have hp : firstIsX f = true := decide_eq_true (by have := split_count f; omega)
    refine ⟨⟨f,h⟩,Subtype.ext ?_⟩
    change minority f = s.val
    ext
    simp [minority,hp,f]
  · rw [min_eq_right (le_of_not_ge hm)] at h
    let g : Bits d := fun j => !(f j)
    have he : numBits g false = d-r := by
      unfold numBits at *
      simpa [g] using h
    have hg : numBits g true = r := by have := split_count g; omega
    have hp : firstIsX g = false := decide_eq_false (by omega)
    refine ⟨⟨g,hg⟩,Subtype.ext ?_⟩
    change minority g = s.val
    ext
    simp [minority,hp,g,f]

def sideSubset (d r : ℕ) (hr : r ≤ d) : atCount d r ≃ Small d (min r (d-r)) :=
  Equiv.ofBijective _ ⟨small_inj _ _,small_surj _ _ hr⟩

theorem direct_probability (x : Bits k) (t : Direct k (pairsAt x)) :
    chance (fun p : Toss x => (decode x p).1 = t) =
      (1:ℝ)/Fintype.card (Small k (pairsAt x)) *
      (1 / Fintype.card (↥t.1.val ↪ Big t.1)) := by
  rw [outcome_mass,card_direct,Fintype.card_embedding_eq,card_big,card_small]
  simp only [Matching.Small,Fintype.card_finset_len,Fintype.card_fin,Nat.cast_mul,one_div,mul_inv]

theorem local_pair (v : Vertex n) (i : Fin (pairsAt (x v))) :
    let t := jointDecode G o x (π,s) v
    let b := flipIf (firstIsX (x v)) (s ⟨v,i⟩)
    rawEnd G o x π ⟨v,i⟩ b = edge G o v (t.2.1 i).val ∧
    rawEnd G o x π ⟨v,i⟩ (!b) = edge G o v (t.1.2 (t.2.1 i)).val := by
  have hh := paired_positions (x v) (π v,fun j => s ⟨v,j⟩) i
  exact ⟨congrArg (edge G o v) hh.1,congrArg (edge G o v) hh.2⟩

end Law

end B
end Indep

