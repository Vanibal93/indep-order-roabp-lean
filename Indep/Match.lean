module
public import Indep.Base
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Matching
open Fintype Equiv

/-- The minority owner subset, then its injection into the majority.
At a tie designate X as the first side. -/
abbrev Small (d r : ℕ) := {s : Finset (Fin d) // s.card = r}
abbrev Big {d r : ℕ} (s : Small d r) := {x : Fin d // x ∉ s.val}
abbrev Direct (d r : ℕ) := Σ s : Small d r, ↥s.val ↪ Big s
variable {d r : ℕ}

abbrev Extra (t : Direct d r) := {x : Big t.1 // x ∉ Set.range t.2}
abbrev Pos (d r : ℕ) := Fin r ⊕ Fin r ⊕ Fin (d-2*r)
abbrev Shuffle (d r : ℕ) := (Pos d r ≃ Fin d) × Bits r
abbrev Ways (t : Direct d r) :=
  (Fin r ≃ ↥t.1.val) × (Fin (d-2*r) ≃ Extra t) × Bits r

theorem card_small (s : Small d r) : Fintype.card ↥s.val = r := by
  rw [Fintype.card_coe, s.property]
theorem card_big (s : Small d r) : Fintype.card (Big s) = d-r := by
  rw [Fintype.card_subtype_compl (fun x => x ∈ s.val), Fintype.card_fin]
  exact congrArg (d - ·) (card_small s)
theorem card_extra (t : Direct d r) : Fintype.card (Extra t) = d-2*r := by
  rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range t.2), card_big,
    Fintype.card_range t.2, card_small]
  omega
theorem card_direct : Fintype.card (Direct d r) = d.choose r * (d-r).descFactorial r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_embedding_eq, card_small, card_big, sum_const,
    card_univ, smul_eq_mul, Small, Fintype.card_finset_len, Fintype.card_fin]

/-- Two fixed slots per pair. Their physical order is immaterial to
a uniform shuffle. The same coin swaps the two ends of each pair. -/
def flip (d : ℕ) (c : Bits r) : Pos d r → Pos d r
  | .inl i => if c i then .inr (.inl i) else .inl i
  | .inr (.inl i) => if c i then .inl i else .inr (.inl i)
  | .inr (.inr i) => .inr (.inr i)

theorem flip_inv (d : ℕ) (c : Bits r) : Function.Involutive (flip d c) := by
  rintro (i|i|i)
  · cases h : c i <;> simp [flip,h]
  · cases h : c i <;> simp [flip,h]
  · rfl

def swaps (d : ℕ) (c : Bits r) : Equiv.Perm (Pos d r) :=
  ⟨flip d c, flip d c, flip_inv d c, flip_inv d c⟩

/-- Label first and second ends by the same enumeration, then enumerate
all unused majority elements. This describes exactly one ordered shuffle. -/
def arrange (t : Direct d r) (a : Fin r ≃ ↥t.1.val)
    (b : Fin (d-2*r) ≃ Extra t) : Pos d r ≃ Fin d :=
  (sumCongr a ((sumCongr (a.trans (Equiv.ofInjective _ t.2.injective)) b).trans
    (sumCompl (fun x => x ∈ Set.range t.2)))).trans (sumCompl (fun x => x ∈ t.1.val))

def pack (t : Direct d r) (p : Ways t) : Shuffle d r :=
  ((swaps d p.2.2).trans (arrange t p.1 p.2.1), p.2.2)

theorem pack_recover (t : Direct d r) (p : Ways t) (x : Pos d r) :
    (pack t p).1 (flip d p.2.2 x) = arrange t p.1 p.2.1 x :=
  congrArg (arrange t p.1 p.2.1) (flip_inv d p.2.2 x)

theorem pack_injective (t : Direct d r) : Function.Injective (pack t) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have hc : c = c' := congrArg Prod.snd h
  subst c'
  have e (x) : arrange t a b x = arrange t a' b' x := by
    exact (pack_recover t (a,b,c) x).symm.trans
      ((congrArg (fun z : Shuffle d r => z.1 (flip d c x)) h).trans (pack_recover t (a',b',c) x))
  have ha : a = a' := by
    apply Equiv.ext; intro i; apply Subtype.ext
    simpa [arrange] using e (.inl i)
  have hb : b = b' := by
    apply Equiv.ext; intro j; apply Subtype.ext; apply Subtype.ext
    simpa [arrange] using e (.inr (.inr j))
  rw [ha,hb]

theorem card_ways (t : Direct d r) :
    Fintype.card (Ways t) = r.factorial * ((d-2*r).factorial * 2^r) := by
  let a := Fintype.equivFinOfCardEq (card_small t.1)
  let b := Fintype.equivFinOfCardEq (card_extra t)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_equiv a.symm,
    Fintype.card_equiv b.symm, card_bits, Fintype.card_fin, Fintype.card_fin]

theorem card_shuffle (hr : 2*r ≤ d) :
    Fintype.card (Shuffle d r) = d.factorial * 2^r := by
  have hc : Fintype.card (Pos d r) = d := by simp [Pos]; omega
  rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivFinOfCardEq hc), hc, card_bits]

theorem fiber_count (t : Direct d r) :
    Fintype.card (Set.range (pack t)) = r.factorial * ((d-2*r).factorial * 2^r) :=
  (Fintype.card_congr (Equiv.ofInjective _ (pack_injective t))).symm.trans (card_ways t)

theorem count_identity (hr : 2*r ≤ d) :
    Fintype.card (Direct d r) * (r.factorial * (d-2*r).factorial) = d.factorial := by
  rw [card_direct, show d-2*r = d-r-r by omega]
  have e := Nat.factorial_mul_descFactorial (show r ≤ d-r by omega)
  calc
    _ = d.choose r * r.factorial * ((d-r-r).factorial * (d-r).descFactorial r) := by ring
    _ = _ := by rw [e, Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ d)]

/-- Probability of each oriented match and its prescribed majority leftovers.
The conditional sample spaces are finite uniform spaces. -/
theorem matching_law (k : ℕ) (hk : k ≤ d) (hr : r = min k (d-k)) (t : Direct d r) :
    (1 : ℝ) / Fintype.card (Direct d r) =
      (r.factorial : ℝ) * (d-2*r).factorial / d.factorial ∧
    (Fintype.card (Set.range (pack t)) : ℝ) / Fintype.card (Shuffle d r) =
      (r.factorial : ℝ) * (d-2*r).factorial / d.factorial := by
  have h : 2*r ≤ d := by omega
  have hc := count_identity h
  have hpos : 0 < Fintype.card (Direct d r) := Fintype.card_pos_iff.mpr ⟨t⟩
  have hd := Nat.factorial_pos d
  rw [fiber_count, card_shuffle h]
  push_cast
  constructor
  · apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul, mul_comm _ (Fintype.card (Direct d r) : ℝ)]
    exact_mod_cast hc.symm
  · apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring


theorem unpack_first (t : Direct d r) (p : Ways t) (i : Fin r) :
    (pack t p).1 (flip d (pack t p).2 (.inl i)) = (p.1 i).val := by
  simpa [arrange,pack] using pack_recover t p (.inl i)

theorem unpack_second (t : Direct d r) (p : Ways t) (i : Fin r) :
    (pack t p).1 (flip d (pack t p).2 (.inr (.inl i))) = (t.2 (p.1 i)).val := by
  simpa [arrange,pack] using pack_recover t p (.inr (.inl i))

theorem recover_set (t : Direct d r) (p : Ways t) (x : Fin d) :
    x ∈ t.1.val ↔ ∃ i, (pack t p).1 (flip d (pack t p).2 (.inl i)) = x := by
  simp only [unpack_first]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := p.1.surjective ⟨x,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (p.1 i).property

def ensemble (u : Σ t : Direct d r, Ways t) : Shuffle d r := pack u.1 u.2

theorem event_unique (t t' : Direct d r) (p : Ways t) (p' : Ways t')
    (e : pack t p = pack t' p') : t = t' := by
  have e1 : t.1 = t'.1 := by
    apply Subtype.ext
    ext x
    rw [recover_set t p x, recover_set t' p' x, e]
  obtain ⟨s,f⟩ := t
  obtain ⟨s',g⟩ := t'
  change s = s' at e1
  subst s'
  have e2 : f = g := by
    apply Function.Embedding.ext
    intro x
    obtain ⟨i,rfl⟩ := p.1.surjective x
    have h := unpack_first ⟨s,f⟩ p i
    rw [e,unpack_first] at h
    have pair := unpack_second ⟨s,f⟩ p i
    rw [e,unpack_second] at pair
    have hi : p'.1 i = p.1 i := Subtype.ext h
    rw [hi] at pair
    exact Subtype.ext pair.symm
  rw [e2]

/-- Every shuffle and coin assignment has exactly one decomposition.
This prevents counting overlapping fibers or omitting samples. -/
theorem shuffle_partition (hr : 2*r ≤ d) :
    Function.Bijective (ensemble (d := d) (r := r)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨t,p⟩ ⟨t',p'⟩ h
    change pack t p = pack t' p' at h
    have := event_unique t t' p p' h
    subst t'
    rw [pack_injective t h]
  · rw [Fintype.card_sigma, card_shuffle hr]
    simp only [card_ways, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← mul_assoc r.factorial, ← mul_assoc, count_identity hr]

end Matching
end Indep
