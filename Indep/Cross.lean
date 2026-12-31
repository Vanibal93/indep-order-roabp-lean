module
public import Indep.Sign

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace Cut
variable {m : ℕ} {E : Type} [Fintype E] (a b : E → Fin m)

def fiber (c : Fin m → Bool) (j : Fin m) :=
  (cross a b c).filter (fun e => left a b c e = j)

def enumerate (c : Fin m → Bool) (j : Fin m) :
    Fin (degree a b c j) ≃ ↥(fiber a b c j) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (fiber a b c j))).symm

def index (c : Fin m → Bool) (S : Finset (Fin m)) :
    (Σ j : ↥S, Fin (degree a b c j.val)) ↪ E where
  toFun p := (enumerate a b c p.1.val p.2).val
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change (enumerate a b c i.val x).val = (enumerate a b c j.val y).val at h
    have h1 := (mem_filter.mp (enumerate a b c i.val x).property).2
    have h2 := (mem_filter.mp (enumerate a b c j.val y).property).2
    rw [h] at h1
    have hij : i = j := Subtype.ext (h1.symm.trans h2)
    subst j
    rw [(enumerate a b c i.val).injective (Subtype.ext h)]

/-- Crossing signs are measured at their left endpoint. The unused randomness
may also affect the shift. Nothing here conditions on a retained sign. -/
theorem cut_tail {P : Type} [Fintype P] (coin : E ↪ P)
    (B : ℕ) (hB : 0 < B) (hne : ∀ e, a e ≠ b e)
    (size : m * B ≤ 3072 * Fintype.card E)
    (cap : ∀ c j, degree a b c j ≤ B) :
    ∃ (c : Fin m → Bool) (S : Finset (Fin m)),
      Fintype.card E ≤ 2 * (cross a b c).card ∧
      m ≤ 12288 * S.card ∧
      (∀ j ∈ S, c j = true ∧ B ≤ 12288 * degree a b c j) ∧
      ∀ shift : ({p : P // p ∉ Set.range ((index a b c S).trans coin)} → Bool) → ↥S → ℝ,
        chance (fun w : P → Bool =>
          ∑ j : ↥S, |shift (fun p => w p.val) j +
            (∑ e ∈ fiber a b c j.val, if w (coin e) then (1:ℝ) else -1)| <
            rho * m * Real.sqrt (B:ℝ)) ≤ Real.exp (-eta * m / 96) := by
  obtain ⟨c,hc⟩ := half a b hne
  let S := univ.filter (fun j => B ≤ 12288 * degree a b c j)
  have large : m ≤ 12288 * S.card := by
    apply many hB _ (cap c)
    rw [left_count]
    nlinarith
  have high (j : ↥S) : B ≤ 12288 * degree a b c j.val := (mem_filter.mp j.property).2
  refine ⟨c,S,hc,large,?_,?_⟩
  · intro j hj
    have hj' := high ⟨j,hj⟩
    exact ⟨on_left a b c (by dsimp at hj'; omega),hj'⟩
  intro shift
  let k (j : ↥S) := degree a b c j.val
  let use := (index a b c S).trans coin
  have eq (w : P → Bool) (j : ↥S) :
      (∑ e ∈ fiber a b c j.val, if w (coin e) then (1:ℝ) else -1) =
        signSum (k := k j) (fun i => w (use ⟨j,i⟩)) := by
    rw [← Finset.sum_attach]
    exact ((enumerate a b c j.val).sum_comp
      (fun e => if w (coin e.val) then (1:ℝ) else -1)).symm
  simp only [eq]
  exact exposed_sign_tail m B k use shift hB (by simpa using large) high

end Cut
end Indep
