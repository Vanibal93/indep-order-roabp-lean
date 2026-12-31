module
public import Indep.Positions


@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Indep

namespace B
open Graph

variable {n L m b : ℕ} {K : ℝ} {i : Fin 3} {A : ABP n L}
    (D : CutOrder A (i+1) b m)
variable (G : Cycle n L K) (o : Owners n L)
def shore (G : Cycle n L K) (c : Fin 3) (b : Bool) :=
  if b then (G.link c).right else (G.link c).left

def part (v : Vertex n) (j : Fin (d G o v)) := piece D (edge G o v j)

theorem shore_uniq (e f : Fin (n*L)) (u : Bool)
    (h : owner G o (i+1,f) = endpoint G (i+1,e) u) :
    shore G (i+1) u f = (endpoint G (i+1,e) u).2 := by
  unfold owner at h
  have hh : o (i+1,f) = u := by
    have hh := congrArg Prod.fst h
    have ht : i+1 ≠ i+1+1 := (by decide : ∀ j : Fin 3, j+1 ≠ j+1+1) i
    cases he : o (i+1,f) <;> cases u <;> simp_all [endpoint]
  rw [hh] at h
  cases u <;> exact congrArg Prod.snd h

theorem enough_light (v : Vertex n) (j : Fin (d G o v)) (hj : j ∈ lightSet D G o v) :
    16*((lightSet D G o v).filter (fun k => part D G o v k = part D G o v j)).card < L := by
  obtain ⟨t,ht,hs⟩ := (mem_filter.mp hj).2
  change (i+1,t.val) = edge G o v j at ht
  let a := o (i+1,t.val)
  have hv : endpoint G (i+1,t.val) a = v :=
    (congrArg (owner G o) ht).trans (owned_by G o v j)
  have hli : v.2 ∉ heavy (block D (full D G t)) (shore G (i+1) a) := by
    have hh : (endpoint G (i+1,t.val) a).2 ∉ heavy (block D (full D G t)) (shore G (i+1) a) := by
      change lightAt G (i+1) (block D (full D G t)) t.val a at hs
      cases he : a <;> simp [he,endpoint,shore,lightAt] at hs ⊢ <;> exact hs
    rwa [hv] at hh
  simp only [heavy,mem_filter,mem_univ,true_and,not_le] at hli
  apply lt_of_le_of_lt _ hli
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun k => (edge G o v k).2)
  · intro k hk
    obtain ⟨ha,hp⟩ := mem_filter.mp hk
    obtain ⟨r,hr,_⟩ := (mem_filter.mp ha).2
    change (i+1,r.val) = edge G o v k at hr
    unfold part at hp
    rw [← ht,← hr,at_full D G t] at hp
    dsimp only
    rw [← hr]
    refine mem_filter.mpr ⟨(block_iff D _ _).mpr hp,?_⟩
    exact (shore_uniq (i := i) G o t.val r.val a
      ((congrArg (owner G o) hr).trans ((owned_by G o v k).trans hv.symm))).trans (congrArg Prod.snd hv)
  · intro k hk l hl he
    have hk' := (marked_full D G o (mem_filter.mp (mem_filter.mp hk).1).2).1
    have hl' := (marked_full D G o (mem_filter.mp (mem_filter.mp hl).1).2).1
    exact edge_inj G o v (Prod.ext (hk'.trans hl'.symm) he)

theorem no_opposite (v : Vertex n) (hc : v.1 = i) : lightSet D G o v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hn := (marked_full D G o (mem_filter.mp hj).2).1
  have hh := (congrArg Prod.fst (owned_by G o v j)).trans hc
  have h1 : i+1 ≠ i := (by decide : ∀ a : Fin 3, a+1 ≠ a) _
  have h2 : i+1+1 ≠ i := (by decide : ∀ a : Fin 3, a+1+1 ≠ a) _
  unfold owner endpoint at hh
  split at hh <;> simp_all

theorem credit (v : Vertex n) :
    8*((lightSet D G o v).card : ℝ) ≤ 1024 * Local.mean (payments D G o v) +
      (if v.1 = i then 0 else (L:ℝ)) := by
  have h := vertex_credit (payments D G o v) (valid D G o v) (lightSet D G o v)
    (part D G o v) G.degree (owned_le G o v) (enough_light D G o v) (by
      intro a ha c hc hn
      have h1 := marked_full D G o (mem_filter.mp ha).2
      have h2 := marked_full D G o (mem_filter.mp hc).2
      have he : crosses D (edge G o v a) (edge G o v c) :=
        ⟨h1.1,h2.1,h1.2,h2.2,Ne.symm hn⟩
      simp [payments,flag,he])
  split
  · rename_i he
    rw [no_opposite D G o v he] at h ⊢
    simp only [card_empty,Nat.cast_zero] at h ⊢
    linarith
  · split at h
    · linarith [Nat.cast_nonneg (α := ℝ) L]
    · rename_i hl
      have ht : 8*((lightSet D G o v).card:ℝ) < L := by exact_mod_cast not_le.mp hl
      rw [Nat.cast_zero] at h
      linarith

theorem mean_Z (h : ownersOK D G o) :
    ((n*L:ℕ):ℝ)/1536 ≤ ∑ v, Local.mean (payments D G o v) := by
  have he : ∑ v : Vertex n, (if v.1 = i then 0 else (L:ℝ)) = 2*(n:ℝ)*L := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_three]
    match i with
    | 0 => simp; ring
    | 1 => simp; ring
    | 2 => simp; ring
  have ht := sum_le_sum (s := univ) (fun v _ => credit D G o v)
  rw [← mul_sum,sum_add_distrib,← mul_sum,he] at ht
  unfold ownersOK at h
  rw [Nat.cast_mul] at h ⊢
  linarith

theorem crossing_tail (h : ownersOK D G o) :
    avg (fun x => avg (fun π => flag (Z G o x π (payments D G o) < ((n*L:ℕ):ℝ)/3072))) ≤
      crossProb (n*L) :=
  shuffle_deviation G o (payments D G o) (valid D G o) (mean_Z D G o h)

end B
end Indep

