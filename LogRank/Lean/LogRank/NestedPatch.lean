module

public import LogRank.NestedBasic

/-! Cost of a common patch even when a quarter of the square is absent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}
variable {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
  {i : Fin r → X} {j : Fin r → Y} {w : Fin m → Z} {W : Words Z m}

def price (a : ℕ) := 16*a+24

theorem room (hn : n ≤ a) (ht : n = t+1) (hr : r ≤ 2^t)
    (hm : r+m ≤ 2^n) (hd : 3*2^n ≤ 4*(r+m))
    (hb : b ≤ 3*a+5+a*m) :
    reads t r < m ∧
    b + bill n t r ≤ (14*a+18)*(m-reads t r) := by
  subst n
  rw [pow_succ] at hm hd
  have he : 2*(m-reads t r) ≥ 2^t := by unfold reads;omega
  have hp : 0 < 2^t := by positivity
  refine ⟨by omega,?_⟩
  have h₁ := Nat.le_mul_of_pos_right (3*a+5) hp
  have h₂ := Nat.mul_le_mul_left a (show m ≤ 2^t*2 by omega)
  have h₃ := (bill_le (t+1) t r).trans
    (Nat.mul_le_mul_right _ (show t+(t+1)+5 ≤ 2*a+4 by omega))
  have h₄ := Nat.mul_le_mul_left (7*a+9) he
  rw [← mul_assoc,show (7*a+9)*2 = 14*a+18 by ring] at h₄
  refine le_trans ?_ h₄
  apply (Nat.add_le_add hb h₃).trans
  exact (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _).trans_eq (by ring)

variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]

theorem common (hij : ∀ v u, f (i v) (j u) = decide (v=u))
    (hw : PolygonXC.Width (bitMatrix f) r) (hn : t+1 ≤ a)
    (hm : r+m ≤ 2^(t+1)) (hd : 3*2^(t+1) ≤ 4*(r+m))
    (hb : b ≤ 3*a+5+a*m) (hW : Fintype.card Z^m ≤ 2^b*W.card)
    (hu : ∀ w ∈ W, Computes (table f i j l e w) (t+1)) :
    ∃ (R : Finset X) (C : Finset Y), Relay.Patch f R C (t+2) ∧
      Fintype.card Z ≤ 2^(14*a+18)*(univ.filter fun z => l z ∈ R ∧ e z ∈ C).card := by
  obtain ⟨p,hi⟩ := diag_frame hij hw
  let D := deck i l hm
  let E := deck j e hm
  have hx : Valid f D E univ univ (univ.image i) (univ.image j)
      D.labels E.labels W (t+1) := by
    intro w h
    exact ⟨⟨D.base_sub w,subset_univ _,Subset.rfl⟩,
      ⟨E.base_sub w,subset_univ _,Subset.rfl⟩,patched hm (hu w h)⟩
  have v := start_trace hW
  obtain ⟨w,hz⟩ := v.alive
  obtain ⟨hl,he,hp⟩ := hx w hz
  have hr := Tally.capacity (patch_in hp hl.lo he.lo)
  rw [p.core,hi] at hr
  obtain ⟨V,T,R,C,q,hc,hq⟩ := tree Z m (t+1) t p v.alive v.fixed hx
  rw [hi] at q
  obtain ⟨hreads,hbill⟩ := room hn rfl hr hm hd hb
  have hq' := v.trans q
  rw [zero_add] at hq'
  refine ⟨R,C,hc,volume hq' hreads hbill _ (fun w j k => mem_filter.mpr
    ⟨mem_univ _,(hq w j).1 (D.pos_mem w k),(hq w j).2 (E.pos_mem w k)⟩)⟩

end LogRank.Nested
