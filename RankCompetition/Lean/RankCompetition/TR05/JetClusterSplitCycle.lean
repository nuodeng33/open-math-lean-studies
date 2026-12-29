module

public import RankCompetition.TR05.JetClusterSplitBuild

/-!
Each cyclic load controls one unsplit row and two smaller receiving blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split
open Duo
variable {q h k l L M : ℕ}

theorem small_carry (hq : 1 ≤ q) (hh : 2*q ≤ h)
    (hk : k < c) (hl : l < c) : carry c h q k l + 1 ≤ h-1 := by
  have hu := Nat.mul_lt_mul_of_pos_left hk (by omega : 0 < 2*q-1)
  have hv := Nat.mul_le_mul_left (h-2*q) hl.le
  have ht : (2*q-1)+(h-2*q)=h-1 := by omega
  refine show carry c h q k l < h-1 from ?_
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < c)).mpr
  rw [← ht,add_mul]
  omega

theorem cyclic (ha : 2*q+2 ≤ a) (hb : 3*q+2 ≤ b)
    (hc : 3 ≤ c) (hq : L+M+2 ≤ q)
    (hl : a+b-3 < (L+1)^2) (hm : L < M^2+M)
    (hr : r*(a+b+c-2) ≤ a*b*c) (hlo : q*c ≤ r) (hhi : r < (q+1)*c) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin c) T), D.Ready a b r := by
  let h := a+b-2
  have hh : 2*q ≤ h := by unfold h;omega
  have he : h+2=a+b := by unfold h;omega
  have ht : r*(h+c) ≤ a*b*c := by rw [show h+c=a+b+c-2 by omega];exact hr
  let f := Duo.turn hc
  let w (i : Fin c) := carry c h q (Duo.residue r (f i)) (Duo.residue r (f (f i))) + 1
  have bound (i : Fin c) : w i < (L+1)^2 := by
    apply lt_of_le_of_lt _ hl
    rw [show a+b-3 = h-1 by omega]
    exact small_carry (c:=c) (by omega) hh (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  choose l m h₁ h₂ h₃ h₄ h₅ using fun i => two (Nat.succ_pos _) (bound i) hm
  let D : Blocks (Fin c) q := ⟨f,load q r,l,m,load_cases _ _,h₁,fun i => by
    have := h₂ i
    have := h₃ i
    omega⟩
  have : Nonempty (Fin c) := ⟨⟨0,by omega⟩⟩
  apply D.ready ha hb (Duo.distinct hc) (Duo.period hc) (Duo.load_sum hc hlo hhi)
  intro i
  have hz (j) : c*load q r j + Duo.residue r j = r+Duo.residue r (f j) := Duo.step hc hlo hhi j
  have hu := Duo.account (by omega : 1 ≤ q) hh (by omega) hlo ht (hz (f i)) (hz (f (f i)))
  have ht' : D.n (D.dst i) ≤ q+1 := by have := D.len (D.dst i);omega
  have hl' : q+1 ≤ r := by have := (Nat.mul_le_mul_left q hc).trans hlo;omega
  apply Split.pay (by omega : 1 ≤ q) (by omega) (by omega) he
    (D.len (D.f i)) (D.len (D.dst i)) hh (by omega) (y:=w (f i))
  · change r+q+(2*q-1)*load q r (f i)+(h-2*q)*load q r (f (f i))+
      (l i^2+m i^2) ≤ a*b+w (f i)
    have := h₄ i
    unfold w at this ⊢
    omega
  have hx : w (f i)<D.square (D.f i)+D.l (D.f i)+D.m (D.f i) := by
    change w (f i)<l (f i)^2+m (f i)^2+l (f i)+m (f i)
    exact (h₅ (f i)).trans_eq (by ring)
  have ht'' := D.len (D.f i)
  dsimp only [D,w,Blocks.charge,Blocks.square] at hx ht'' ⊢
  omega

end Split

end Cluster

end RankCompetition.TR05.Jet
