module

public import RankCompetition.TR05.JetClusterMidOddNumbers

/-!
Packets of pairs, triples and quadruples for the high-to-high sources.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

structure Packet where
  two : ℕ
  three : ℕ
  four : ℕ

namespace Packet

def mass (p : Packet) := 2*p.two+3*p.three+4*p.four
def gain (p : Packet) := 3*p.three+8*p.four
def cost (p : Packet) := p.two+4*p.three+9*p.four
def empty : Packet := ⟨0,0,0⟩
def pairs (z : ℕ) : Packet := ⟨z,0,0⟩

structure Good (A q s : ℕ) (p : Packet) : Prop where
  full : p.mass=q+1
  covers : s ≤ p.gain+2
  fits : p.cost ≤ q+(A-s)
  small : 2*A < 3*s → p.four = 0 ∧ 3*p.three ≤ s+3

end Packet

private theorem quartets (hq : 42 ≤ q) (hs : q-1 ≤ s) (hs' : 4*s ≤ 5*q+2) :
    ∃ p : Packet, p.mass=q+1 ∧ s ≤ p.gain+2 ∧ p.gain ≤ s-1 := by
  let D := s-2+((s-2)+(q+1))%2
  have hd : s-2 ≤ D ∧ D ≤ s-1 ∧ (D+(q+1))%2=0 := by
    unfold D
    omega
  let w := (D-(q+1)+3)/4
  let z := w+(2*D+2*w)%3
  have hz : 8*z ≤ D ∧ D ≤ q+1+4*z ∧ (D-8*z)%3=0 := by
    unfold z w
    omega
  let v := (D-8*z)/3
  have hv : D = 8*z+3*v := by unfold v; omega
  let u := (q+1-4*z-3*v)/2
  have hu : 2*u+3*v+4*z=q+1 := by unfold u; omega
  exact ⟨⟨u,v,z⟩,hu,by simp only [Packet.gain]; omega⟩

theorem Bounds.pack (H : Bounds A q s) : ∃ p : Packet, p.Good A q s := by
  have hq := H.hq
  have ha := H.ha
  have hb := H.hab
  have hm := H.small
  have hs := H.pos
  have ht := H.count
  have hd := H.dense
  let y := s/3+((q+1)+(s/3))%2
  have hy : s ≤ 3*y+2 ∧ 3*y ≤ s+3 ∧ (q+1+3*y)%2=0 := by
    unfold y
    omega
  by_cases he : 3*y ≤ q+1
  · let u := (q+1-3*y)/2
    have hu : 2*u+3*y=q+1 := by unfold u; omega
    refine ⟨⟨u,y,0⟩,?_,?_,?_,?_⟩
    · simp [Packet.mass,hu]
    · simp [Packet.gain,hy.1]
    · simp only [Packet.cost]
      by_cases h : s < 18 <;> omega
    · exact fun _ => ⟨rfl,hy.2.1⟩
  obtain ⟨p,hp,hl,hu⟩ := quartets hq (by omega : q-1 ≤ s) (by omega)
  refine ⟨p,hp,hl,?_,?_⟩
  · unfold Packet.gain at hu
    unfold Packet.mass at hp
    unfold Packet.cost
    omega
  · intro h
    have := hd h
    omega

end RankCompetition.TR05.Jet.Cluster.MidOdd
