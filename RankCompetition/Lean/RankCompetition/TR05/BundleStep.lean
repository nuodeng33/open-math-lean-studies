module

public import RankCompetition.TR05.BundleBudget

/-!
Retain the original total parameter count when a mode is removed.
An inequality with a strict lower rounding endpoint is invariant
under the successive divisions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {s k v h c M j q : ℕ}

def Window (s M k : ℕ) := 0 < k ∧ 2*s*(k-1) < M

theorem Window.strip (hc : 0 < c) (hw : Window s (c*M) k) :
    ∃ v, k ≤ c*v ∧ Window s M v := by
  obtain ⟨h₁,h₂⟩ := div_ceil k c hw.1 hc
  refine ⟨(k-1)/c+1,h₂,Nat.succ_pos _,?_⟩
  rw [Nat.add_sub_cancel]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
  have h := (Nat.mul_le_mul_left (2*s)
    (show c*((k-1)/c) ≤ k-1 by omega)).trans_lt hw.2
  rw [mul_left_comm] at h
  exact h

theorem row_charge (hs : 0 < s) (hh : 0 < h)
    (hw : Window s (c*M) k) (hv : Window s M v)
    (hm : (2*c+2*h-1)*M + (2*h+1)*(2*s-1) ≤ 2*s*M) :
    k*2 + v*(2*h-1) ≤ M := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*s by omega)
  obtain ⟨k,rfl⟩ : ∃ u, k=u+1 := ⟨k-1,by have := hw.1;omega⟩
  obtain ⟨v,rfl⟩ : ∃ u, v=u+1 := ⟨v-1,by have := hv.1;omega⟩
  have h₁ := hw.2
  have h₂ := hv.2
  obtain ⟨h,rfl⟩ : ∃ u,h=u+1 := ⟨h-1,by omega⟩
  obtain ⟨s,rfl⟩ : ∃ u,s=u+1 := ⟨s-1,by omega⟩
  simp only [Nat.add_sub_cancel,show 2*c+2*(h+1)-1=2*c+2*h+1 by omega,
    show 2*(s+1)-1=2*s+1 by omega,show 2*(h+1)-1=2*h+1 by omega] at h₁ h₂ hm ⊢
  have h₃ := Nat.mul_le_mul_left (2*h+1) (show 2*(s+1)*v+1 ≤ M from h₂)
  nlinarith only [hm,h₁,h₃]

theorem spread (hc : 2 ≤ c) (hh : 0 < h) (hq : 0 < q)
    (hs : h+c+q*(c-1) ≤ s) (hb : h ≤ j*(c-1))
    (hp : (j+1+q)*(2*h+1) ≤ q*M) :
    (2*c+2*h-1)*M + (2*h+1)*(2*s-1) ≤ 2*s*M := by
  let g := s-(h+c)
  have h₀ : h+c+g = s := by unfold g;omega
  have h₁ : q*(c-1) ≤ g := by omega
  have h₂ := Nat.mul_le_mul_left q hb
  have h₃ := Nat.mul_le_mul_left j h₁
  have h₄ : q*(2*s-1) ≤ (j+1+q)*(2*g+1) := by
    have h₅ := congrArg (q * ·) (show 2*s-1 = 2*h+2*(c-1)+2*g+1 by omega)
    nlinarith only [h₅,h₂,h₃,h₁,Nat.zero_le j]
  have h₆ := Nat.mul_le_mul_right (2*h+1) h₄
  have h₇ := Nat.mul_le_mul_right (2*g+1) hp
  have he : (2*c+2*h-1)+(2*g+1) = 2*s := by omega
  calc
    _ ≤ (2*c+2*h-1)*M + (2*g+1)*M := by
      apply Nat.add_le_add_left
      apply le_of_mul_le_mul_left _ hq
      nlinarith only [h₆,h₇]
    _ = _ := by rw [← Nat.add_mul,he]

end RankCompetition.TR05.Bundles
