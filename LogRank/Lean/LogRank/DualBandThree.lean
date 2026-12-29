module

public import LogRank.DualBandMenu

/-! Three fixed hyperplanes cover every bit vector exactly. This holds with no assumption on the row distribution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

def linear (i j : Y) (a : ℝ) : (Y → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v i+a*v j
  map_add' _ _ := by simp only [Pi.add_apply];ring
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem on_plane {w : Y → Bool} {L : (Y → ℝ) →ₗ[ℝ] ℝ}
    (he : L (bit w) = 0) : Fits L.ker w 0 :=
  ⟨bit w,LinearMap.mem_ker.mpr he,fun i => by simp [bit]⟩

variable [Fintype X] [Fintype Y]

theorem three (f : X → Y → Bool) (hn : 2 ≤ Fintype.card Y) (hd : Fintype.card Y ≤ d+1) :
    freeMenuError f d 3 = 0 := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2) ≤ Fintype.card Y by simpa using hn)
  let i := p 0
  let j := p 1
  have hn : i ≠ j := fun he => (by decide : (0 : Fin 2) ≠ 1) (p.injective he)
  let u (y : Y) : ℝ := if y = i then 1 else 0
  let v (y : Y) : ℝ := if y = j then 1 else 0
  let A : FreeIndex Y d := ⟨(linear i j 0).ker,by
    have h := proper (L := linear i j 0) (e := u) (by simp [linear,u])
    omega⟩
  let B : FreeIndex Y d := ⟨(linear j i 0).ker,by
    have h := proper (L := linear j i 0) (e := v) (by simp [linear,v])
    omega⟩
  let C : FreeIndex Y d := ⟨(linear i j (-1)).ker,by
    have h := proper (L := linear i j (-1)) (e := u) (by simp [linear,u,hn.symm])
    omega⟩
  apply le_antisymm _ (freeMenu_nonneg _ _ (by decide))
  refine via le_rfl {A,B,C} (insert_nonempty ..) ((card_insert_le ..).trans ?_) ?_
  · have := card_insert_le B {C}
    rw [card_singleton] at this
    omega
  intro w
  by_cases hi : w i = true
  · by_cases hj : w j = true
    · exact ⟨C,by simp,on_plane (L := linear i j (-1)) (by simp [linear,bit,hi,hj])⟩
    exact ⟨B,by simp,on_plane (L := linear j i 0) (by simp [linear,bit,hj])⟩
  exact ⟨A,by simp,on_plane (L := linear i j 0) (by simp [linear,bit,hi])⟩

end LogRank.DualBand
