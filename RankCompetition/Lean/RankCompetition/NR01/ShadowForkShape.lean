module

public import RankCompetition.NR01.ShadowFork

/-!
# Admissible angular positions of the two edges of a rooted triangle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

variable {n : ℕ} (M : Picture n W b) (C : Wheel W b) {k l : I}

def Close (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 41) ∨ (a = 40 ∧ b = 41)

def Far (a b : ℕ) : Prop :=
  (a = 14 ∧ b = 28) ∨ (a = 12 ∧ b = 27) ∨
    (a = 15 ∧ b = 27) ∨ (a = 15 ∧ b = 30)

include M in
theorem shape (h : F.Fork x i j) (h0 : C.num x = 0)
    (ho : C.num (F.next x i) < C.num (F.next x j)) :
    Close (C.num (F.next x i)) (C.num (F.next x j)) ∨
      Far (C.num (F.next x i)) (C.num (F.next x j)) := by
  obtain ⟨P,hL,_,ha,hi,hj⟩ := F.rooted M C h
  have hA : F.add x i ∈ P.L := by rw [hL]; simp only [mem_insert]; tauto
  have hI : i ∈ P.L := by rw [hL]; simp
  have hJ : j ∈ P.L := by rw [hL]; simp
  have hp := C.num_inj.ne (F.linked h.left).ne
  have hp' : 0 < C.num (F.next x i) := by omega
  by_cases hq : P.touching C
  swap
  · right
    have he := P.spacings M F C hq hA hI hJ (by rw [ha]; exact h0)
      (by rw [hi]; exact hp') (by rw [hi,hj]; exact ho)
    rw [hi,hj] at he
    exact he
  left
  have ht := P.triangles M F C
  have hval (D : Wheel W b) : P.positions D =
      {D.num x,D.num (F.next x i),D.num (F.next x j)} := by
    unfold Packet.positions
    rw [hL]
    simp [ha,hi,hj]
  have hb := C.bound (F.next x j)
  by_cases h41 : C.num (F.next x j) = 41
  · by_cases h1 : C.num (F.next x i) = 1
    · exact Or.inr (Or.inl ⟨h1,h41⟩)
    have hn : 41 ∉ P.positions C.back := by
      rw [hval]
      simp only [Wheel.num_back,mem_insert,mem_singleton]
      omega
    have hz : 0 ∈ P.positions C.back := by
      rw [hval]
      simp only [Wheel.num_back,mem_insert,mem_singleton]
      omega
    have hsub := P.tight_prefix M F C.back ((P.touching_back C).mpr hq) hz hn
    have hc : C.back.num (F.next x i) ∈ P.positions C.back := by rw [hval]; simp
    rw [hsub,ht,mem_range,Wheel.num_back] at hc
    exact Or.inr (Or.inr ⟨by omega,h41⟩)
  have hn : 41 ∉ P.positions C := by
    rw [hval]
    simp only [mem_insert,mem_singleton]
    omega
  have hz : 0 ∈ P.positions C := by rw [hval,h0]; simp
  have hsub := P.tight_prefix M F C hq hz hn
  have hc : C.num (F.next x j) ∈ P.positions C := by rw [hval]; simp
  rw [hsub,ht,mem_range] at hc
  exact Or.inl ⟨by omega,by omega⟩

include M in
theorem arm_lower (h : F.Fork x i j) (hk : k ∈ active x.val)
    (h0 : C.num x = 0) (hi : C.num (F.next x i) = 1)
    (hj : C.num (F.next x j) = 2) (he : C.num (F.next x k) = 41) :
    22 ≤ C.num (F.next (F.next x i) k) := by
  obtain ⟨P,hL,hU,ha,hI,hJ⟩ := F.rooted M C h
  have hA : F.add x i ∈ P.L := by rw [hL]; simp
  have hi' : i ∈ P.L := by rw [hL]; simp
  have hj' : j ∈ P.L := by rw [hL]; simp
  have hkt : k ∈ P.T := by
    rw [Packet.T,hU,hL]
    refine mem_sdiff.mpr ⟨mem_insert_of_mem hk,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (e|e|e)
    · exact F.enters h.left (e ▸ hk)
    · rw [e,hi] at he
      omega
    rw [e,hj] at he
    omega
  have hnext (r : I) (hr : r ∈ P.L) : 3 ≤ C.num (F.next (P.v r) k) := by
    have hn := P.outside_positions F C hr hkt
    have hs : P.positions C = {0,1,2} := by
      unfold Packet.positions
      rw [hL]
      simp [ha,hI,hJ,h0,hi,hj]
    rw [hs,mem_insert,mem_insert,mem_singleton] at hn
    omega
  have hp := P.reverse_order F C hA hi' hkt (by rw [ha,hI,h0,hi]; decide)
    (by rw [ha,hI,he,hi]; decide)
  have hq := P.reverse_order F C hi' hj' hkt (by rw [hI,hJ,hi,hj]; decide)
    (by rw [hJ,hj]; exact hnext _ hi')
  have ht := P.residue M F C hA hi' hj' hkt
  rw [ha,h0,hI,hi,hJ,hj,he] at ht
  rw [ha,he,hI] at hp
  rw [hI,hJ] at hq
  have hh := hnext _ hj'
  rw [hJ] at hh
  have := FortyTwo.terminal hp hh hq ht
  omega

include M in
theorem center_obstruction (h : F.Fork x i j) (hk : k ∈ active x.val)
    (h0 : C.num x = 0) (hi : C.num (F.next x i) = 1)
    (hj : C.num (F.next x j) = 41)
    (hv : C.num (F.next x k) = 27 ∨ C.num (F.next x k) = 28)
    (hu : C.num (F.next (F.next x i) k) ≤ 8) : False := by
  obtain ⟨P,hL,hU,ha,hI,hJ⟩ := F.rooted M C h
  have hA : F.add x i ∈ P.L := by rw [hL]; simp
  have hi' : i ∈ P.L := by rw [hL]; simp
  have hj' : j ∈ P.L := by rw [hL]; simp
  have hkt : k ∈ P.T := by
    rw [Packet.T,hU,hL]
    refine mem_sdiff.mpr ⟨mem_insert_of_mem hk,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (e|e|e)
    · exact F.enters h.left (e ▸ hk)
    · rw [e] at hv
      omega
    rw [e] at hv
    omega
  let D := C.shift 41
  have hD (v : Points W b) : D.num v = (C.num v + 1) % 42 := by
    rw [show D = C.shift 41 from rfl,C.num_shift]
    change (C.num v + 42 - 41) % 42 = _
    omega
  have h1 : D.num (P.v j) = 0 := by rw [hJ,hD,hj]
  have h2 : D.num (P.v (F.add x i)) = 1 := by rw [ha,hD,h0]
  have h3 : D.num (P.v i) = 2 := by rw [hI,hD,hi]
  have hnext (r : I) (hr : r ∈ P.L) : 3 ≤ D.num (F.next (P.v r) k) := by
    have hn := P.outside_positions F D hr hkt
    have h4 : D.num (F.next (P.v r) k) ≠ 0 :=
      fun e => hn ((P.mem_positions D).mpr ⟨j,hj',h1.trans e.symm⟩)
    have h5 : D.num (F.next (P.v r) k) ≠ 1 :=
      fun e => hn ((P.mem_positions D).mpr ⟨_,hA,h2.trans e.symm⟩)
    have h6 : D.num (F.next (P.v r) k) ≠ 2 :=
      fun e => hn ((P.mem_positions D).mpr ⟨i,hi',h3.trans e.symm⟩)
    omega
  have he := P.reverse_order F D hj' hA hkt (by omega) (by have := hnext _ hj'; omega)
  have ht := P.residue M F D hj' hA hi' hkt
  rw [h1,h2,h3] at ht
  have hle : D.num (F.next (P.v i) k) ≤ 9 := by rw [hI,hD]; omega
  have hmid : D.num (F.next (P.v (F.add x i)) k) = 28 ∨
      D.num (F.next (P.v (F.add x i)) k) = 29 := by rw [ha,hD]; omega
  have nh := FortyTwo.overlap (hnext _ hi') hle hmid he (D.bound _)
  rw [nh] at ht
  contradiction

end FiveSlice

end RankCompetition.NR01.Odd.Slice
