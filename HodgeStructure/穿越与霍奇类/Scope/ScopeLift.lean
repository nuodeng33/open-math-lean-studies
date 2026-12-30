import ScopeCost

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

variable {V : Type*} [Fintype V]
variable {L : Submodule ℝ (Matrix V V ℝ)}
variable (U : Matrix V I ℝ) (D : Matrix I V ℝ) [DecidableEq I]

def visible (L : Submodule ℝ (Matrix V V ℝ)) : Submodule ℝ (Matrix I I ℝ) where
  carrier := {X | X ∈ observe U D L ∧ X.transpose = X}
  zero_mem' := ⟨(observe U D L).zero_mem,transpose_zero⟩
  add_mem' := by
    rintro x y ⟨hx,hs⟩ ⟨hy,ht⟩
    exact ⟨(observe U D L).add_mem hx hy,by rw [transpose_add,hs,ht]⟩
  smul_mem' := by
    rintro c x ⟨hx,hs⟩
    exact ⟨(observe U D L).smul_mem c hx,by rw [transpose_smul,hs]⟩

omit [Fintype I] in
theorem visAdj : selfAdj (visible U D L) := fun _ h => h.2

omit [Fintype I] in
theorem visUnit : 1 ∈ visible U D L := ⟨unital U D,transpose_one⟩

theorem visJordan (hu : D*U = 0) (hc : closed L) (h1 : U*D ∈ L) :
    jordan (visible U D L) := by
  rintro x ⟨hx,hs⟩ y ⟨hy,ht⟩
  exact ⟨automatic U D hu hc h1 _ hx _ hy,
    by rw [transpose_add,transpose_mul,transpose_mul,hs,ht,add_comm]⟩

theorem recoverTest (hu : D*U = 0) (hc : closed L) (h1 : U*D ∈ L)
    (ht : tells (visible U D L)) (hs : A.transpose = A) :
    (∃ a : ℝ, ∃ B ∈ L, A = a • 1 + D*B*U) ∧ U*A*D ∈ L := by
  have ha := (criterion (visJordan U D hu hc h1) (visAdj U D)
    (visUnit U D)).mpr ht A hs
  exact ⟨ha.1,output U D hu hc h1 ha.1⟩

theorem price (hu : D*U = 0) (hc : closed L) (h1 : U*D ∈ L)
    (e : ℝ) (he : 0 ≤ e) :
    costAtMost (visible U D L) e ↔ tells (visible U D L) ∨ 1/2 ≤ e := by
  have hj := visJordan U D hu hc h1
  rw [threshold hj (visAdj U D) (visUnit U D) e he,
      criterion hj (visAdj U D) (visUnit U D)]

theorem fixedTwo (hu : D*U = 0) (hc : closed L) (h1 : U*D ∈ L)
    (hs : A.transpose = A) (hn : U*A*D ∉ L) :
    ∃ x y, hidden (visible U D L) x y ∧
      ∀ B ∈ visible U D L, 1/4 ≤ loss x B x ∨ 1/4 ≤ loss x B y := by
  have ht : ¬tells (visible U D L) := fun ht => hn (recoverTest U D hu hc h1 ht hs).2
  obtain ⟨x,y,hh⟩ := hiddenPair ht
  exact ⟨x,y,hh,fun _ hb => bad hh hb⟩

end
end SignedBlocks
