import ReachFull

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}

theorem flipMem (h : S β x y ∈ L) : S β y x ∈ L := by rwa [flipS]

theorem removeFirst {a b : K} (ha : a ≠ 0) (h : a • A + b • B ∈ L)
    (hb : B ∈ L) : A ∈ L := by
  apply (L.smul_mem_iff ha).mp
  exact (L.add_mem_iff_left (L.smul_mem b hb)).mp h

theorem oneSide (hl : bracketClosed L) (ha : A ∈ L) (h : tangent β A)
    (hs : S β x y ∈ L) (hy : A y = 0) : S β (A x) y ∈ L := by
  simpa only [hy,zeroS,add_zero] using action hl ha h hs

variable [CharZero K]
theorem twiceAct (hl : bracketClosed L) (ha : A ∈ L) (h : tangent β A)
    (hs : S β x x ∈ L) : S β (A x) x ∈ L := by
  apply (L.smul_mem_iff (show (2:K) ≠ 0 from two_ne_zero)).mp
  rw [two_smul]
  exact action hl ha h hs

theorem diagonalAction (hb : skew β) (hl : bracketClosed L) (hx : S β x x ∈ L)
    (ha : β x y ≠ 0) (hy : S β y z ∈ L) (hz : β x z = 0) : S β x z ∈ L := by
  have h0 : S β x x z = 0 := by simp [applyS,hz]
  have h := oneSide hl hx (symplectic hb _ _) hy h0
  rw [applyS,←add_smul,scaleS] at h
  exact (L.smul_mem_iff (show β x y + β x y ≠ 0 by
    rw [←two_mul]; exact mul_ne_zero two_ne_zero ha)).mp h

theorem neighbours (hb : skew β) (hl : bracketClosed L)
    (hx : S β x x ∈ L) (hy : S β y y ∈ L)
    (hn : β x y ≠ 0) : S β x y ∈ L := by
  have h := twiceAct hl hx (symplectic hb _ _) hy
  rw [applyS,←add_smul,scaleS] at h
  exact (L.smul_mem_iff (show β x y + β x y ≠ 0 by
    rw [←two_mul]; exact mul_ne_zero two_ne_zero hn)).mp h

theorem bridge (hb : skew β) (hl : bracketClosed L) (hxy : S β x y ∈ L)
    (hy : S β y y ∈ L) (hz : S β z z ∈ L)
    (hn : β y z ≠ 0) : S β x z ∈ L := by
  have h := twiceAct hl hxy (symplectic hb _ _) hz
  rw [applyS,sumS,scaleS,scaleS,add_comm] at h
  exact removeFirst hn h (neighbours hb hl hy hz hn)

end
end RelativeSp
