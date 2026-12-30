import HalfIndex

namespace HalfSquare

variable {V : Type*} [AddCommGroup V] {L : Form V}
  {U : Submodule ℤ ℤ} {d : ℤ} {e f x y : V}

theorem Supports.explicit_pair (s : Supports L U)
    (z : Data L 2 e f x y)
    (hx : L.q x = -2) (hy : L.q y = -2) (hxy : L.b x y = 2) :
    -21 ∈ U ∧ -10 ∈ U ∧ 1 ∈ U := by
  have h1 : L.q (e+f+x) = 2 := by
    simp only [L.polar,map_add,LinearMap.add_apply,z.qe,z.qf,z.ef,z.ex,z.fx,hx]
    decide
  have h2 : L.b (e+f+x) y = 2 := by
    simp only [map_add,LinearMap.add_apply,z.ey,z.fy,hxy]
    decide
  have a := s.value (e+f+x) y 3 (-21) (by rw [h1];decide) (by decide)
    (by rw [h2,hy];decide)
  have b := s.value e f (-1) (-10) (by rw [z.qe];decide) (by decide)
    (by rw [z.ef,z.qf];decide)
  exact ⟨a,b,by convert U.sub_mem (multiple_mem b 2) a using 1;decide⟩

variable {W : Type*} [AddCommGroup W] {M : Form W}

structure Inclusion (L : Form V) (M : Form W) where
  lift : V → W
  preserves : ∀ v, M.q (lift v) = L.q v
  pairs : ∀ u v, M.b (lift u) (lift v) = L.b u v

lemma Data.extend (z : Data L d e f x y) (i : Inclusion L M) :
    Data M d (i.lift e) (i.lift f) (i.lift x) (i.lift y) := by
  constructor <;> simp only [i.preserves,i.pairs]
  · exact z.qe
  · exact z.qf
  · exact z.ef
  · exact z.ex
  · exact z.fx
  · exact z.ey
  · exact z.fy
  · exact z.qx
  · exact z.xy
  · exact z.qy

/-- Only the divisor subgroup needs a geometric support statement.
The endpoint estimate is valid on the entire enlarged module. -/
theorem Data.enlarged (z : Data L (2*d) e f x y) (i : Inclusion L M)
    (p : Pattern M (2*d)) (s : Supports L U) :
    Coverage M U d := by
  have h := z.extend i
  refine ⟨s.half z,?_,?_⟩
  · rintro D B ⟨hD,hDB,hB⟩ Z
    rw [show 4*d = 2*(2*d) by ring]
    exact p.barrier hD hDB hB Z
  · refine ⟨flag 1 0,(0,i.lift e),(0,i.lift f),⟨make_flag M 0 1 ?_ (by decide),?_,?_⟩,?_,?_⟩
    · rw [M.zero]
      decide
    · simp [flag,pairing]
    · simp [square,h.qe]
    · simp [flag,pairing]
    · simp only [pairing,h.ef]
      ring

theorem Data.strong (z : Data L 2 e f x y) (i : Inclusion L M)
    (p : Pattern M 2) (s : Supports L U) :
    Coverage M U 1 ∧ (∀ k : ℤ, k ∈ U) ∧
    (∀ B, square M B = 0 → ∀ Z, 4 ∣ pairing M B Z) :=
  ⟨Data.enlarged (d := 1) z i p s, s.unit z, fun _ hb => p.charged hb⟩

end HalfSquare
