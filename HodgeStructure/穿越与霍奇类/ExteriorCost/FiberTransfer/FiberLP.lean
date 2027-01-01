import FiberEdge

namespace FiberTransfer
variable {k ι : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [Fintype ι]

theorem half (c h : ι → k) (w n : k) (hw : 0 < w) (hn : w ≤ 2*n)
    (pc : ∀ i, 0<c i) (ph : ∀ i, w ≤ h i)
    (bad : n + ∑ i, c i*h i ≤ w) : 2*(∑ i, c i) ≤ 1 := by
  have low : (∑ i, c i) * w ≤ ∑ i, c i*h i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ph i) (pc i).le)
  exact (mul_le_mul_iff_left₀ hw).mp (by linarith)

theorem many (w a b s : k) (ha : w ≤ 2*a) (hb : w ≤ 2*b) (hs : 0 < s) :
    w < a+b+s := by linarith


theorem residue_edge [FloorRing k] (c h a : ι → k)
    (w n y l : k) (hw : 0<w) (hn : w ≤ 2*n) (hl : 1 ≤ l)
    (pc : ∀ i, 0<c i) (ph : ∀ i, w≤h i)
    (blocked : ∀ u v : k, 0<u → 0<v → u+v+(∑ i, c i)=2 →
        ∀ z : ℤ, (∑ i, c i*a i) + u*l ≠ y+z) :
    w < n + ∑ i, c i*h i := by
  by_contra! bad
  have low := half c h w n hw hn pc ph bad
  obtain ⟨u,v,hu,hv,he,z,hz⟩ :=
       correct_edge (∑ i, c i*a i) y l (2-∑ i, c i) hl (by linarith)
  exact blocked u v hu hv (by linarith) z hz

end FiberTransfer
