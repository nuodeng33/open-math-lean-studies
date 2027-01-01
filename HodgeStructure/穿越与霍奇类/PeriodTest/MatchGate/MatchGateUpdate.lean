import MatchGateRows

namespace MatchGate
universe u
variable {ι : Type*} {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    [Fintype ι]

omit [Fintype ι] in
theorem adjusted_close {J I : Ideal R} {z L : R} {e : ι → Rˣ} {u : ι → R}
    {l : ι → K} (hz : z ∈ J*I) (hL : L ∈ I)
    (he : ∀ i,(1-algebraMap K R (l i)*z)*(e i : R)=1)
    (hu : ∀ i,u i ∈ J) (i : ι) :
    (1-L*u i)*(e i : R) - 1 ∈ J*I := by
  have hk : algebraMap K R (l i)*z - L*u i ∈ J*I :=
    (J*I).sub_mem ((J*I).mul_mem_left _ hz) (Ideal.mul_mem_mul_rev (hu i) hL)
  convert (J*I).mul_mem_right (e i : R) hk using 1
  linear_combination he i

theorem adjusted_sum {X u : ι → R} {z L : R}
    (hs : ∑ i,X i = z*L) (hu : ∑ i,u i * X i = z) :
    ∑ i,(1-L*u i)*X i = 0 := by
  calc
    _ = (∑ i,X i) - L*(∑ i,u i*X i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [hs,hu];ring

theorem adjusted_line {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {X : ι → R} (hx : ∀ i,X i ∈ I) (u : ι → R) (l : ι → K) :
    principal (line l (fun i => (1-line l X*u i)*X i)) = principal (line l X) := by
  refine principal_equiv hi (line_close ?_ l)
  intro i
  rw [principal,Ideal.mem_span_singleton_mul]
  refine ⟨-(u i*X i),I.neg_mem (I.mul_mem_left _ (hx i)),?_⟩
  ring

theorem adjusted_square {I : Ideal R} {X u : ι → R} {φ B s w : R} {e : ι → Rˣ}
    (hi : I ≤ Ring.jacobson R) (hx : ∀ i,X i ∈ I)
    (hu : ∀ i,u i ∈ principal B)
    (hw : IsUnit w) (hs : IsUnit s)
    (he : φ*w^2*(∏ i,(e i : R))=s^2) {l : ι → K} :
    SqMod (φ * ∏ i,(1-line l X*u i)*(e i : R))
      (line l (fun i => (1-line l X*u i)*X i) * B) := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hw
  have he' : φ*(∏ i,(e i : R)) = (s*v)^2 := by
    rw [mul_pow, ← he]
    calc
      _ = φ*(∏ i,(e i : R))*(w*v)^2 := by rw [hv,one_pow,mul_one]
      _ = _ := by ring
  have hp : (∏ i,(1-line l X*u i))-1 ∈ principal (line l X)*principal B := by
    refine product_one ?_ _
    intro i
    rw [principal,Ideal.mem_span_singleton_mul]
    exact ⟨-u i,(principal B).neg_mem (hu i),by ring⟩
  refine ⟨s*v,hs.mul (IsUnit.mul_iff.mp (hv.symm ▸ isUnit_one)).2,?_⟩
  have heq (a b : R) : principal (a*b) = principal a*principal b :=
    (Ideal.span_singleton_mul_span_singleton a b).symm
  rw [heq,adjusted_line hi hx,Finset.prod_mul_distrib,mul_comm (∏ i,(1-line l X*u i)),
      ← mul_assoc,he']
  convert (principal (line l X)*principal B).mul_mem_left ((s*v)^2) hp using 1
  ring

end MatchGate
