import UniformShape

namespace StableFill
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [AddCommGroup G]

/-- A fixed dual-symmetric part and a free complement of constant rank. -/
def common (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z : G) :=
  r • o + plain u v d m + (R-slots I r m) • o + z

def build (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z y : G) (b : I → ℤ) :=
  y + picked u v d m b + (R-slots I r m) • o + z

theorem common_flip (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z : G)
    (h : ∀ x, d (d x)=x) (ho : d o=o) (hz : d z=z) :
    d (common u v d o r m R z) = common u v d o r m R z := by
  simp only [common,map_add,map_nsmul,flip_free u v d h m,ho,hz]

theorem common_rank (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z : G)
    (rank : G →+ ℤ) (hr : ∀ x, rank (d x)=rank x) (hu : ∀ i, rank (u i)=r)
    (hv : ∀ i, rank (v i)=r) (ho : rank o=1) (hz : rank z=0) (hl : slots I r m ≤ R) :
    rank (common u v d o r m R z)=R := by
  have hp := paired_rank u v d r m rank hr hu hv
  rw [common,map_add,map_add,map_add,map_nsmul,map_nsmul,ho,hz,nsmul_eq_mul,nsmul_eq_mul]
  rw [Nat.cast_sub hl]
  linarith

theorem common_difference (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z y x : G)
    (b : I → ℤ) (h : ∀ i, (b i).natAbs ≤ m) (hy : y = x + r • o + residue u v b) :
    build u v d o r m R z y b = common u v d o r m R z + x := by
  rw [build,hy,add_assoc _ (residue u v b),cancel u v d m b h,common]
  abel

omit [Fintype I] in
theorem each_full (m : ℕ) (b : I → ℤ) (h : ∀ i, (b i).natAbs ≤ m) :
    ∀ i, plus m (b i)+minus m (b i)+m+m=4*m := by
  intro i
  have hh := (count_eq (h i)).2.2
  omega

theorem common_cost (m r R : ℕ) (b : I → ℤ) (h : ∀ i, (b i).natAbs ≤ m)
    (hl : slots I r m ≤ R) :
    r + ∑ i, ((plus m (b i)+minus m (b i)+m+m)*r) + (R-slots I r m)=R := by
  rw [slot_eq _ _ _ h,Nat.add_sub_of_le hl]

end
end StableFill
