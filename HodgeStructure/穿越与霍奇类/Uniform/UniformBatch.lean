import UniformBox

namespace StableFill
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [AddCommGroup G]

variable {J : Type*} [Fintype J]

def classBound (b : J → I → ℤ) := ∑ j, allowance (b j)
def fixedShape (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z : G) (rank : G →+ ℤ) :=
  d (common u v d o r m R z) = common u v d o r m R z ∧
  rank (common u v d o r m R z) = R

def joint (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z : G) (x y : J → G) (b : J → I → ℤ) :=
  ∀ j, (∀ i, plus m (b j i)+minus m (b j i)+m+m=4*m) ∧
    r + ∑ i, ((plus m (b j i)+minus m (b j i)+m+m)*r) + (R-slots I r m)=R ∧
    picked u v d m (b j) = ∑ i, ((plus m (b j i)) • u i + (minus m (b j i)) • v i +
      m • d (u i)+m • d (v i)) ∧
    build u v d o r m R z (y j) (b j)=common u v d o r m R z+x j

theorem single_bound (b : J → I → ℤ) (m : ℕ) (h : classBound b ≤ m) (j : J) :
    contained m (b j) :=
  enough (b j) m (le_trans (single_le_sum (f:=fun j => allowance (b j))
    (fun _ _ => Nat.zero_le _) (mem_univ j)) h)

theorem batch (u v : I → G) (d : G →+ G) (o : G) (r m R : ℕ) (z : G)
    (x y : J → G) (b : J → I → ℤ) (rank : G →+ ℤ)
    (hi : ∀ a, d (d a) = a) (hd : d o = o) (hb : d z = z)
    (hr : ∀ a, rank (d a)=rank a) (hu : ∀ i, rank (u i)=r)
    (hv : ∀ i, rank (v i)=r) (ho : rank o=1) (hz : rank z=0)
    (hl : slots I r m ≤ R) (hc : classBound b ≤ m)
    (hy : ∀ j, y j = x j + r • o + residue u v (b j)) :
    fixedShape u v d o r m R z rank ∧ joint u v d o r m R z x y b := by
  refine ⟨⟨common_flip u v d o r m R z hi hd hb,
      common_rank u v d o r m R z rank hr hu hv ho hz hl⟩,fun j => ?_⟩
  have h := single_bound b m hc j
  exact ⟨each_full _ _ h,common_cost _ _ _ _ h hl,copies _ _ _ _ _,
    common_difference u v d o r m R z (y j) (x j) (b j) h (hy j)⟩

end
end StableFill
