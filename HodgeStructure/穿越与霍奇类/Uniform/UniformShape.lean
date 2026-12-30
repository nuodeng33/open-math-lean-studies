import UniformCounts
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Card

namespace StableFill
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [AddCommGroup G]

def plain (u v : I → G) (d : G →+ G) (m : ℕ) :=
  balanced u v m + d (balanced u v m)

def picked (u v : I → G) (d : G →+ G) (m : ℕ) (b : I → ℤ) :=
  topup u v m b + d (balanced u v m)

theorem flip_free (u v : I → G) (d : G →+ G) (h : ∀ x, d (d x)=x) (m : ℕ) :
    d (plain u v d m) = plain u v d m := by
  rw [plain,map_add,h,add_comm]

theorem cancel (u v : I → G) (d : G →+ G) (m : ℕ) (b : I → ℤ)
    (h : ∀ i, (b i).natAbs ≤ m) : residue u v b + picked u v d m b = plain u v d m := by
  rw [picked,plain,←add_assoc,adjust_all u v m b h]

theorem copies (u v : I → G) (d : G →+ G) (m : ℕ) (b : I → ℤ) :
    picked u v d m b = ∑ i, ((plus m (b i)) • u i + (minus m (b i)) • v i +
      m • d (u i)+m • d (v i)) := by
  unfold picked topup balanced
  rw [map_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul,map_add,nsmul_add]
  abel

def slots (I : Type*) [Fintype I] (r m : ℕ) := r + 4*m*r*Fintype.card I

theorem slot_eq (r m : ℕ) (b : I → ℤ) (h : ∀ i, (b i).natAbs ≤ m) :
    r + ∑ i, ((plus m (b i) + minus m (b i) + m + m)*r) = slots I r m := by
  have hm : ∀ i, plus m (b i) + minus m (b i) + m + m = 4*m := by
    intro i
    rw [(count_eq (h i)).2.2]
    omega
  simp only [hm,sum_const,card_univ,smul_eq_mul,slots]
  ring

theorem paired_rank (u v : I → G) (d : G →+ G) (r m : ℕ) (rank : G →+ ℤ)
    (hr : ∀ x, rank (d x)=rank x) (hu : ∀ i, rank (u i)=r) (hv : ∀ i, rank (v i)=r) :
    rank (plain u v d m) + r = slots I r m := by
  rw [plain,map_add,hr,balanced,map_sum]
  simp only [map_nsmul,map_add,hu,hv,sum_const,card_univ,slots,nsmul_eq_mul]
  push_cast
  ring

end
end StableFill
