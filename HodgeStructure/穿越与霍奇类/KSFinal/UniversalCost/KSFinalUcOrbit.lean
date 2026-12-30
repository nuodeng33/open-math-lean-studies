import KSFinalUcOptimal

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

def top (a : ℕ) : Letter := node false a 0

theorem top_entry (a : ℕ) : entry a (top a)=1 := by simp [entry,top,multiplier]

theorem root_read (h : Team r W) : measure (r+1) 0 (W 0)=1 := by
  have he := congrFun (h 0).2.2 (road r 0)
  rw [signal,piece,ite_eq_left (show (0:Tag r).val=0 from rfl),spot,unit_self,
    flux_eq,road,dite_eq_right (by omega)] at he
  exact he

theorem one_present (h : Team r W) : top (r+2)∈W 0 := by
  have hx := step (W 0) (r+2) 0 (by positivity)
  have hz := leaf (h.one 0).makes (j:=0) (by positivity)
  rw [hz,prior,Nat.zero_mod,root_read h,diff] at hx
  unfold top
  by_contra h0
  have hh := Multiset.count_eq_zero_of_notMem h0
  omega

theorem full_conductor (h : Team r W) (L : ℕ) (v : Tag r→ℕ) :
    top (r+2)∈target W L v := by
  rw [target,← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Tag r))]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inl (Multiset.mem_add.mpr (.inr (one_present h))))))

def conjugate (a : ℕ) (S : Word) (i : Fin (2^(a+1))) : {x // x∈S}→ℤ :=
  fun x => ((2*(i.val:ℤ)+1)*entry a x.val)%2^(a+2)

theorem at_top {S : Word} (ht : top a∈S) (i : Fin (2^(a+1))) :
    conjugate a S i ⟨top a,ht⟩=2*(i.val:ℤ)+1 := by
  have hi : (i.val:ℤ)<2^(a+1) := by exact_mod_cast i.isLt
  rw [conjugate]
  dsimp only
  rw [top_entry,mul_one,pow_succ (2:ℤ) (a+1),Int.emod_eq_of_lt (by omega) (by omega)]

theorem injective (h : Team r W) (L : ℕ) (v : Tag r→ℕ) :
    Function.Injective (conjugate (r+2) (target W L v)) := by
  intro i j he
  have ht := full_conductor h L v
  have hy := congrFun he ⟨top (r+2),ht⟩
  rw [at_top ht,at_top ht] at hy
  exact Fin.ext (by omega)

end UniversalCost
end
end KSFinal
