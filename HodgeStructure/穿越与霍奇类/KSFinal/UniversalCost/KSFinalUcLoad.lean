import KSFinalUcEnvelope

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

def total (v : Tag r→ℕ) := ∑ i,v i

/-- One full core, vᵢ further copies at position i, then a common
    negative spare axis fills out the prescribed number of inputs. -/
def target (W : Tag r→Word) (L : ℕ) (v : Tag r→ℕ) :=
  (∑ i,W i)+packet W v+(L-total v) • anchor r

def size (r L : ℕ) := 4*(r+2+L)
def price (r L : ℕ) := r+1+L

variable {L : ℕ} {v : Tag r→ℕ}

theorem loaded (h : Team r W) (hv : total v≤L) :
    Build (r+2) (target W L v) (price r L) := by
  have hh : Build (r+2) (packet W v) (total v) := Build.repeat_one h.one v
  have hz := (h.compact.add hh).add ((anchor_build r).nsmul (L-total v))
  have he : r+1+total v+(L-total v)*1=price r L := by unfold price;omega
  rwa [he] at hz

def lengthRead : Word →+ ℕ where
  toFun := Multiset.card
  map_zero' := Multiset.card_zero
  map_add' _ _ := Multiset.card_add _ _

theorem lengths (h : Team r W) (hv : total v≤L) : (target W L v).card=size r L := by
  change lengthRead (target W L v)=_
  have h4 (i) : lengthRead (W i)=4 := (h i).1
  have hA : lengthRead (anchor r)=4 := anchor_size r
  rw [target,packet,map_add,map_add,map_sum,map_sum,map_nsmul,hA]
  simp only [h4,map_nsmul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.sum_mul]
  change (r+2)*4+total v*4+(L-total v)*4=size r L
  unfold size
  omega

theorem projection (p : Price (r+2)) (W : Tag r→Word) (v : Tag r→ℕ) (L : ℕ) :
    quote p (target W L v) =
      (∑ i,quote p (W i))+(∑ i,(v i:ℝ)*quote p (W i))+
        ((L-total v:ℕ):ℝ)*quote p (anchor r) := by
  simp only [target,packet,map_add,map_sum,map_nsmul,nsmul_eq_mul]

theorem envelope (h : Team r W) (p : Price (r+2)) (v : Tag r→ℕ) (L : ℕ) :
    quote p (target W L v)≤quote (weighted (normalized h p)) (target W L v) := by
  rw [projection,projection]
  refine add_le_add (add_le_add (Finset.sum_le_sum (fun i _ => dominates h p i))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (dominates h p i) (Nat.cast_nonneg _))) ?_
  rw [weighted_anchor]
  have ha := allowed p (anchor_build r)
  rw [Nat.cast_one] at ha
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

end UniversalCost
end
end KSFinal
