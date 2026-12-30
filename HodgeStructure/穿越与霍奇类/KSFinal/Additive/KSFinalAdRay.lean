import KSFinalAdCone
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.NatInt

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

def ray (S : Set (G×ℝ)) (z : G×ℝ) : Set (G×ℝ) :=
  {u | ∃v∈S, ∃ n : ℕ, u=v+n • z}

variable {S : Set (G×ℝ)} {z : G×ℝ}

theorem ray_contains (S : Set (G×ℝ)) (z : G×ℝ) : S⊆ray S z := by
  intro u hu
  exact ⟨u,hu,0,by simp⟩

theorem ray_point (h : Valid S) (z : G×ℝ) : z∈ray S z :=
  ⟨0,h.empty,1,by rw [one_nsmul,zero_add]⟩

theorem ray_plus (h : Valid S) {u v : G×ℝ} (hu : u∈ray S z) (hv : v∈ray S z) :
    u+v∈ray S z := by
  obtain ⟨x,hx,n,rfl⟩ := hu
  obtain ⟨y,hy,m,rfl⟩ := hv
  exact ⟨_,h.plus hx hy,n+m,by rw [add_nsmul,add_add_add_comm]⟩

theorem rejected (h : Valid S) (hr : ¬Valid (ray S z)) :
    ∃ v∈S, ∃ n : ℕ, ∃ r : ℝ, 0<n ∧ 0<r ∧ v+n • z=(0,r) := by
  by_contra hn
  apply hr
  refine ⟨ray_contains S z h.empty,fun hu hv => ray_plus h hu hv,?_⟩
  intro r he
  obtain ⟨v,hv,n,eq⟩ := he
  rcases n.eq_zero_or_pos with e|e
  · rw [e,zero_smul,add_zero] at eq
    exact h.safe _ (eq.symm ▸ hv)
  exact le_of_not_gt fun hp => hn ⟨v,hv,n,r,e,hp,eq.symm⟩

theorem choose_side (h : Valid S) (z : G×ℝ) :
    Valid (ray S z) ∨ Valid (ray S (-z)) := by
  by_contra! hn
  obtain ⟨u,hu,n,r,h1,h2,e⟩ := rejected h hn.1
  obtain ⟨v,hv,m,s,h3,h4,g⟩ := rejected h hn.2
  have ht := h.plus (h.scale hu m) (h.scale hv n)
  have eh : m • u + n • v = (0,(m:ℝ)*r+(n:ℝ)*s) := by
    calc
      _ = m • (u+n • z)+n • (v+m • (-z)) := by
        rw [smul_add,smul_add,smul_neg,smul_neg,smul_smul,smul_smul,Nat.mul_comm m n]
        abel
      _ = _ := by rw [e,g];simp [nsmul_eq_mul]
  rw [eh] at ht
  exact (not_lt.mpr (h.safe _ ht))
    (add_pos (mul_pos (Nat.cast_pos.mpr h3) h2) (mul_pos (Nat.cast_pos.mpr h1) h4))

theorem oriented (h : Maximal Valid S) (z : G×ℝ) : z∈S ∨ -z∈S := by
  rcases choose_side h.1 z with hh|hh
  · exact .inl (h.2 hh (ray_contains S z) (ray_point h.1 z))
  exact .inr (h.2 hh (ray_contains S (-z)) (ray_point h.1 (-z)))

end AdditiveCost
end
end KSFinal
