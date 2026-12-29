module

public import LogRank.ProductRateCases

/-! A joint spectral preparation excludes a low-cost twisted product. The dimension bounds apply to the two original data matrices only. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

open PairBand PairCut PairBlock
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {f : X → Y → Bool} {w : Bool}
  {z u E : Matrix Y Z ℝ} {v l D : Matrix X I ℝ}

theorem prepared [Nonempty X] [Nonempty Y] (hk : 64 ≤ k)
    (h : Prepared f l z w (level k) (threshold k) (precision k))
    (hz : ∀ y, z y ⬝ᵥ z y = 1) (hl : ∀ i, l i ⬝ᵥ l i = 1)
    (hr : z.rank ≤ 2^k) (hr' : l.rank ≤ 2^k) :
    ¬ Lift (fun i y => Paths.signed f i y) l z k := by
  intro hc
  have hs : Surface f w (rate f w univ univ) (err k) (level k) :=
    ⟨(tiny_pos (k+2)).trans_le h.lower,h.upper,pow_pos (step_pos hk) _,err_small hk,
      tiny_err hk,(tiny_half hk).trans (div_le_div_of_nonneg_right h.lower (by norm_num)),
      rfl,by rw [← err_sq]; exact h.floor⟩
  obtain ⟨a,u,E,ha,ha',hu,he⟩ := PairBand.retain hr hz h.right
  obtain ⟨b,v,D,hb,_,hv,hd⟩ := PairBand.retain hr' hl h.left
  rw [err_sq] at hu hv
  exact cases_density hk hs (data hk ha hb ha' h.lower h.upper) hu hv he hd hz hl hc

def Cheap (f : X → Y → Bool) (k : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : Matrix X I ℝ) (z : Matrix Y J ℝ),
    (∀ i, l i ⬝ᵥ l i = 1) ∧ (∀ y, z y ⬝ᵥ z y = 1) ∧
    l.rank ≤ 2^k ∧ z.rank ≤ 2^k ∧ Lift (fun i y => Paths.signed f i y) l z k

omit [Fintype X] [Fintype Y] in
theorem pull {A B : Type} {F : X → Y → ℝ} (h : Lift F l z c) (α : A → X) (β : B → Y) :
    Lift (fun i y => F (α i) (β y)) (l.submatrix α id) (z.submatrix β id) c := by
  obtain ⟨H,_,R,T,hR,hT,he⟩ := h
  exact ⟨H,inferInstance,fun i => (R (α i)).submatrix β id,fun y => (T (β y)).submatrix α id,
    fun i j => hR (α i) (β j),fun y x => hT (β y) (α x),
    fun i y j x => he (α i) (β y) (β j) (α x)⟩

theorem excludes [Nonempty X] [Nonempty Y] (hk : 64 ≤ k) (ht : Tests f k) : ¬ Cheap f k := by
  rintro ⟨I,J,_,_,l,z,hl,hz,hr',hr,h⟩
  obtain ⟨w,S,T,hs,he,_,_,hv⟩ := ht l z ⟨fun i => (hl i).le,hr'⟩ ⟨fun y => (hz y).le,hr⟩
  let _ := hs.to_subtype
  let _ := he.to_subtype
  exact prepared hk hv (fun y => hz y) (fun i => hl i)
    ((rank_submatrix_le _ _ _).trans hr) ((rank_submatrix_le _ _ _).trans hr')
    (pull h Subtype.val Subtype.val)

end LogRank.ProductRate
