module

public import LocalFlags.High

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Module

variable {L : Type} [Field L] [CharZero L] {D : Finset ℕ}
  {f g : L[X]} {w : D → ℕ → L} {S : Directions L} {a b : D} {z : ℕ}

/-- The reduced polynomials and the current pivot rows. Only the
rows strictly above the single new pivot have to be old combinations. -/
structure Data (S : Directions L) (w : D → ℕ → L) (a b : D) (z : ℕ)
    (f g : L[X]) : Prop where
  tri : ∀ i : D, ∀ j, i.val < j → w i j = 0
  fixed : ∀ d ∈ S, ∀ i j, d (w i j) = 0
  first : ∀ j, Fits D w f j
  second : ∀ j, Fits D w g j
  product : ∀ j, z < j → Fits D w (f*g) j
  deg₁ : f.natDegree = a.val
  deg₂ : g.natDegree = b.val
  top₁ : f.coeff a.val = 1
  top₂ : g.coeff b.val = 1

def usable (D : Finset ℕ) (a b z : ℕ) :=
  Finset.univ.filter fun i : D => i.val ≤ b ∧ (a+i.val ≤ z ∨ a+i.val ∈ D)

lemma Data.swap (h : Data S w a b z f g) : Data S w b a z g f :=
  ⟨h.tri,h.fixed,h.second,h.first,fun j hj => by rw [mul_comm];exact h.product j hj,
    h.deg₂,h.deg₁,h.top₂,h.top₁⟩

lemma Data.nz (h : Data S w a b z f g) : f ≠ 0 := by
  intro he
  exact zero_ne_one ((coeff_zero _).symm.trans (he ▸ h.top₁ : (0:L[X]).coeff a.val = 1))

lemma Data.lead (h : Data S w a b z f g) :
    a.val+b.val ≤ z ∨ a.val+b.val ∈ D := by
  have nz := mul_ne_zero h.nz h.swap.nz
  rw [←h.deg₁,←h.deg₂,←natDegree_mul h.nz h.swap.nz]
  exact or_iff_not_imp_left.mpr (fun he => fits_degree h.tri nz
    (h.product _ (lt_of_not_ge he)))

lemma Data.second_present (h : Data S w a b z f g) :
    b ∈ usable D a.val b.val z :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,h.lead⟩

lemma Data.first_fixed (h : Data S w a b z f g)
    {d : Diff L} (hd : d ∈ S ⊓ (axes (coordinates D f)).ker) : vary d f = 0 :=
  vary_zero d (h.fixed d hd.1) h.first (congrFun hd.2)

lemma Data.allowed_degree (h : Data S w a b z f g)
    {d : Diff L} (hd : d ∈ S ⊓ (axes (coordinates D f)).ker) (nz : vary d g ≠ 0) :
    ∃ i ∈ usable D a.val b.val z, (vary d g).natDegree = i.val ∧ i ≠ b := by
  have fixed := h.fixed d hd.1
  have dg := fun j => vary_fits d fixed j (h.second j)
  have mem := fits_degree h.tri nz (dg _)
  have live : (vary d g).coeff (vary d g).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
  have less : (vary d g).natDegree < b.val := by
    by_contra! le
    rcases le.eq_or_lt with eq|lt
    · exact live (by rw [coeff_vary,←eq,h.top₂,d.map_one_eq_zero])
    exact live (by rw [coeff_vary,coeff_eq_zero_of_natDegree_lt (h.deg₂.trans_lt lt),map_zero])
  refine ⟨⟨_,mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,less.le,?_⟩,rfl,
    fun eq => less.ne (congrArg Subtype.val eq)⟩
  change a.val+(vary d g).natDegree ≤ z ∨ a.val+(vary d g).natDegree ∈ D
  rw [←h.deg₁,←natDegree_mul h.nz nz]
  apply or_iff_not_imp_left.mpr
  intro he
  apply fits_degree h.tri (mul_ne_zero h.nz nz)
  have fit := vary_fits d fixed _ (h.product _ (lt_of_not_ge he))
  rwa [vary_mul,h.first_fixed hd,mul_zero,add_zero] at fit

end
end MultiplicationBudget.LocalFlags
