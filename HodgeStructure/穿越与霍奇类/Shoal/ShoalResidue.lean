import ShoalLocal

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type}

def coefficients (K : Submodule R (ι → R)) : Ideal R :=
  Ideal.span {a | ∃ u ∈ K, ∃ i, u i = a}

theorem min_ideal {K : Submodule R (ι → R)} {M : Ideal R} :
    coefficients K ≤ M ↔ pin K M := by
  rw [coefficients,Ideal.span_le]
  constructor
  · exact fun h v hv i => h ⟨v,hv,i,rfl⟩
  · rintro h _ ⟨v,hv,i,rfl⟩
    exact h v hv i

def shifted (K : Submodule R (ι → R)) := K.comap (recenter R ι)
def row (ι : Type) (b : R) : Option ι → R := fun _ => b
def extra (u : ι → R) : Option ι → R := fun j => j.elim 0 u

theorem constant_row (K : Submodule R (ι → R)) (b : R) :
    row ι b ∈ shifted K := by
  change recenter R ι (row ι b) ∈ K
  rw [show recenter R ι (row ι b) = 0 by ext; simp [recenter,row]]
  exact K.zero_mem

theorem extra_row {K : Submodule R (ι → R)} {u : ι → R} (h : u ∈ K) :
    extra u ∈ shifted K := by
  change recenter R ι (extra u) ∈ K
  rwa [show recenter R ι (extra u) = u by ext; simp [recenter,extra]]

variable [Fintype ι]

def proper (K : Submodule R (ι → R)) := localRows (shifted K) (Fintype.card ι)

theorem omit_row {K : Submodule R (ι → R)} {v : Option ι → R} (h : v ∈ shifted K)
    (i : Option ι) (hi : v i = 0) : v ∈ proper K := by
  classical
  refine Submodule.subset_span ⟨h,univ.erase i,?_,?_⟩
  · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option]
    omega
  · intro j hj
    have e : j = i := by
      by_contra hn
      exact hj (mem_erase.mpr ⟨hn,mem_univ _⟩)
    rwa [e]

theorem generator {K : Submodule R (ι → R)} {u : ι → R} (h : u ∈ K) (i : ι) :
    row ι (u i) ∈ proper K := by
  have ha := extra_row h
  have t := omit_row ha none rfl
  have hd := omit_row ((shifted K).sub_mem (constant_row K (u i)) ha)
    (some i) (sub_self (u i))
  exact sub_add_cancel (row ι (u i)) (extra u) ▸ (proper K).add_mem hd t

end
end LocalArity
