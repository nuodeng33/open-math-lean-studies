import ShoalCover
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.Option

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type} {M : Ideal R}

def pin (K : Submodule R (ι → R)) (M : Ideal R) : Prop :=
  ∀ v ∈ K, ∀ i, v i ∈ M

def recenter (R : Type*) [CommRing R] (ι : Type) : (Option ι → R) →ₗ[R] (ι → R) where
  toFun v i := v (some i) - v none
  map_add' x y := by ext i; simp; ring
  map_smul' s x := by ext i; simp [mul_sub]

def tests (M : Ideal R) (ι : Type) : Submodule R (Option ι → R) where
  carrier := {v | v none ∈ M}
  zero_mem' := M.zero_mem
  add_mem' := fun h h' => M.add_mem h h'
  smul_mem' := fun s _ => M.mul_mem_left s

theorem short_test [Fintype ι] {K : Submodule R (ι → R)} (hk : pin K M) {n : ℕ}
    (hn : n ≤ Fintype.card ι) : localRows (K.comap (recenter R ι)) n ≤ tests M ι := by
  classical
  apply Submodule.span_le.mpr
  rintro v ⟨hv,T,ht,hf⟩
  change v none ∈ M
  have hmiss : ∃ a : Option ι, a ∉ T := by
    by_contra! h
    have hl := card_le_card (show univ ⊆ T from fun i _ => h i)
    rw [card_univ,Fintype.card_option] at hl
    omega
  obtain ⟨_|i,hi⟩ := hmiss
  · rw [hf _ hi]
    exact M.zero_mem
  have h := hk _ hv i
  change v (some i) - v none ∈ M at h
  rwa [hf _ hi,zero_sub,Ideal.neg_mem_iff] at h

theorem witness [Fintype ι] {K : Submodule R (ι → R)} (hk : pin K M)
    (hM : M.IsMaximal) {n : ℕ} (hn : n ≤ Fintype.card ι) :
    (fun _ => (1:R)) ∈ K.comap (recenter R ι) ∧
    (fun _ => (1:R)) ∉ localRows (K.comap (recenter R ι)) n := by
  constructor
  · change recenter R ι (fun _ => (1:R)) ∈ K
    have h : recenter R ι (fun _ => (1:R)) = 0 := by ext; simp [recenter]
    rw [h]
    exact K.zero_mem
  · exact fun h => hM.isPrime.one_notMem (short_test hk hn h)

end
end LocalArity
