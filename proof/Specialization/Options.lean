module

public import Specialization.Adjoin

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K} {V : Space K}
  {D : Finset ℕ} {v : ℕ → K[X]} {i j : ℕ} {p q : K[X]} {S : Directions K}

def options (O : ValuationSubring K) (S : Directions K) (D : Finset ℕ) (p : K[X]) :=
  (choices O S (coordinates D p)).image Subtype.val

lemma options_sub : options O S D p ⊆ D := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact j.property

lemma options_mem : i ∈ options O S D p ↔
    ∃ hi : i ∈ D, Permitted O S (coordinates D p) ⟨i,hi⟩ := by
  unfold options
  constructor
  · intro hit
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hit
    exact ⟨j.property,choices_iff.mp hj⟩
  rintro ⟨hi,good⟩
  exact Finset.mem_image.mpr ⟨⟨i,hi⟩,choices_iff.mpr good,rfl⟩

lemma options_nonempty (h : Table O V D v) (hp : p ∈ V) (nz : p ≠ 0) (S : Directions K) :
    (options O S D p).Nonempty := by
  have ne : ∃ a, coordinates D p a ≠ 0 := by
    by_contra! zero
    exact nz (h.known hp fun j hj => zero ⟨j,hj⟩)
  obtain ⟨j,lead⟩ := leading O ne
  exact ⟨j.val,options_mem.mpr ⟨j.property,O,⟨fun _ hx => hx.1,fun _ h => h⟩,lead⟩⟩

lemma options_rank (h : Table O V D v) (inc : S.map (atPoly p) ≤ V) :
    finrank K ↥(S.map (atPoly p)) ≤ (options O S D p).card := by
  let U := S.map (atPoly p)
  let f := read U (options O S D p)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    have eq : f z = 0 := hz
    rw [Submodule.mem_bot]
    apply Subtype.ext
    obtain ⟨y,hy⟩ := z
    obtain ⟨d,hd,rfl⟩ := hy
    have kill : ∀ a ∈ choices O S (coordinates D p), d (coordinates D p a) = 0 := by
      intro a ha
      rw [coordinates,←coeff_vary]
      exact congrFun eq ⟨a.val,Finset.mem_image_of_mem Subtype.val ha⟩
    have all := detect hd kill
    apply h.known (inc (show vary d p ∈ U from ⟨d,hd,rfl⟩))
    intro j hj
    rw [coeff_vary]
    exact all ⟨j,hj⟩
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at le
  exact le

end
end MultiplicationBudget.Specialization
