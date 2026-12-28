module

public import LocalFlags.Composition

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open IsLocalRing

variable {K ι : Type} [Field K] {B : ValuationSubring K}
  {C : ValuationSubring (ResidueField B)} [LinearOrder ι] {x : ι → K} {i j : ι}

lemma lifted (v : Leading B x i) (u : Leading C (reduction v) j) :
    Leading (compose B C) x j := by
  have good : x j/x i ∉ B.nonunits := fun he => u.nz ((red_zero _).mpr he)
  obtain ⟨nz,inv⟩ := unscale good
  have nj : x j ≠ 0 := fun e => nz (by rw [e,zero_div])
  have ni := v.nz
  have inside (k : ι) : x k/x j ∈ B := by
    rw [show x k/x j = x k/x i * (x j/x i)⁻¹ by field_simp]
    exact B.toSubring.mul_mem (v.integral _) inv
  have read (k : ι) : red B (x k/x j) (inside k) = reduction v k / reduction v j := by
    apply (eq_div_iff u.nz).mpr
    exact (red_product (v.integral k) (inside k) (v.integral j) (by field_simp)).symm
  constructor
  · exact nj
  · intro k
    exact ⟨inside k,by rw [read];exact u.integral k⟩
  intro k hk
  exact compose_small (inside k) (by rw [read];exact u.small k hk)

variable [CharZero K] {O : ValuationSubring K} {S : Directions K} {T : Directions K}
  {E : ValuationSubring K}

lemma transitive (e : Above O S B) (u : Above B T E) (le : T ≤ S) : Above O S E := by
  have fixed (y : K) (f : Fixed S y) : Fixed T y := fun d hd => f _ (le hd)
  exact ⟨fun y hy => u.into (fixed _ hy.2) (e.base hy),
    fun y hy => u.zero (fixed _ y.property.2) (e.vanish y hy)⟩

lemma still_on_rows {D : Finset ℕ} {p : K[X]}
    (le : T ≤ remnant S D p) (i : D) : Fixed T (coordinates D p i) :=
  fun _ hd => congrFun (le hd).2 i

end
end MultiplicationBudget.LocalFlags
