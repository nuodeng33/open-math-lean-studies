import BraidSupportLie

namespace BraidSupport

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V]
  {Q : Pairing V} {v : Z → V} {H : Submodule ℚ (Module.End ℚ V)}

def Symplectic (Q : Pairing V) (A : Module.End ℚ V) : Prop :=
  ∀ x y, Q.form (A x) y + Q.form x (A y) = 0

theorem expansion {ι : Type*} [Fintype ι] {A : Module.End ℚ V}
    (hA : Symplectic Q A) (b u : ι → V)
    (hex : ∀ x : V, (∑ i, Q.form (u i) x • b i) = A x) :
    (∑ i, F Q (u i) (b i)) = (2 : ℚ) • A := by
  have hsym (x y : V) : Q.form (A y) x = Q.form (A x) y := by
    rw [Q.flip (A y)]
    exact (eq_neg_of_add_eq_zero_left (hA x y)).symm
  have hrev (x : V) : (∑ i, Q.form (b i) x • u i) = A x := by
    apply Q.form.injective
    apply LinearMap.ext
    intro y
    rw [← hsym, ← hex y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  ext x
  rw [LinearMap.sum_apply, LinearMap.smul_apply]
  have hv : ∀ i, F Q (u i) (b i) x = Q.form (u i) x • b i + Q.form (b i) x • u i :=
    fun i => F_val Q (u i) (b i) x
  rw [Finset.sum_congr rfl (fun i _ => hv i), Finset.sum_add_distrib, hex x, hrev x, two_smul]

theorem full [Module.Finite ℚ V] (hs : Stable Q v H)
    (hj : Joined (fun i j => Q.form (v j) (v i)))
    (hspan : Submodule.span ℚ (Set.range v) = ⊤)
    (i : Z) (hi : E Q (v i) ∈ H)
    {A : Module.End ℚ V} (hA : Symplectic Q A) : A ∈ H := by
  have he := all_E hs hj i hi
  have hf (x y : V) : F Q x y ∈ H := by
    apply spread_F hspan
    intro j
    rw [F_swap]
    exact spread_F hspan _ (fun k => all_F hs hj he k j) _
  let b := Module.finBasis ℚ V
  let u := fun i => Q.form.symm ((b.coord i).comp A)
  have hex (x : V) : (∑ i, Q.form (u i) x • b i) = A x := by
    simp only [u, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    exact b.sum_repr (A x)
  apply (H.smul_mem_iff (show (2 : ℚ) ≠ 0 by decide)).mp
  rw [← expansion hA b u hex]
  exact H.sum_mem fun j _ => hf _ _

end BraidSupport
