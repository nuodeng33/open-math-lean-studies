module

public import ReflectionB.Counts
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A characteristic-zero algebraically closed field obtained from any ultrafilter of complex points. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

namespace Ultra

variable {ι : Type} (u : Ultrafilter ι)

abbrev FieldAt := Germ (u : Filter ι) ℂ

abbrev q : (ι → ℂ) →+* FieldAt u := Germ.coeRingHom _

lemma lift (x : FieldAt u) : ∃ y, q u y = x := by
  induction x using Germ.inductionOn with
  | h f => exact ⟨f,rfl⟩

lemma eq_iff {x y : ι → ℂ} : q u x = q u y ↔ ∀ᶠ i in u, x i = y i := Germ.coe_eq

lemma nz {x : ι → ℂ} (hx : q u x ≠ 0) : ∀ᶠ i in u, x i ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  exact fun h => hx ((eq_iff u (y := 0)).mpr h)

lemma unit_zero (x : FieldAt u) : IsUnit x ∨ x = 0 := by
  rcases eq_or_ne x 0 with h|h
  · exact Or.inr h
  obtain ⟨y,rfl⟩ := lift u x
  left
  apply isUnit_iff_exists_inv.mpr
  refine ⟨q u (fun i => (y i)⁻¹),?_⟩
  rw [←map_mul]
  apply (eq_iff u (y := 1)).mpr
  filter_upwards [nz u h] with i hi
  exact mul_inv_cancel₀ hi

instance fieldAt : Field (FieldAt u) := Field.ofIsUnitOrEqZero (unit_zero u)

instance charAt : CharZero (FieldAt u) := by
  let f : ℂ →+* FieldAt u := (q u).comp (Pi.constRingHom ι ℂ)
  refine ⟨fun m n eq => Nat.cast_injective (R := ℂ) (f.injective ?_)⟩
  rwa [map_natCast,map_natCast]

instance closed : IsAlgClosed (FieldAt u) := by
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  obtain ⟨P,rfl⟩ := Polynomial.map_surjective _ (lift u) p
  let n := (P.map (q u)).natDegree
  have pos : 0 < n := hirr.natDegree_pos
  have hn : q u (P.coeff n) ≠ 0 := by
    rw [←Polynomial.coeff_map]
    exact hmon.coeff_natDegree.trans_ne one_ne_zero
  let e := Pi.evalRingHom (fun _ : ι => ℂ)
  have hex (i : ι) (hi : P.coeff n i ≠ 0) : ∃ z, eval z (P.map (e i)) = 0 := by
    have hn' : (P.map (e i)).coeff n ≠ 0 := by rw [Polynomial.coeff_map];exact hi
    have hd : 0 < (P.map (e i)).natDegree := pos.trans_le (le_natDegree_of_ne_zero hn')
    exact IsAlgClosed.exists_root _ (degree_pos_of_ne_zero_of_nonunit (by
      intro h;rw [h,natDegree_zero] at hd;omega) (by
      intro h;rw [natDegree_eq_zero_of_isUnit h] at hd;omega)).ne'
  choose! z hz using hex
  refine ⟨q u z,?_⟩
  rw [Polynomial.eval_map,eval₂_at_apply]
  apply (eq_iff u (y := 0)).mpr
  filter_upwards [nz u hn] with i hi
  have hh := hz i hi
  rw [Polynomial.eval_map,show z i = e i z from rfl,eval₂_at_apply] at hh
  exact hh

end Ultra

end
end MultiplicationBudget.ReflectionB
