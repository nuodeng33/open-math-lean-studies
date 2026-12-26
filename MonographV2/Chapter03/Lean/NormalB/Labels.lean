module

public import NormalB.Normalize
public import OrderedB.Local

/-! Coding ordinary and monic centered labels with exactly the prescribed coordinate counts. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {R S : Type} [CommRing R] [CommRing S] {p : R[X]} {n : ℕ}

def series (x : Fin n → R) : R[X] := ∑ i, C (x i)*X^i.val

lemma series_get (x : Fin n → R) (i : Fin n) : (series x).coeff i.val = x i := by
  simp only [series,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]
  simp

lemma series_high (x : Fin n → R) {j : ℕ} (h : n ≤ j) : (series x).coeff j = 0 := by
  rw [series,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_X_pow,ne_of_gt (i.isLt.trans_le h)]

lemma series_degree (x : Fin n → R) : (series x).natDegree ≤ n-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun _ h => series_high x (by omega)

theorem vec_series (x : Slots R) : vec (series x) = x := funext (series_get _)

theorem series_vec (hp : p.natDegree ≤ 32) : series (vec p) = p := by
  ext i
  by_cases h : i < 33
  · exact series_get _ ⟨i,h⟩
  rw [series_high _ (by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

abbrev Labels (R : Type) := Fin 31 → R

def target (x : Labels R) := X^32 + series x

lemma target_map (f : R →+* S) (x : Labels R) :
    (target x).map f = target (f ∘ x) := by
  simp [target,series,Polynomial.map_sum]

lemma centered_series (hp : Centered p 32) : target (values p) = p := by
  ext i
  rw [target,coeff_add,coeff_X_pow]
  by_cases h : i < 31
  · rw [show (series (values p)).coeff i = p.coeff i from series_get _ ⟨i,h⟩,
      ite_eq_right (by omega),zero_add]
  rw [series_high _ (by omega),add_zero]
  by_cases he : i = 31
  · exact he.symm ▸ (hp.prev (by decide)).symm
  by_cases hi : i = 32
  · subst i
    rw [ite_eq_left rfl,hp.top]
  rw [ite_eq_right (by omega),coeff_eq_zero_of_natDegree_lt (hp.degree.trans_lt (by omega : 32 < i))]

lemma target_top [Nontrivial R] (x : Labels R) : Centered (target x) 32 := by
  have ht : Centered (X^32 : R[X]) 32 := by
    refine ⟨monic_X_pow _,natDegree_X_pow _,?_⟩
    rw [nextCoeff_of_natDegree_pos (by simp : 0 < (X^32 : R[X]).natDegree),natDegree_X_pow]
    norm_num [coeff_X_pow]
  exact ht.add (by have := series_degree x;omega)

end
end MultiplicationBudget.NormalB
