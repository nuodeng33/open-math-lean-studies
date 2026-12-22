module

public import Histories.Degrees
import all MatrixCertificates.MultiplicationSpecialGate

/-! Polynomial coordinates for a single labelled increase. The separate 1 × d height avoids charging a scalar perturbation. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic SparseGate Classify32
noncomputable section


variable {α β : Type} {bs : Basis α} {cs : Basis β} {ds : Degrees} {a b i j : ℕ}
variable {h : History} {p : Poly}

def From (bs : Basis α) (ds : Degrees) (h : History) (p : Poly) : Prop :=
  ∃ u, Compatible (spec u bs) ds ∧ Reaches (spanList (spec u bs)) h p

def Update (bs : Basis α) (ds : Degrees) (a b : ℕ) (cs : Basis β) : Prop :=
  ∀ (u : α → ℝ), Compatible (spec u bs) ds →
    ∀ xs ys : List ℝ, xs.length = ds.idxOf a-1 → ys.length = ds.idxOf b-1 →
      ∃ v, Compatible (spec v cs) (extendDegrees ds a b) ∧
        spanList (prodAt (spec u bs) (ds.idxOf a) (ds.idxOf b) xs ys :: spec u bs) ≤
          spanList (spec v cs)

theorem Update.next (pr : Update bs ds a b cs) (ha : 0 < a)
    (hp : From bs ds ((a,b)::h) p) : From cs (extendDegrees ds a b) h p := by
  obtain ⟨u,c,W,run,mem⟩ := hp
  obtain ⟨xs,ys,hx,hy,V,inc,tail⟩ := normalized_step run c le_rfl ha
  obtain ⟨v,hv,hsub⟩ := pr u c xs ys hx hy
  exact ⟨v,hv,Reaches.mono (V:=V) ⟨W,tail,mem⟩ (inc.trans hsub)⟩

theorem raw_update (bs : Basis α) (hr : Growing ds a b) :
    Update bs ds a b (addGate bs (ds.idxOf a) (ds.idxOf b)) := by
  intro u c xs ys hx hy
  obtain ⟨v,he⟩ := gate_reproduces bs _ _ u xs ys hx hy
  refine ⟨v,?_,?_⟩
  · rw [he]; exact compatible_product c hr xs ys
  · rw [he]; exact le_rfl

theorem sparse_update (bs : Basis α) (hr : Growing ds a b) :
    Update bs ds a b (sparseGate bs ds (ds.idxOf a) (ds.idxOf b)) := by
  intro u c xs ys _ _
  have hi := slot_valid c hr.2.2.1
  have hj := slot_valid c hr.2.2.2.1
  rw [length_spec] at hi hj
  obtain ⟨v,z,hz,he⟩ := sparseGate_reproduces bs ds u c hi hj xs ys
  refine ⟨v,?_,?_⟩
  · rw [he]; exact compatible_correction c hr xs ys hz
  · rw [he]; exact preserve_old hz

/-- If the first index is 1, its normalized coefficient list is empty. -/
def shortHeight (ds : Degrees) (j : ℕ) := ds[1]?.getD 0 + ds[j-1]?.getD 0

abbrev ShortArgs (α : Type) (ds : Degrees) (j : ℕ) :=
  α ⊕ gaps (shortHeight ds j) ds

def shortGate (bs : Basis α) (ds : Degrees) (j : ℕ) : Basis (ShortArgs α ds j) :=
  let old := liftBasis (Sum.inl : α→ShortArgs α ds j) bs
  (sparseBase old 1 j +
    ∑ k : gaps (shortHeight ds j) ds,
      (MvPolynomial.X (Sum.inr k) : Coeff (ShortArgs α ds j)) •
        (X : (Coeff (ShortArgs α ds j))[X])^(k:ℕ)) :: old

theorem short_update (bs : Basis α) (hr : Growing ds a b) (first : ds.idxOf a = 1) :
    Update bs ds a b (shortGate bs ds (ds.idxOf b)) := by
  intro u c xs ys hx _
  obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by rw [hx,first])
  let B := spec u bs
  let j := ds.idxOf b
  have hi : 1 ≤ B.length := first ▸ slot_valid c hr.2.2.1
  have hj : j ≤ B.length := slot_valid c hr.2.2.2.1
  let f := prodAt B 1 j [] ys
  have bound : (f - sparseBase B 1 j).natDegree ≤ shortHeight ds j := by
    unfold f prodAt sparseBase
    rw [←mul_sub]
    exact (natDegree_mul_le ..).trans
      (Nat.add_le_add (c.factor_spec hi []).2.le (perturbHeight c hj ys))
  obtain ⟨z,hz,k,eq⟩ := correction_parameters c _ _ bound
  let v : ShortArgs α ds j → ℝ := Sum.elim u k
  have model : spec v (shortGate bs ds j) = (f-z)::B := by
    unfold shortGate
    change _ :: spec v (liftBasis _ _) = _
    rw [spec_lift]
    congr 1
    change Polynomial.map _ (_+_) = _
    simp only [sparseBase,Polynomial.map_add,Polynomial.map_mul,map_factor,List.map_nil]
    change Normal.factor (spec v (liftBasis _ bs)) 1 [] *
      Normal.factor (spec v (liftBasis _ bs)) j [] + Polynomial.map _ _ = _
    rw [spec_lift]
    simp only [smul_eq_C_mul,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,MvPolynomial.eval_X]
    change sparseBase B 1 j + ∑ i, C (k i)*X^(i:ℕ) = f-z
    simp only [smul_eq_C_mul] at eq
    linear_combination -eq
  refine ⟨v,?_,?_⟩
  · rw [model]
    have hc := compatible_correction c hr [] ys hz
    rw [first] at hc
    exact hc
  · rw [model,first]; exact preserve_old hz

/-- For 6 × 6 after 2,4,6, only one extra high coefficient and four
missing low powers are required. -/
theorem special_update (bs : Basis α) :
    Update bs sixProfile 6 6 (specialGate bs) := by
  intro u c xs ys _ _
  obtain ⟨a,z,hz,k,eq⟩ := real_special (spec u bs) c xs ys
  let v : SpecialArgs α→ℝ := Sum.elim u (Sum.elim (fun _ => a) k)
  let f := prodAt (spec u bs) 4 4 xs ys
  have model : spec v (specialGate bs) = (f-z)::spec u bs := by
    unfold specialGate
    change _ :: spec v (liftBasis _ _) = _
    rw [spec_lift]
    congr 1
    change Polynomial.map _ (_+_) = _
    simp only [smul_eq_C_mul,Polynomial.map_add, Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_C,map_factor,List.map_nil,Polynomial.map_sum,Polynomial.map_X,MvPolynomial.eval_X]
    change Normal.factor (spec v (liftBasis _ bs)) 4 [] ^ 2 + C a *
      (Normal.factor (spec v (liftBasis _ bs)) 4 [] *
        Normal.factor (spec v (liftBasis _ bs)) 3 []) +
      ∑ i : gaps 8 sixProfile, C (k i)*X^(i:ℕ) = f-z
    rw [spec_lift]
    rw [show v ∘ Sum.inl = u from rfl]
    unfold f prodAt
    simp only [smul_eq_C_mul] at eq
    linear_combination -eq
  refine ⟨v,?_,?_⟩
  · rw [model]
    exact compatible_correction c (by decide : Growing sixProfile 6 6) xs ys hz
  · rw [model]; exact preserve_old hz

end
end MultiplicationBudget.Histories
