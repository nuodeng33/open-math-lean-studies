module

public import MatrixCertificates.MultiplicationNormalizedFactors
public import MatrixCertificates.MultiplicationChartDimension
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

namespace MultiplicationBudget.Symbolic
open Polynomial MultiplicationBudget.Normal
noncomputable section

abbrev Coeff (ι : Type) := MvPolynomial ι ℝ
abbrev Basis (ι : Type) := List (Polynomial (Coeff ι))

def spec {ι : Type} (u : ι → ℝ) (bs : Basis ι) : List ℝ[X] :=
  bs.map fun b=>b.map (MvPolynomial.eval u)

theorem length_spec {ι : Type} (u : ι → ℝ) (bs : Basis ι) :
    (spec u bs).length = bs.length := List.length_map _

theorem map_linear {A B : Type*} [CommRing A] [CommRing B] (h : A→+* B)
    (bs : List A[X]) (cs : List A) :
    (linearPart bs cs).map h =
    linearPart (bs.map fun b=>b.map h) (cs.map h) := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [linearPart]
  | cons b bs ih => cases cs <;> simp [linearPart,smul_eq_C_mul,ih]

theorem map_factor {A B : Type*} [CommRing A] [CommRing B] (h : A→+* B)
    (bs : List A[X]) (i : ℕ) (cs : List A) :
    (factor bs i cs).map h =
    factor (bs.map fun b=>b.map h) i (cs.map h) := by
  unfold Normal.factor
  rw [List.length_map,← List.map_drop]
  cases bs.drop (bs.length-i) with
  | nil => simp
  | cons b bs => simp [map_linear]

def liftBasis {α β : Type} (v : α → β) (bs : Basis α) : Basis β :=
  bs.map fun b=>b.map (MvPolynomial.rename v).toRingHom

theorem spec_lift {α β : Type} (v : α → β) (bs : Basis α) (u : β → ℝ) :
    spec u (liftBasis v bs) = spec (u ∘ v) bs := by
  simp only [spec,liftBasis,List.map_map]
  apply List.map_congr_left
  intro p _
  change (p.map _).map _ = p.map _
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro q
  exact MvPolynomial.eval_rename _ _ _

abbrev New (α : Type) (i j : ℕ) := α ⊕ (Fin (i-1) ⊕ Fin (j-1))

def leftParams (α : Type) (i j : ℕ) : List (Coeff (New α i j)) :=
  List.ofFn fun (k : Fin (i-1))=>MvPolynomial.X (Sum.inr (Sum.inl k))
def rightParams (α : Type) (i j : ℕ) : List (Coeff (New α i j)) :=
  List.ofFn fun (k : Fin (j-1))=>MvPolynomial.X (Sum.inr (Sum.inr k))

def addGate {α : Type} (bs : Basis α) (i j : ℕ) : Basis (New α i j) :=
  let old := liftBasis (Sum.inl : α→New α i j) bs
  (factor old i (leftParams α i j) * factor old j (rightParams α i j))::old

theorem spec_addGate {α : Type} (bs : Basis α) (i j : ℕ) (u : New α i j→ℝ) :
    spec u (addGate bs i j) =
       (factor (spec (u ∘ Sum.inl) bs) i
          (List.ofFn fun (k : Fin (i-1))=>u (Sum.inr (Sum.inl k))) *
        factor (spec (u ∘ Sum.inl) bs) j
          (List.ofFn fun (k : Fin (j-1))=>u (Sum.inr (Sum.inr k)))) ::
        spec (u ∘ Sum.inl) bs := by
  unfold addGate
  change _ :: spec u (liftBasis _ _) = _
  rw [spec_lift]
  congr 1
  change Polynomial.map _ (_*_) = _
  rw [Polynomial.map_mul,map_factor,map_factor]
  change factor (spec u (liftBasis _ bs)) _ _ * factor (spec u (liftBasis _ bs)) _ _ = _
  simp [spec_lift,leftParams,rightParams,List.map_ofFn,Function.comp_def]

private theorem list_get_cast {t : ℕ} (a : List ℝ) (h : a.length=t) :
    (List.ofFn fun k : Fin t=>a.get (Fin.cast h.symm k)) = a := by
  subst t
  exact List.ofFn_get _

theorem gate_reproduces {α : Type} (bs : Basis α) (i j : ℕ)
    (u : α→ℝ) (xs ys : List ℝ) (hx : xs.length=i-1) (hy : ys.length=j-1) :
    ∃ w : New α i j → ℝ, spec w (addGate bs i j) =
      factor (spec u bs) i xs * factor (spec u bs) j ys :: spec u bs := by
  let w : New α i j → ℝ := Sum.elim u (Sum.elim
    (fun k=>xs.get (Fin.cast hx.symm k)) (fun k=>ys.get (Fin.cast hy.symm k)))
  refine ⟨w,?_⟩
  rw [spec_addGate]
  change factor (spec u bs) i _ * factor (spec u bs) j _ :: spec u bs = _
  rw [show (List.ofFn fun k : Fin (i-1)=>w (Sum.inr (Sum.inl k)))=xs from list_get_cast xs hx,
      show (List.ofFn fun k : Fin (j-1)=>w (Sum.inr (Sum.inr k)))=ys from list_get_cast ys hy]

abbrev Out (α : Type) (n : ℕ) := α ⊕ (Unit ⊕ Fin n)

def finalPoly {α : Type} (bs : Basis α) : Polynomial (Coeff (Out α bs.length)) :=
  C (MvPolynomial.X (Sum.inr (Sum.inl ()))) +
  linearPart (liftBasis (Sum.inl : α → Out α bs.length) bs)
    (List.ofFn fun k : Fin bs.length=>MvPolynomial.X (Sum.inr (Sum.inr k)))

theorem output_reproduces {α : Type} (bs : Basis α) (u : α→ℝ) (p : ℝ[X])
    (hp : p ∈ spanList (spec u bs)) :
    ∃ w : Out α bs.length→ℝ, (finalPoly bs).map (MvPolynomial.eval w) = p := by
  obtain ⟨c,cs,hl,ep⟩ := repr_linear hp
  rw [length_spec] at hl
  let w : Out α bs.length→ℝ := Sum.elim u (Sum.elim (fun _=>c) (fun k=>cs.get (Fin.cast hl.symm k)))
  refine ⟨w,?_⟩
  rw [ep,finalPoly,Polynomial.map_add,Polynomial.map_C,map_linear]
  change C _ + linearPart (spec w (liftBasis _ bs)) _ = _
  rw [spec_lift]
  simp only [List.map_ofFn,Function.comp_def,MvPolynomial.eval_X]
  change C c + linearPart (spec u bs) (List.ofFn fun k=>cs.get (Fin.cast hl.symm k)) = _
  congr 2
  exact list_get_cast cs hl

end
end MultiplicationBudget.Symbolic
