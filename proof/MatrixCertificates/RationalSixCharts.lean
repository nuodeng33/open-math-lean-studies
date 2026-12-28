module

public import MatrixCertificates.MultiplicationUpper
import all MatrixCertificates.MultiplicationSymbolicCharts

/-! Rational polynomial charts evaluated at arbitrary real weights. The
rational coefficient ring is essential for the definition in BELLMAN.md.
The expansion follows MultiplicationSymbolicCharts and retains the same
factor supports, output parameters and free real specializations. -/

@[expose] public section

namespace MultiplicationBudget.RationalChart
open Polynomial MultiplicationBudget.Normal
open MultiplicationBudget.Symbolic (New Out map_factor map_linear list_get_cast)
noncomputable section

abbrev Coeff (ι : Type) := MvPolynomial ι ℚ
abbrev Basis (ι : Type) := List (Polynomial (Coeff ι))

def evaluate {ι : Type} (u : ι → ℝ) : Coeff ι →+* ℝ :=
  (MvPolynomial.aeval u).toRingHom

@[simp] theorem evaluate_X {ι : Type} (u : ι → ℝ) (i : ι) :
    evaluate u (MvPolynomial.X i) = u i := MvPolynomial.aeval_X u i

def spec {ι : Type} (u : ι → ℝ) (bs : Basis ι) : List ℝ[X] :=
  bs.map fun b=>b.map (evaluate u)

theorem length_spec {ι : Type} (u : ι → ℝ) (bs : Basis ι) :
    (spec u bs).length = bs.length := List.length_map _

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
  exact MvPolynomial.aeval_rename _ _ _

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

def finalPoly {α : Type} (bs : Basis α) : Polynomial (Coeff (Out α bs.length)) :=
  C (MvPolynomial.X (Sum.inr (Sum.inl ()))) +
  linearPart (liftBasis (Sum.inl : α → Out α bs.length) bs)
    (List.ofFn fun k : Fin bs.length=>MvPolynomial.X (Sum.inr (Sum.inr k)))

theorem output_reproduces {α : Type} (bs : Basis α) (u : α→ℝ) (p : ℝ[X])
    (hp : p ∈ spanList (spec u bs)) :
    ∃ w : Out α bs.length→ℝ, (finalPoly bs).map (evaluate w) = p := by
  obtain ⟨c,cs,hl,ep⟩ := repr_linear hp
  rw [length_spec] at hl
  let w : Out α bs.length→ℝ := Sum.elim u (Sum.elim (fun _=>c) (fun k=>cs.get (Fin.cast hl.symm k)))
  refine ⟨w,?_⟩
  rw [ep,finalPoly,Polynomial.map_add,Polynomial.map_C,map_linear]
  change C _ + linearPart (spec w (liftBasis _ bs)) _ = _
  rw [spec_lift]
  simp only [List.map_ofFn,Function.comp_def,evaluate_X]
  change C c + linearPart (spec u bs) (List.ofFn fun k=>cs.get (Fin.cast hl.symm k)) = _
  congr 2
  exact list_get_cast cs hl

end
end MultiplicationBudget.RationalChart
