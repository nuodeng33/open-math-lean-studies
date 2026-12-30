import KSFullHeightTriangular

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

structure Data (I B : Type*) where
  row : I → B → ℤ
  seed : I → Bool
  dual : I → Bool
  offset : I → Pair

namespace Data
variable {I B : Type*} [Fintype B] (D : Data I B)

def slots (i : I) := slot (D.row i) (mid (D.seed i)) (D.offset i) (D.dual i)

def traceLine (c : B → ℤ) (t : Ambient B) (u : Bits I) (i : I) :=
  stripe (reparam (detLine (mid (D.seed i))) (coeff (D.row i) c)
    ((D.slots i).value t)) (D.dual i) (u i)

def tracePoint (t : Ambient B) (c : B → ℤ) (z : Pair) := t + KSOuter.column c z

omit [Fintype B] in
theorem tracePeriod (t : Ambient B) (c : B → ℤ) (z : Pair) (a : Period) :
    tracePoint t c (z+displacement a) = tracePoint t c z+embed (raise c a) := by
  rw [tracePoint,tracePoint,map_add,columnMap,add_assoc]

theorem atEntry (r c : B → ℤ) (a : Period) :
    KSOuter.act r (raise c a) = coeff r c • a := by
  apply displacementInjective
  rw [←latticeLine,←columnMap,lineColumn]
  change (_:ℂ) • periods a = periods (_ • a)
  rw [map_zsmul,Int.cast_smul_eq_zsmul]

theorem atLabel (t : Ambient B) (c : B → ℤ) (i : I) (z : Pair) :
    (D.slots i).value (tracePoint t c z) =
      (coeff (D.row i) c:ℂ) • z + (D.slots i).value t := by
  change line (D.row i) (t+KSOuter.column c z)+_ = _+(line (D.row i) t+_)
  rw [map_add,lineColumn]
  abel

theorem diagonalEntry (t : Ambient B) (c : B → ℤ) (i : I)
    (u : Bits I) (a : Period) (z : Pair) :
    (D.slots i).transport (raise c a) (tracePoint t c z) (u i) (u i) =
      (D.traceLine c t u i).F a z := by
  rw [Slot.transport,D.atLabel,diagonal]
  have e : (D.slots i).row (raise c a) = coeff (D.row i) c • a := atEntry _ _ _
  rw [e,show (D.slots i).dual = D.dual i from rfl]
  unfold traceLine stripe
  dsimp only
  split <;> rfl

variable [Fintype I]

def mass (c : B → ℤ) := ∑ i, (coeff (D.row i) c)^2

theorem diagonalTensor (t : Ambient B) (c : B → ℤ) (u : Bits I) (a : Period) (z : Pair) :
    transition D.slots (raise c a) (tracePoint t c z) u u =
      (pack (D.traceLine c t u)).F a z := by
  simp only [transition,tensor,Matrix.of_apply,D.diagonalEntry,pack]

theorem upper (t : Ambient B) (c : B → ℤ) (u : Bits I) :
    test (pack (D.traceLine c t u)) ≤ 2*D.mass c := by
  rw [testPack,mass,mul_sum]
  exact sum_le_sum fun _ _ => stripeUpper _ _ _ _ _

theorem maximal (t : Ambient B) (c : B → ℤ) :
    test (pack (D.traceLine c t (origin D.dual))) = 2*D.mass c := by
  rw [testPack,mass,mul_sum]
  exact sum_congr rfl fun i _ => by rw [traceLine,stripeTest,ite_eq_left (show origin D.dual i = head (D.dual i) from rfl)]

end Data

end
end KSHeight