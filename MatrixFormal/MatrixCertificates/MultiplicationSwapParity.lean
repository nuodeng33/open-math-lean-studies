import MatrixCertificates.MultiplicationOddFiber

/-! Factor exchange in the two normalized degree-32 charts with equal heads.
The exceptional polynomial is defined over the reals, but contains the real
targets of all complex fixed points. -/

namespace MultiplicationBudget.SwapParity
open OddFiber
noncomputable section

inductive Family | A | C deriving DecidableEq

def shape : Family → Rank32.Shape
  | .A => .square16
  | .C => .product24

private def perm : Family → Fin 33 → Fin 33
  | .A => ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,20,21,22,23,24,15,16,17,18,19,25,26,27,28,29,30,31,32]
  | .C => ![0,1,2,3,4,5,6,7,8,13,14,15,16,9,10,11,12,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]

private theorem perm_inv (k : Family) : Function.Involutive (perm k) := by
  unfold Function.Involutive
  cases k <;> decide

private def swap (k : Family) (z : Fin 33 → ℂ) : Fin 33 → ℂ := z ∘ perm k

private theorem inv (k : Family) : Function.Involutive (swap k) := by
  intro z; funext i; exact congrArg z (perm_inv k i)

private def raw {K : Type*} [Zero K] [One K] [Add K] (z : Fin 33 → K) (i : Fin 35) : K :=
  if i.val = 0 then z 0
  else if i.val = 1 then 0
  else if i.val = 2 then z 1
  else if i.val = 3 then z 3 + 1
  else z ⟨i.val - 2,by omega⟩

private theorem eval_raw (z : Fin 33 → ℂ) (i : Fin 35) :
    MvPolynomial.eval₂Hom Complex.ofRealHom z (normalizedWeights i) = raw z i := by
  unfold normalizedWeights raw
  split_ifs <;> simp

private theorem eval_rows (s : Rank32.Shape) (z : Fin 33 → ℂ) (i : Fin 33) :
    MvPolynomial.eval₂Hom Complex.ofRealHom z (wireRows s normalizedWeights i) =
      (Rank32.wire s (fun j => Polynomial.C (raw z j)) Polynomial.X).coeff i := by
  let e := MvPolynomial.eval₂Hom Complex.ofRealHom z
  let φ := Polynomial.mapRingHom e
  have eq := Rank32.wire_map s φ φ.map_add φ.map_mul (fun j => Polynomial.C (normalizedWeights j)) Polynomial.X
  have params : φ ∘ (fun j => Polynomial.C (normalizedWeights j)) = fun j => Polynomial.C (raw z j) := by
    funext j; simp [φ,e,eval_raw]
  rw [params,show φ Polynomial.X = Polynomial.X by simp [φ]] at eq
  exact (Polynomial.coeff_map (p := Rank32.wire s (fun j => Polynomial.C (normalizedWeights j)) Polynomial.X)
    (f:=e) i).symm.trans (congrArg (fun p => p.coeff i) eq)

private theorem exchange {K R : Type*} [Zero K] [One K] [Add K] [CommSemiring R]
    (k : Family) (z : Fin 33 → K) (f : K → R) (x : R) :
    Rank32.wire (shape k) (fun j => f (raw (z ∘ perm k) j)) x =
    Rank32.wire (shape k) (fun j => f (raw z j)) x := by
  cases k <;> dsimp only [shape,Rank32.wire]
  all_goals repeat' first | rfl | exact mul_comm _ _ | apply congrArg₂ (· + ·) | apply congrArg₂ (· * ·)

private abbrev F (k : Family) := wireRows (shape k) normalizedWeights
private abbrev S (k : Family) (v : Fin 33 → ℝ) := fiber (F k) Set.univ v

private theorem stable (k : Family) (v : Fin 33 → ℝ) : Set.MapsTo (swap k) (S k v) (S k v) := by
  rintro z ⟨_,hz⟩
  refine ⟨Set.mem_univ _, fun i => ?_⟩
  have eq := congrArg (fun p : Polynomial ℂ => p.coeff i) (exchange k z Polynomial.C Polynomial.X)
  exact (eval_rows _ _ _).trans (eq.trans ((eval_rows _ _ _).symm.trans (hz i)))

private def left : Family → Fin 32 | .A => 15 | .C => 9
private def right : Family → Fin 32 | .A => 20 | .C => 13

private def pack (k : Family) (i : Fin 33) : Fin 32 :=
  if i = (right k).castSucc then left k
  else if h : i.val < 32 then ⟨i.val,h⟩ else right k

private def restore (k : Family) (j : Fin 32) : Fin 33 :=
  if j = right k then Fin.last 32 else j.castSucc

private theorem restore_pack (k : Family) : ∀ i, restore k (pack k i) =
    if i = (right k).castSucc then (left k).castSucc else i := by
  cases k <;> decide

private theorem coordinate_eq (k : Family) (z : Fin 33 → ℂ) (fix : swap k z=z) :
    z (left k).castSucc = z (right k).castSucc := by
  cases k with
  | A => exact congrFun fix (20 : Fin 33)
  | C => exact congrFun fix (13 : Fin 33)

private theorem fixed_exception (k : Family) :
    ∃ E : MvPolynomial (Fin 33) ℝ, E ≠ 0 ∧
      ∀ (v : Fin 33 → ℝ) (z : Fin 33 → ℂ), z ∈ S k v → swap k z=z → MvPolynomial.eval v E=0 := by
  let f := fun i => MvPolynomial.rename (pack k) (F k i)
  obtain ⟨E,ne,vanish⟩ := Dimension.chart_relation (by decide : 32 < 33) f
  have identity : MvPolynomial.eval₂ MvPolynomial.C f E = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_zero]
    change MvPolynomial.eval₂ (RingHom.id ℝ) u (MvPolynomial.eval₂ MvPolynomial.C f E)=0
    rw [← MvPolynomial.eval₂_assoc]
    exact vanish u
  refine ⟨E,ne,?_⟩
  intro v z hz fix
  let u := z ∘ restore k
  have recovered : u ∘ pack k = z := by
    funext i
    change z (restore k (pack k i))=z i
    rw [restore_pack]
    by_cases hi : i=(right k).castSucc
    · simpa [hi] using coordinate_eq k z fix
    · simp [hi]
  have val (i : Fin 33) : MvPolynomial.eval₂ Complex.ofRealHom u (f i) = (v i : ℂ) := by
    change MvPolynomial.eval₂ Complex.ofRealHom u (MvPolynomial.rename (pack k) (F k i)) = _
    rw [MvPolynomial.eval₂_rename,recovered]
    exact hz.2 i
  have h : MvPolynomial.eval₂ Complex.ofRealHom (fun i => MvPolynomial.eval₂ Complex.ofRealHom u (f i)) E=0 := by
    rw [MvPolynomial.eval₂_assoc,identity,MvPolynomial.eval₂_zero]
  simp only [val] at h
  apply Complex.ofReal_injective
  exact (MvPolynomial.map_eval₂Hom (RingHom.id ℝ) v Complex.ofRealHom E).trans h

/-- The exceptional polynomial excludes every fixed point of the factor exchange
over a real target, including complex fixed points. -/
theorem generic_even (k : Family) :
    ∃ E : MvPolynomial (Fin 33) ℝ, E ≠ 0 ∧ ∀ v : Fin 33 → ℝ, MvPolynomial.eval v E ≠ 0 →
      (fiber (wireRows (shape k) normalizedWeights) Set.univ v).Finite →
      Even (fiber (wireRows (shape k) normalizedWeights) Set.univ v).ncard := by
  obtain ⟨E,ne,vanish⟩ := fixed_exception k
  refine ⟨E,ne,?_⟩
  intro v good finite
  by_contra not_even
  have odd : Odd (S k v).ncard := Nat.not_even_iff_odd.mp not_even
  obtain ⟨z,hz,fix⟩ := exists_fixed_of_odd (S k v) (swap k) (inv k) (stable k v) finite odd
  exact good (vanish v z hz fix)

/-- Neither equal-head chart satisfies the dense odd-fibre hypothesis on the
leading-nonzero real target locus. -/
theorem no_dense_odd_fibers (k : Family) :
    ¬ ∀ v : Fin 33 → ℝ, v (Fin.last 32) ≠ 0 →
      v ∈ closure (goodTargets (wireRows (shape k) normalizedWeights) Set.univ) := by
  obtain ⟨E,ne,parity⟩ := generic_even k
  let Z := {v : Fin 33 → ℝ | MvPolynomial.eval v E = 0}
  have sub : goodTargets (wireRows (shape k) normalizedWeights) Set.univ ⊆ Z := by
    rintro v ⟨_,finite,odd⟩
    by_contra outside
    exact (Nat.not_odd_iff_even.mpr (parity v outside finite)) odd
  have closed : IsClosed Z := isClosed_eq (MvPolynomial.continuous_eval E) continuous_const
  intro dense
  apply ne
  apply Dimension.zero_of_vanish_on_open E (U:={v : Fin 33 → ℝ | v (Fin.last 32) ≠ 0})
    (isOpen_ne_fun (continuous_apply _) continuous_const) ⟨fun _ => 1,one_ne_zero⟩
  exact fun v lead => closure_minimal sub closed (dense v lead)

#print axioms generic_even
#print axioms no_dense_odd_fibers
end
end MultiplicationBudget.SwapParity
