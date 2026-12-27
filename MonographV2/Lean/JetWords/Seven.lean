import JetWords.Forms
import GraphRealValuation

namespace JetWords.Seven
open ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def pairOf (q : ℚ) : Pair := (q.num, ↑q.den)

theorem pair_cast (q : ℚ) : ratio (pairOf q) = (q:ℝ) := by
  have h := congrArg (fun t : ℚ => (t:ℝ)) (Rat.num_div_den q)
  simpa [pairOf,ratio] using h

def entryOf (c : ℕ → ℚ) (a : ℕ → Fin 74 → ℚ)
    (xs : Array Input) (i : Fin 75) : Prop :=
  Component (xs.getD i.val default).center (pairOf (c i.val)) ∧
  ∀ j : Fin 74, Component ((xs.getD i.val default).atIndex j.val)
    (pairOf (a i.val j))

instance (c : ℕ → ℚ) (a : ℕ → Fin 74 → ℚ)
    (xs : Array Input) (i : Fin 75) : Decidable (entryOf c a xs i) := by
  unfold entryOf
  infer_instance

def table (B : Matrix (Fin 36) (Fin 36) ℤ) (den : ℤ) (r : Fin 36 → ℚ) (d : Test) : Prop :=
  (∀ i j : Fin 36, d.weight i.val j.val = B i j) ∧ d.denominator = den ∧
    ∀ i : Fin 36, d.r i.val = pairOf (r i)

def rowPair (a : ℕ → Fin 74 → ℚ) (i j : ℕ) : Pair :=
  if h : j < 74 then pairOf (a i ⟨j,h⟩) else (0,1)

theorem entry_matches (k : ℕ) (c : ℕ → ℚ) (a : ℕ → Fin 74 → ℚ) (xs : Array Input)
    (i : Fin 75) (h : entryOf c a xs i) :
    Match ⟨74,k⟩ (xs.getD i.val default) (pairOf (c i.val)) (rowPair a i.val) := by
  refine ⟨h.1,?_⟩
  intro j
  rw [rowPair,dite_eq_left (show j.val < 74 from j.isLt)]
  exact h.2 j

theorem expected_analytic (k : ℕ) (c : ℕ → ℚ) (a : ℕ → Fin 74 → ℚ)
    (v : Fin 74 → ℝ) (i : ℕ) :
    (c i:ℝ) + ∑ j : Fin 74, (a i j:ℝ)*v j =
      expected (m:=⟨74,k⟩) v (pairOf (c i)) (rowPair a i) := by
  rw [expected, pair_cast]
  apply congrArg (fun z : ℝ => (c i:ℝ) + z)
  apply Finset.sum_congr rfl
  intro j _
  rw [rowPair,dite_eq_left j.isLt, pair_cast]

def realInverse (B : Matrix (Fin 36) (Fin 36) ℤ) (den : ℤ) :
    Matrix (Fin 36) (Fin 36) ℝ := ((den:ℝ)⁻¹) • B.map (fun z : ℤ => (z:ℝ))

def wrap (M : Array (Array ℤ)) (D : ℤ) (R : Array Pair) : Test :=
  ⟨36,0,M,D,R,true⟩

theorem transfer {k : ℕ} {xs : Array Input} {ops : Array GraphOp} {ends : Array ℕ}
    {M : Array (Array ℤ)} {D : ℤ} {R : Array Pair}
    {c : ℕ → ℚ} {a : ℕ → Fin 74 → ℚ}
    {B : Matrix (Fin 36) (Fin 36) ℤ} {den : ℤ} {r : Fin 36 → ℚ}
    (hcal : ∀ i : Fin 75, entryOf c a xs i)
    (ht : table B den r (wrap M D R)) (hgraph : GraphTopological ops)
    (hn : fits 75 ops = true) (he : ends.size = 37)
    (hpass : accepts ⟨74,k⟩ xs ops ends (wrap M D R) = true)
    {v : Fin 74 → ℝ} (hv : ∀ i, |v i| ≤ 1) (x : ℕ → ℝ)
    (hx : ∀ i : Fin 75, x i.val = (c i.val:ℝ) + ∑ j : Fin 74, (a i.val j:ℝ) * v j) :
    (∀ i : Fin 36,
      |((realInverse B den).mulVec (fun j => evalGraphReal ops x ends[j.val]!)) i -
        (r i:ℝ) * v (Fin.castAdd 38 i)| < (r i:ℝ)) ∧
      0 < evalGraphReal ops x ends[36]! := by
  have hc : ∀ j : Fin 75, Match ⟨74,k⟩ (xs.getD j.val default) (pairOf (c j.val))
      (rowPair a j.val) := fun i => entry_matches k c a xs i (hcal i)
  have h := from_forms hpass hn (fun j => pairOf (c j)) (rowPair a) hc (v:=v) hv
    (evalGraphReal_realizes ops x hgraph) (fun i => (hx i).trans (expected_analytic k c a v i))
  have heq (j : ℕ) (hj : j < 37) : ends.getD j 0 = ends[j]! := by
    have hlt : j < ends.size := by omega
    simp [Array.getD,hlt]
  constructor
  · intro i
    obtain ⟨hi,-,row⟩ := h.1 i
    let d := wrap M D R
    have hR : d.radiusReal i.val = (r i:ℝ) := by
      rw [Test.radiusReal,ht.2.2 i]
      exact pair_cast _
    have hM (j : Fin 36) : d.inverseReal i.val j.val =
        realInverse B den i j := by
      rw [Test.inverseReal,ht.2.1,ht.1 i j]
      simp only [realInverse,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,div_eq_inv_mul]
    have hE (j : Fin 36) : ends.getD j.val 0 = ends[j.val]! := heq _ (by omega)
    have idx : (⟨(wrap M D R).offset+i.val,hi⟩ : Fin 74) = Fin.castAdd 38 i :=
      Fin.ext (Nat.zero_add i.val)
    rw [hR,idx] at row
    change |(r i:ℝ)*v (Fin.castAdd 38 i) -
      ∑ j : Fin 36, d.inverseReal i.val j.val *
        evalGraphReal ops x (ends.getD j.val 0)| < (r i:ℝ) at row
    simp_rw [hM,hE] at row
    rw [abs_sub_comm]
    exact row
  · rw [← heq 36 (by decide)]
    exact h.2 rfl

#print axioms transfer
end
end JetWords.Seven
