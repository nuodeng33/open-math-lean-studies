import KSFullOuterTable

namespace KSOuter
open KSSeed
open scoped Matrix
noncomputable section

variable {B C I J : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

def plus (A : Endo B) (D : Endo C) : Endo (B ⊕ C) := Matrix.fromBlocks A 0 0 D

omit [DecidableEq B] [DecidableEq C] in
theorem plusMul (A E : Endo B) (D F : Endo C) :
    plus A D * plus E F = plus (A*E) (D*F) := by
  simp [plus,Matrix.fromBlocks_multiply]

omit [Fintype B] [Fintype C] in
theorem plusOne (n : ℤ) :
    plus (n • (1:Endo B)) (n • (1:Endo C)) = n • 1 := by
  rw [plus,←Matrix.fromBlocks_one,Matrix.fromBlocks_smul,smul_zero,smul_zero]

def joint (U : Frame B) (V : Frame C) (n : U.n = V.n) : Frame (B ⊕ C) where
  rows := plus U.rows V.rows
  reverse := plus U.reverse V.reverse
  n := U.n
  hn := U.hn
  rp := by rw [plusMul,U.rp,V.rp,←n,plusOne]
  pr := by rw [plusMul,U.pr,V.pr,←n,plusOne]

def join (U : Shape I B) (V : Shape J C) (n : U.chart.n = V.chart.n) :
    Shape (I ⊕ J) (B ⊕ C) where
  chart := joint U.chart V.chart n
  free := Sum.elim U.free V.free
  label := ⟨Sum.map U.label V.label,U.label.injective.sumMap V.label.injective⟩
  valid i := by
    cases i with
    | inl a => exact U.valid a
    | inr b => exact V.valid b

theorem sizeLemma (b : Bool) (s : Vertex) : (vertex b s).chart.n = 2 := by
  change (2:ℕ) = 2
  rfl

def pair (s t : Vertex) : Shape (active s ⊕ active t) (Fin 4 ⊕ Fin 4) :=
  join (vertex false s) (vertex true t) ((sizeLemma false s).trans (sizeLemma true t).symm)

theorem pairRank (s t : Vertex) :
    Fintype.card (Bits (active s ⊕ active t)) =
      2^(4-2*level s) * 2^(4-2*level t) := by
  simp [Bits,active,pow_add]

def signed (s : Vertex) (i : active s) : Bool :=
  if s=0 then decide (2 ≤ i.val)
  else if s=1 then decide (i.val < 2)
  else decide (i.val = 1)

def jointSeeds (s t : Vertex) : (active s ⊕ active t) → LatticeMap :=
  Sum.elim (fun _ => mid false) (fun _ => mid true)

def handed (s t : Vertex) : (active s ⊕ active t) → Bool :=
  Sum.elim (signed s) (fun i => !(signed t i))

theorem allPairs (s t : Vertex) : (pair s t).property :=
  (pair s t).affineSimple

end
end KSOuter