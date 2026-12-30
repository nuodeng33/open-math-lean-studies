import KSFullOuterEnd

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

variable {B I : Type*} [Fintype B]

def line (r : B → ℤ) : Ambient B →L[ℂ] Pair :=
  ∑ j, (r j:ℂ) • ContinuousLinearMap.proj j

def act (r : B → ℤ) : Lattice B →+ Period where
  toFun z := ∑ j, r j • z j
  map_zero' := by simp
  map_add' := by intro a b;simp [smul_add,Finset.sum_add_distrib]

theorem lineApply (r : B → ℤ) (z : Ambient B) :
    line r z = ∑ j, (r j:ℂ) • z j := by
  simp [line]

theorem latticeLine (r : B → ℤ) (a : Lattice B) :
    line r (embed a) = displacement (act r a) := by
  rw [lineApply]
  change (∑ j, (r j:ℂ) • KSDegree.periods (a j)) =
    KSDegree.periods (∑ j, r j • a j)
  simp only [map_sum,map_zsmul,Int.cast_smul_eq_zsmul]

def slot (r : B → ℤ) (m : LatticeMap) (z : Pair) (b : Bool) : Slot B :=
  ⟨line r,act r,latticeLine r,z,m,b⟩

def column (c : B → ℤ) : Pair →L[ℂ] Ambient B :=
  ContinuousLinearMap.pi fun j => (c j:ℂ) • ContinuousLinearMap.id ℂ Pair

def raise (c : B → ℤ) : Period →+ Lattice B where
  toFun a j := c j • a
  map_zero' := by funext j;simp
  map_add' := by intro a b;funext j;simp [smul_add]

omit [Fintype B] in
theorem columnMap (c : B → ℤ) (a : Period) :
    column c (displacement a) = embed (raise c a) := by
  funext j
  change (c j:ℂ) • KSDegree.periods a = KSDegree.periods (c j • a)
  rw [map_zsmul,Int.cast_smul_eq_zsmul]

def coeff (r c : B → ℤ) := ∑ j, r j*c j

theorem lineColumn (r c : B → ℤ) (v : Pair) :
    line r (column c v) = (coeff r c:ℂ) • v := by
  rw [lineApply,coeff,Int.cast_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change (r i:ℂ) • (c i:ℂ) • v = ((r i*c i:ℤ):ℂ) • v
  rw [smul_smul,Int.cast_mul]

structure DualRows (R : I → B → ℤ) where
  columns : I → B → ℤ
  scales : I → ℕ
  positive : ∀ i, 0 < scales i
  diag : ∀ i, coeff (R i) (columns i) = scales i
  off : ∀ i j, j ≠ i → coeff (R j) (columns i) = 0

def rowSplit (R : I → B → ℤ) (S : DualRows R) (m : I → LatticeMap) (z : I → Pair)
    (b : I → Bool) (i : I) : Splits (fun j => slot (R j) (m j) (z j) (b j)) i where
  lift := column (S.columns i)
  latticeLift := raise (S.columns i)
  commutes := columnMap _
  n := S.scales i
  hn := S.positive i
  selected v := by
    change line (R i) (column (S.columns i) v) = _
    rw [lineColumn,S.diag,Int.cast_natCast]
  other j hj v := by
    change line (R j) (column (S.columns i) v) = _
    rw [lineColumn,S.off i j hj,Int.cast_zero,zero_smul]

variable [Fintype I] [DecidableEq I]

theorem separateRows (R : I → B → ℤ) (S : DualRows R) (m : I → LatticeMap)
    (z : I → Pair) (b : I → Bool)
    (H : AddSubgroup (Lattice B)) [Finite (Lattice B ⧸ H)]
    (φ : H → Ambient B → ℂ) (G : Ambient B → Tensor I)
    (p : Twisted (fun j => slot (R j) (m j) (z j) (b j)) H φ G) :
    ∃ c : ℂ, ∀ x, G x = c • (1:Tensor I) :=
  simpleOn _ (rowSplit R S m z b) H φ G p

end
end KSOuter