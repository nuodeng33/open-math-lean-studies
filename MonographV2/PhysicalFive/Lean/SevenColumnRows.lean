import SevenColumnFactors

/-! Propagation of all columns through the physical row convolution. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
open Radial (degreeAt address)
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

def sum (a : ℕ → Block) : ℕ → Block
  | 0 => val 0
  | n+1 => (sum a n).add (a n)

def jTrim (b : ℕ) (f : ℕ → Block) (i : ℕ) := if degreeAt i ≤ b then f i else val 0

def prod (z : Input Block) (n : ℕ) :=
  Block.sum (fun i => (jTrim 24 (upper z) i).mul (jTrim 20 (lower z) (n-i))) (n+1)

def ind (i j : ℕ) := if i = j then val 1 else val 0

def hj (w : Fin 11 → Block) (i : ℕ) :=
  ((((val 1).mul (ind i 2)).add ((w 0).mul (ind i 13))).add
    ((w 3).mul (ind i 25))).add ((w 6).mul (ind i 36))

def tj (w : Fin 11 → Block) (i : ℕ) :=
  let g := (((w 6).add ((w 3).mul (w 1))).add ((w 0).mul (w 4))).sub
    (((val 2).mul (w 0)).mul (w 3))
  (((((((val 1).mul (ind i 3)).add ((w 1).mul (ind i 14))).add
    ((w 2).mul (ind i 13))).add ((w 4).mul (ind i 26))).add
    ((w 5).mul (ind i 25))).add (g.mul (ind i 37))).add ((w 7).mul (ind i 36))

def modelJ (z : Input Block) (i : Fin 39) :=
  let n := address (Physical45.slot i)
  (prod z n).add (((z.1 9).mul (tj z.1 n)).add ((z.1 10).mul (hj z.1 n)))

def shapeJ (z : Input Block) (i : Fin 4) := lower z (4-i.val)



theorem check_indicator (n m j : ℕ) :
    Check j (ind n m) (Jet.ind n m) (Jet.ind n m) (Jet.ind n m) := by
  unfold ind Jet.ind
  split <;> first | exact Check.val 0 | exact Check.val 1

variable {j : ℕ} {x : Input Block} {f g r : Input Jet}

theorem check_sum {a : ℕ → Block} {b c d : ℕ → Jet} (m : ℕ)
    (h : ∀ i < m, Check j (a i) (b i) (c i) (d i)) :
    Check j (sum a m) (Jet.sum b m) (Jet.sum c m) (Jet.sum d m) := by
  induction m with
  | zero => exact Check.val 0
  | succ m ih => exact (ih (fun i hi => h i (by omega))).add (h m (by omega))

namespace CheckInput
theorem checkH (h : CheckInput j x f g r) (n : ℕ) :
    Check j (hj x.1 n) (Jet.hj f.1 n) (Jet.hj g.1 n) (Jet.hj r.1 n) :=
  ((((Check.val 1).mul (check_indicator n 2 j)).add ((h.w 0).mul (check_indicator n 13 j))).add
    ((h.w 3).mul (check_indicator n 25 j))).add ((h.w 6).mul (check_indicator n 36 j))

theorem checkT (h : CheckInput j x f g r) (n : ℕ) :
    Check j (tj x.1 n) (Jet.tj f.1 n) (Jet.tj g.1 n) (Jet.tj r.1 n) := by
  have g := (((h.w 6).add ((h.w 3).mul (h.w 1))).add ((h.w 0).mul (h.w 4))).sub
    (((Check.val 2).mul (h.w 0)).mul (h.w 3))
  exact (((((((Check.val 1).mul (check_indicator n 3 j)).add ((h.w 1).mul (check_indicator n 14 j))).add
    ((h.w 2).mul (check_indicator n 13 j))).add ((h.w 4).mul (check_indicator n 26 j))).add
    ((h.w 5).mul (check_indicator n 25 j))).add (g.mul (check_indicator n 37 j))).add
      ((h.w 7).mul (check_indicator n 36 j))

theorem convolution (h : CheckInput j x f g r) (n : ℕ) (hn : n < 48) :
    Check j (prod x n) (Jet.prod f n) (Jet.prod g n) (Jet.prod r n) := by
  unfold prod Jet.prod
  apply check_sum
  intro i hi
  have a : Check j (jTrim 24 (upper x) i) (Jet.jTrim 24 (Jet.upper f) i)
      (Jet.jTrim 24 (Jet.upper g) i) (Jet.jTrim 24 (Jet.upper r) i) := by
    unfold jTrim Jet.jTrim
    split
    · exact (h.factors (i:=i) (by omega) (by assumption)).2
    exact Check.val 0
  have b : Check j (jTrim 20 (lower x) (n-i)) (Jet.jTrim 20 (Jet.lower f) (n-i))
      (Jet.jTrim 20 (Jet.lower g) (n-i)) (Jet.jTrim 20 (Jet.lower r) (n-i)) := by
    unfold jTrim Jet.jTrim
    split
    · exact (h.factors (i:=n-i) (by omega) (by omega)).1
    exact Check.val 0
  exact a.mul b

theorem model (h : CheckInput j x f g r) (i : Fin 39) :
    Check j (modelJ x i) (Jet.modelJ f i) (Jet.modelJ g i) (Jet.modelJ r i) := by
  have ha : address (Physical45.slot i) < 48 := by
    obtain ⟨_,hb,_⟩ := slot_bounds i
    unfold address
    omega
  exact (h.convolution _ ha).add (((h.w 9).mul (h.checkT _)).add ((h.w 10).mul (h.checkH _)))

theorem shape (h : CheckInput j x f g r) :
    Check j (shapeJ x 0) (Jet.shapeJ f 0) (Jet.shapeJ g 0) (Jet.shapeJ r 0) :=
  (h.factors (i:=4) (by decide) (by decide)).1

#print axioms model
#print axioms shape
end CheckInput
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
