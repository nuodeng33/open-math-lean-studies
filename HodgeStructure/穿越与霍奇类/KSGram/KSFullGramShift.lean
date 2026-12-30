import KSFullGramBalance

namespace KSGram
open KSFull KSClifford KSTorus Finset
open scoped Matrix
noncomputable section

abbrev Fourth := KSClifford.Tensor ℝ C

def pull (g : M ℝ) : Module.End ℝ Fourth where
  toFun q a b c d :=
    read₄ q (gᵀ *ᵥ lattice (unitCoord a)) (gᵀ *ᵥ lattice (unitCoord b))
      (gᵀ *ᵥ lattice (unitCoord c)) (gᵀ *ᵥ lattice (unitCoord d))
  map_add' q r := by
    funext i j k l
    have p := read₄_linear q r 1 1 (gᵀ *ᵥ lattice (unitCoord i)) (gᵀ *ᵥ lattice (unitCoord j))
      (gᵀ *ᵥ lattice (unitCoord k)) (gᵀ *ᵥ lattice (unitCoord l))
    simp only [one_mul] at p
    exact p
  map_smul' s q := by
    funext i j k l
    have p := read₄_linear q q s 0 (gᵀ *ᵥ lattice (unitCoord i)) (gᵀ *ᵥ lattice (unitCoord j))
      (gᵀ *ᵥ lattice (unitCoord k)) (gᵀ *ᵥ lattice (unitCoord l))
    simp only [zero_mul,add_zero] at p
    exact p

theorem pullAt (g : M ℝ) (q : Fourth) (a b c d : C) :
    pull g q a b c d =
      read₄ q (gᵀ *ᵥ lattice (unitCoord a)) (gᵀ *ᵥ lattice (unitCoord b))
        (gᵀ *ᵥ lattice (unitCoord c)) (gᵀ *ᵥ lattice (unitCoord d)) := rfl

theorem pullScale {g : M ℝ} {q : Fourth} {r : ℝ} (h : scales g r q) :
    pull g q = r • q := by
  funext a b c d
  rw [pullAt,h,onCoordinates]
  rfl

theorem pullSq (g X : M ℝ) : pull g (sq4 X) = sq4 (g * X * gᵀ) := by
  funext a b c d
  rw [pullAt,←onCoordinates (sq4 (g * X * gᵀ))]
  simp only [read₄_square,evaluate₂]

def quarter (g : M ℝ) : Module.End ℝ Fourth :=
  (1/2:ℝ) • (LinearMap.id + pull g) - (1/8:ℝ) • (pull (1+g) + pull (1-g))

theorem quarterAt (g : M ℝ) (q : Fourth) :
    quarter g q = (1/2:ℝ) • (q + pull g q) - (1/8:ℝ) • (pull (1+g) q + pull (1-g) q) := rfl

theorem fixes {g : M ℝ} {q : Fourth} (k : scales g 1 q) (a : scales (1+g) 0 q)
    (b : scales (1-g) 0 q) : quarter g q = q := by
  rw [quarterAt,pullScale k,pullScale a,pullScale b]
  module

end
end KSGram
