import KSFullSigmaSubgroup

namespace KSDegree
open KSSeed
noncomputable section

variable {H : AddSubgroup Period}

theorem twoScales (h : CharacterOn H) (k l : Repeats H) :
    (scaledLine h k).pull (times l.n l.positive) =
      (scaledLine h l).pull (times k.n k.positive) := by
  suffices t : ((scaledLine h k).pull (times l.n l.positive)).F =
        ((scaledLine h l).pull (times k.n k.positive)).F by
    cases t1 : ((scaledLine h k).pull (times l.n l.positive)) with
    | mk a _ _ _ =>
      cases t2 : ((scaledLine h l).pull (times k.n k.positive)) with
      | mk b _ _ _ =>
        rw [t1,t2] at t
        change a = b at t
        subst b
        rfl
  funext a z
  change h.F (⟨k.n • (l.n • a),_⟩ : H) ((k.n:ℂ) • (l.n:ℂ) • z) =
    h.F (⟨l.n • (k.n • a),_⟩ : H) ((l.n:ℂ) • (k.n:ℂ) • z)
  congr 1
  · exact Subtype.ext (smul_comm _ _ _)
  exact smul_comm _ _ _

def normalized (h : CharacterOn H) (k : Repeats H) (a b : Period) : ℚ :=
  ((scaledLine h k).D a b : ℚ)/(k.n:ℚ)^2

theorem normalizedEq (h : CharacterOn H) (k l : Repeats H) (a b : Period) :
    normalized h k a b = normalized h l a b := by
  have p := congrArg (fun L => Line.D L a b) (twoScales h k l)
  simp only [timesD] at p
  have r : (k.n:ℚ) ≠ 0 := by exact_mod_cast k.positive.ne'
  have t : (l.n:ℚ) ≠ 0 := by exact_mod_cast l.positive.ne'
  unfold normalized
  rw [div_eq_div_iff (pow_ne_zero _ r) (pow_ne_zero _ t),mul_comm,mul_comm _ ((k.n:ℚ)^2)]
  exact_mod_cast p

theorem strict (j : Bool) (H : AddSubgroup Period) [Finite (Period ⧸ H)]
    (h : CharacterOn H) (w : Pair → Column) :
    let d := normalized h (someScale H)
    (carries (before j).pull h w → 2*d X XI+d Y YI < 1/2) ∧
    (carries (mid j).twist h w → d X XI+d Y YI < 0) := by
  let k := someScale H
  have p : 0 < (k.n:ℚ)^2 := pow_pos (by exact_mod_cast k.positive) _
  obtain ⟨a,b⟩ := onAllFiniteCovers j H h w
  dsimp only [normalized]
  constructor
  · intro e
    rw [←mul_div_assoc,←add_div,div_lt_div_iff₀ p (by norm_num),one_mul,mul_comm]
    exact_mod_cast a e
  intro e
  rw [←add_div,div_lt_iff₀ p,zero_mul]
  exact_mod_cast b e

end
end KSDegree