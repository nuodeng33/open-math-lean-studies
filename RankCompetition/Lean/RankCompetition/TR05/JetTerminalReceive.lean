module

public import RankCompetition.TR05.JetTerminalSignals
public import RankCompetition.TR05.JetTerminalTowers
public import RankCompetition.TR05.JetTerminalCorners

/-!
Read both observations by subtracting opposite derivative columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
variable {W : ℝ → Bands I A B} {i s j : I} {z : Seed A B}

def Carries (W : ℝ → Bands I A B) (i s j : I) (N : ℕ) (z : Seed A B) : Prop :=
  ∀ t, Offers (W t) N (route N i j {s} t) z

variable (h : Carries W i s j N z)
include h

theorem Carries.left (v : A → ℝ) {p : ℕ} (hp : p<N) (t : ℝ) :
    place i (outer v (dy z p)) +
      t^2 • place s (outer v (before (upto (dy z)) p)) +
      t^3 • place j (outer v (before (dy z) p)) ∈ W t := by
  convert (h t).left v p hp using 1
  funext l w
  simp only [place,LinearMap.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,columnX,route_coeff i j _ t l z.1.2 w.2 hp,mem_singleton]
  rw [show (fun t b => (z.1.2 b).coeff t) = dy z from rfl]
  split_ifs <;> simp [outer,dy] <;> ring

theorem Carries.right (v : B → ℝ) {p : ℕ} (hp : p<N) (t : ℝ) :
    place i (outer (dx z p) v) +
      t^2 • place s (outer (before (upto (dx z)) p) v) +
      t^3 • place j (outer (before (dx z) p) v) ∈ W t := by
  convert (h t).right v p hp using 1
  funext l w
  simp only [place,LinearMap.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,columnY,route_coeff i j _ t l z.1.1 w.1 hp,mem_singleton]
  rw [show (fun t a => (z.1.1 a).coeff t) = dx z from rfl]
  split_ifs <;> simp [outer,dx] <;> ring

theorem Carries.pairs : PairMoves N z (tow W s j) := by
  constructor
  · intro p hp t _
    rw [map_zero,smul_zero,add_zero]
    exact (h t).dir s p hp
  · intro p hp t _
    rw [map_zero,zero_add]
    exact (W t).smul_mem _ ((h t).dir j p hp)
  intro p q hp hq t ht
  have hx := (W t).sub_mem (h.left (dx z p) hq t) (h.right (dy z q) hp t)
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,← map_sub,← map_sub] at hx
  apply ((W t).smul_mem_iff (pow_ne_zero 2 ht)).mp
  rw [smul_add,← mul_smul,← pow_succ]
  exact hx

end Terminal

end RankCompetition.TR05.Jet
