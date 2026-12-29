module

public import RankCompetition.TR05.JetTerminalNetMap
public import RankCompetition.TR05.JetTerminalSignals

/-!
Broadcast one motion to the primary rows, keeping its second observation at the final row.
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
namespace Net
variable (W : ℝ → Bands I A B) (F : Finset I) (j : I)

def tow : Submodule ℝ (Grid A B × Grid A B) where
  carrier := {v | ∀ t : ℝ, t ≠ 0 → broadcast F v.1 + t • place j v.2 ∈ W t}
  zero_mem' := fun t _ => by simp
  add_mem' := by
    intro u v h g t ht
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    rw [add_add_add_comm]
    exact (W t).add_mem (h t ht) (g t ht)
  smul_mem' := by
    intro c v h t ht
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    rw [smul_comm t c,← smul_add]
    exact (W t).smul_mem c (h t ht)

section
variable {W : ℝ → Bands I A B} {i j : I} {F : Finset I} {z : Seed A B}

def Carries (W : ℝ → Bands I A B) (i : I) (F : Finset I) (j : I) (N : ℕ) (z : Seed A B) : Prop :=
  ∀ t, Offers (W t) N (route N i j F t) z

variable (h : Carries W i F j N z)
include h

theorem Carries.left (v : A → ℝ) {p : ℕ} (hp : p<N) (t : ℝ) :
    place i (outer v (dy z p)) +
      t^2 • broadcast F (outer v (before (upto (dy z)) p)) +
      t^3 • place j (outer v (before (dy z) p)) ∈ W t := by
  convert (h t).left v p hp using 1
  funext l w
  simp only [place,LinearMap.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,columnX,route_coeff i j _ t l z.1.2 w.2 hp,broadcast,LinearMap.coe_mk,AddHom.coe_mk]
  rw [show (fun t b => (z.1.2 b).coeff t) = dy z from rfl]
  split_ifs <;> simp [outer,dy] <;> ring

theorem Carries.right (v : B → ℝ) {p : ℕ} (hp : p<N) (t : ℝ) :
    place i (outer (dx z p) v) +
      t^2 • broadcast F (outer (before (upto (dx z)) p) v) +
      t^3 • place j (outer (before (dx z) p) v) ∈ W t := by
  convert (h t).right v p hp using 1
  funext l w
  simp only [place,LinearMap.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,columnY,route_coeff i j _ t l z.1.1 w.1 hp,broadcast,LinearMap.coe_mk,AddHom.coe_mk]
  rw [show (fun t a => (z.1.1 a).coeff t) = dx z from rfl]
  split_ifs <;> simp [outer,dx] <;> ring

theorem Carries.pairs : PairMoves N z (tow W F j) := by
  constructor
  · intro p hp t _
    rw [map_zero,smul_zero,add_zero]
    have he : broadcast F (line z p) = ∑ s ∈ F, place s (line z p) := by
      funext l
      simp [broadcast,place,Finset.sum_apply,Pi.single_apply]
    rw [he]
    exact (W t).sum_mem (fun s _ => (h t).dir s p hp)
  · intro p hp t _
    rw [map_zero,zero_add]
    exact (W t).smul_mem _ ((h t).dir j p hp)
  intro p q hp hq t ht
  have hx := (W t).sub_mem (h.left (dx z p) hq t) (h.right (dy z q) hp t)
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,← map_sub,← map_sub] at hx
  apply ((W t).smul_mem_iff (pow_ne_zero 2 ht)).mp
  rw [smul_add,← mul_smul,← pow_succ]
  exact hx

end

variable {W : ℝ → Bands I A B} {i j : I} {F : Finset I} {z : Seed A B}

theorem Carries.crossX (h : Carries W i F j N z) {p : ℕ} (hp : p<N) (t : B → ℝ) :
    outer (dx z p) t ∈ quiet W i := ⟨_,_,h.right t hp⟩

theorem Carries.crossY (h : Carries W i F j N z) {p : ℕ} (hp : p<N) (t : A → ℝ) :
    outer t (dy z p) ∈ quiet W i := ⟨_,_,h.left t hp⟩

theorem Carries.totals (h : Carries W i F j N z) {p : ℕ} (hp : p<N) (t : B → ℝ) :
    outer (upto (dx z) p) t ∈ quiet W i := by
  have he : outer (upto (dx z) p) t = ∑ q ∈ range (p+1), outer (dx z q) t := by
    funext l
    simp [upto,before,outer,Finset.sum_apply,sum_mul]
  rw [he]
  exact (quiet W i).sum_mem (fun q hq => h.crossX (by have := mem_range.mp hq;omega) t)

theorem Carries.along (h : Carries W i F j N z)
    (p : ℕ) (q t : Fin N) (hp : p<N) (he : p+q.val=N-1+t.val) :
    joint z p q.val - joint z (N-1) t.val ∈ tow W F j := by
  have hv := h.pairs.walk p t.val (N-1-p) (by omega) (by omega)
  rw [show p+(N-1-p)=N-1 by omega,show t.val+(N-1-p)=q.val by omega] at hv
  simpa only [neg_sub] using (tow W F j).neg_mem hv


end Net

end Terminal

end RankCompetition.TR05.Jet
