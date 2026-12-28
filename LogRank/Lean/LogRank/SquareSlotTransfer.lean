module

public import LogRank.SquareSlotProbeBound

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d n : ℕ} {H P G : Op Z d} {v : Key Z d → ℝ} {t s : ℝ}

theorem Probe.shared_diff (h : Probe v s H) (hv : central v)
    (g : FilterStep (hankel v) t P) :
    PairCost (shared H - shared H * kronecker Pᵀ Pᵀ) (4*(d+1)*(t*s^2)) := by
  intro x y
  rw [sub_mulVec, ← mulVec_mulVec,kron_tens,g.symm,en_pair]
  apply (en_tri _ (shared H *ᵥ Moment.tens (P *ᵥ x) y) _).trans
  have he : en (shared H *ᵥ Moment.tens (P *ᵥ x) y -
      shared H *ᵥ Moment.tens (P *ᵥ x) (P *ᵥ y)) ≤
        (d+1)*(t*s^2)*(en y * en x) := by
    rw [h.exchange hv (P *ᵥ x) y,h.exchange hv (P *ᵥ x) (P *ᵥ y)]
    have hp := g.pos
    exact (h.shared_left g _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.short x) (en_nn _)) (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add (h.shared_left g x y) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

def rawAt (G H : Op Z d) (p : Pattern n) (f : Key Z d → ℝ) :=
  piece G Hᵀ (shared H) p f f

theorem rawAt_direct (h : Probe v s H) (G : Op Z d) (p : Pattern n)
    (f : Key Z d → ℝ) :
    en (rawAt G H p f) ≤ ((d:ℝ)+1)^n *
       (en (read G f p.l) * en (read G f p.r)) := by
  rw [← en_pair]
  exact p.cost (by positivity) ((cost_one h.short.trans).weaken (by simp))
    (shared_cost h.short) _

theorem rawAt_step (h : Probe v s H) (hv : central v)
    (g : FilterStep (hankel v) t P) (G : Op Z d) (p : Pattern n)
    (f : Key Z d → ℝ) :
    en (rawAt G H p f - rawAt (G*P) H p f) ≤
    (4*((d:ℝ)+1))^(n+1)*(t*s^2) * (en (read G f p.l)*en (read G f p.r)) := by
  have hd : 1 ≤ (d:ℝ)+1 := by simp
  have hu := (cost_one h.short.trans).weaken hd
  have ht := shared_cost h.short
  have hr := cost_one g.short.trans
  have hb : Cost (Hᵀ*Pᵀ) ((d:ℝ)+1) := by
    simpa only [mul_one] using hu.comp hr (by positivity)
  have hs : Cost (shared H * kronecker Pᵀ Pᵀ) ((d:ℝ)+1) := by
    simpa only [mul_one] using ht.comp (hr.kron hr zero_le_one) (by positivity)
  have hp := g.pos
  have he := p.pair_error hd (by positivity) hu ht hb hs
    ((h.transfer g).weaken (le_mul_of_one_le_left (by positivity)
      (by linarith : (1:ℝ) ≤ 4*(d+1)))) (h.shared_diff hv g)
    (read G f p.l) (read G f p.r)
  rw [en_pair] at he
  rw [rawAt,rawAt,piece_change,piece,piece,← sub_mulVec]
  refine he.trans_eq ?_
  rw [pow_succ]
  ring

end LogRank.Square
