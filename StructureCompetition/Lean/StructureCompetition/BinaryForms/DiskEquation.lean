module

public import StructureCompetition.BinaryForms.Slit

/-! Regularize all inverse branches simultaneously at infinity by adjoining the ratio of disk coordinates. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ}

def ratioEquation (d : ℕ) (H : ℂ[X]) (q t : ℂ) :=
  H.eval (q*t)-(1+(q^d)^2)*t^d

def ratioGraph (d : ℕ) (H : ℂ[X]) :=
  {p : ℂ × ℂ | ‖p.1‖≤1 ∧ ‖p.1*p.2‖≤1 ∧ ratioEquation d H p.1 p.2=0}

theorem ratio_center (hd : 0<d) :
    ratioEquation d H 0 t=0 ↔ t^d=H.eval 0 := by
  rw [ratioEquation,zero_mul,zero_pow hd.ne',zero_pow (by decide : 2≠0),add_zero,
    one_mul,sub_eq_zero,eq_comm]

theorem DiskData.ratio_ne (h : DiskData d H) (he : ratioEquation d H q t=0) : t≠0 := by
  intro ht
  rw [ratioEquation,ht,mul_zero,zero_pow h.positive.ne',mul_zero,sub_zero] at he
  exact h.center he

theorem ratio_iff (hq : q≠0) (ht : t≠0) :
    ratioEquation d H q t=0 ↔ laurent d H (q*t)=slitMap d q := by
  rw [ratioEquation,sub_eq_zero,laurent,slitMap,mul_pow,
    div_eq_div_iff (mul_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht)))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hq)),
    show (1+(q^d)^2)*(2*(q^d*t^d))=(1+(q^d)^2)*t^d*(2*q^d) by ring]
  exact (mul_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hq))).symm

theorem DiskData.inside (h : DiskData d H) (hq : ‖q‖<1)
    (he : ratioEquation d H q t=0) (ht : ‖q*t‖≤1) : ‖q*t‖<1 := by
  apply lt_of_le_of_ne ht
  intro hv
  have hn : q≠0 := by intro hn; simp [hn] at hv
  obtain ⟨x,hx,hz⟩ := h.boundary (q*t) hv
  exact slit_exclusion h.positive hn hq hx (((ratio_iff hn (h.ratio_ne he)).mp he).symm.trans hz)

theorem ratio_continuous (d : ℕ) (H : ℂ[X]) :
    Continuous (fun p : ℂ × ℂ => ratioEquation d H p.1 p.2) := by
  unfold ratioEquation
  fun_prop

theorem ratio_closed (d : ℕ) (H : ℂ[X]) : IsClosed (ratioGraph d H) :=
  (isClosed_le (continuous_fst.norm : Continuous (fun p : ℂ × ℂ => ‖p.1‖))
    (continuous_const (y := 1))).inter
    ((isClosed_le (by fun_prop : Continuous (fun p : ℂ × ℂ => ‖p.1*p.2‖))
      (continuous_const (y := 1))).inter
      (isClosed_eq (ratio_continuous d H) (continuous_const (y := 0))))

end
end StructureCompetition.BinaryForms
