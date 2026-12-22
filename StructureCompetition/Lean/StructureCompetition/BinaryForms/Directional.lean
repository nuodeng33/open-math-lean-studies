module

public import StructureCompetition.BinaryForms.Rolle

/-! Acting on signed powers by directional derivatives, with arbitrary real scalar coefficients. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {P : ℝ[X]} {a : ℝ → ℝ} {S : Finset ℝ}

theorem Form.as_mixture (hp : Form d P) : ∃ S a, P=mixture d S a := by
  have hn := mesh_card (Nat.succ_pos d)
  obtain ⟨B,_,he⟩ := cardinal_forms (mesh_mem (d+1)) hn
  refine ⟨mesh (d+1),fun s => pair d (B s) P,
    eq_of_pair hp (mixture_form _ _ _) (fun Q hq => ?_)⟩
  rw [pair_comm d P Q,mixture_pair]
  conv_lhs => lhs; rw [he Q hq]
  rw [pair_sum]
  exact Finset.sum_congr rfl (fun s _ => by rw [pair_scale,mul_comm])

def incline (d : ℕ) (q : ℝ) (a : ℝ → ℝ) := fun s => (d:ℝ)*sin (s-q)*a s

theorem sweep_mixture (d : ℕ) (q : ℝ) (S : Finset ℝ) (a : ℝ → ℝ) :
    sweep (d+1) q (traceForm (d+1) (mixture (d+1) S a)) =
      traceForm d (mixture d S (incline (d+1) q a)) := by
  funext t
  rw [sweep_apply,(trace_derivative (mixture_form _ _ _) t).deriv,mixture_value,
    mixture_derivative,mixture_value,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have he : sin (s-q)=sin (t-q)*cos (t-s)-cos (t-q)*sin (t-s) := by
    conv_lhs => rw [show s-q=(t-q)-(t-s) by ring,sin_sub]
  rw [incline,he,Nat.succ_sub_one,pow_succ]
  ring

theorem sweep_representable (hp : Form (d+1) P) (q : ℝ) :
    ∃ Q, Form d Q ∧ sweep (d+1) q (traceForm (d+1) P)=traceForm d Q := by
  obtain ⟨S,a,rfl⟩ := hp.as_mixture
  exact ⟨_,mixture_form _ _ _,sweep_mixture d q S a⟩

theorem RootMass.root {f : ℝ → ℝ} (h : RootMass f n) (hn : 0<n) : ∃ t, f t=0 := by
  obtain ⟨a,S,w,hm,he⟩ := h
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at he
    omega
  obtain ⟨t,ht⟩ := hne
  exact ⟨t,(hm.root t ht).zero (hm.pos t ht)⟩

theorem RootMass.degree (h : RootMass (traceForm d P) n) (hp : Form d P) (hn : P≠0) :
    n≤d := by
  obtain ⟨t,_,ht⟩ := spectral_contact d P
  have he : traceForm d P t≠0 := abs_ne_zero.mp (ht.trans_ne (spectral_pos hp hn).ne')
  clear ht hn
  induction d generalizing P n with
  | zero =>
    by_contra! hn
    obtain ⟨s,hs⟩ := h.root hn
    simp [traceForm,hom] at he hs
    exact he hs
  | succ d ih =>
    obtain ⟨Q,hq,eq⟩ := sweep_representable hp (t-π/2)
    have hq' : traceForm d Q t≠0 := by
      rw [←eq,sweep_apply,show t-(t-π/2)=π/2 by ring,sin_pi_div_two,cos_pi_div_two,
        zero_mul,add_zero,mul_one]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) he
    have hz := h.sweep hp (t-π/2)
    rw [eq] at hz
    have hh := ih hz hq hq'
    omega

end
end StructureCompetition.BinaryForms
