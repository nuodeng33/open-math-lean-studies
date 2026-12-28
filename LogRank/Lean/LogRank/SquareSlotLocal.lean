module

public import LogRank.SquareSlotInverse

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d n s N : ℕ} {v f : Key Z d → ℝ} {ε e : ℝ}

theorem unshared_en (H : Op Z d) (p : Pattern n) (h : p.l+p.r = n) (f : Key Z d → ℝ) :
    en (raw H p f f) = en (read H f p.l) * en (read H f p.r) := by
  obtain ⟨g,hg⟩ := p.unshared h H
  rw [← en_pair,← en_vec_equiv (blend (I := Key Z d) g)]
  congr 1
  ext q
  rw [hg]
  have hl : blend g q ∘ g ∘ Sum.inl = q.1 := funext fun i => blend_left g q.1 q.2 i
  have hr : blend g q ∘ g ∘ Sum.inr = q.2 := funext fun i => blend_right g q.1 q.2 i
  rw [hl,hr]
  rfl

def stepPrice (d n : ℕ) : ℝ := (4*((d:ℝ)+1))^(n+1)

theorem step_ge (d n : ℕ) : 1 ≤ stepPrice d n :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem step_le (h : n ≤ d) : stepPrice d n ≤ routeFee d := route_le h

theorem step_direct_le (d n : ℕ) : ((d:ℝ)+1)^n ≤ stepPrice d n := by
  have hs := Nat.cast_nonneg (α := ℝ) d
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (d:ℝ)+1 ≤ 4*(d+1)) n).trans
    (pow_le_pow_right₀ (by linarith) (Nat.le_succ n))

/-- A slotwise bound with separate control of the two input orders.
In particular the error price for a short pattern depends on its own length. -/
theorem local_step (hv : central v) (p : Pattern n)
    (h : ∀ m, m ≤ N → en (read (stage v m) f p.l) * en (read (stage v m) f p.r) ≤ amp m * e)
    (j m : ℕ) (hm : m < N) :
    en (rawAt (stage v (m+1)) (stage v j) p f - rawAt (stage v m) (stage v j) p f) ≤
      16 * stepPrice d n * amp j ^ 2 * e * (reg m * amp m) := by
  obtain ⟨P,hp,hq⟩ := stage_transition v m
  have hu := rawAt_step (stage_probe v j) hv hp (stage v (m+1)) p f
  rw [hq] at hu
  have hr := reg_pos m
  exact hu.trans ((mul_le_mul_of_nonneg_left (h _ hm) (by positivity)).trans_eq
    (by rw [amp_succ]; unfold stepPrice; ring))

theorem local_discard (hv : central v) (hf : en f ≤ 1) (hd : n ≤ d)
    (he : 0 ≤ e) (hN : fee d ≤ amp N * e) (p : Pattern n)
    (h : ∀ m, m ≤ N → en (read (stage v m) f p.l) * en (read (stage v m) f p.r) ≤ amp m * e)
    (j : ℕ) (hj : j ≤ N) :
    en (raw (stage v j) p f f) ≤ 130 * stepPrice d n * amp j * e := by
  let b := 16 * stepPrice d n * amp j ^ 2 * e
  let w := fun m => reg m * amp m
  let z := fun m => rawAt (stage v m) (stage v j) p f
  let y := raw (stage v j) p f f
  have hL := step_ge d n
  have hf0 : 0 ≤ stepPrice d n := zero_le_one.trans hL
  have hr := reg_pos N
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : en (y-z N) ≤ b*w N := by
    apply (terminal_piece hv hf j p hd).trans
    have hh := hN.trans (le_mul_of_one_le_left (mul_nonneg (amp_pos N).le he)
      (by linarith : (1:ℝ) ≤ 16*stepPrice d n))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg (amp j)))
      hr.le).trans_eq (by unfold b w; ring)
  have hs (m : ℕ) (hm : m < N) :
      en (y-z m) ≤ 2*(en (y-z (m+1))+b*w m) := by
    apply (en_tri y (z (m+1)) (z m)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (local_step hv p h j m hm))
      (by norm_num)
  have hr' : en (y-z j) ≤ 64 * stepPrice d n * amp j * e := by
    refine (geometric_tail w (fun m => en (y-z m)) hb
      (fun m => mul_pos (reg_pos _) (amp_pos _)) slow_decay hb' hs j hj).trans_eq ?_
    unfold b w
    calc
      _ = 64 * stepPrice d n * amp j * e * (reg j * amp j^2) := by ring
      _ = _ := by rw [reg_amp,mul_one]
  have hz : en (z j) ≤ stepPrice d n * amp j * e := by
    apply (rawAt_direct (stage_probe v j) _ _ _).trans
    rw [mul_assoc]
    exact mul_le_mul (step_direct_le d n) (h j hj) (mul_nonneg (en_nn _) (en_nn _)) hf0
  have ht : en y ≤ 2*(en (y-z j)+en (z j)) := by
    simpa only [sub_add_cancel] using en_add (y-z j) (z j)
  change en y ≤ _
  linarith

end LogRank.Square
