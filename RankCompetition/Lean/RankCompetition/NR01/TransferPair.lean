module

public import RankCompetition.NR01.TransferCurrent
public import RankCompetition.NR01.TransferCap
public import RankCompetition.NR01.TransferStress

/-! For two profiles, add the mixed stress tensor to obtain a vector
field with nonnegative divergence on the entire upper half-plane. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

variable {z : Pt} {n : ℕ} {a b : Profile n}

namespace Profile

def H (a : Profile n) (s : Smoothing n) := a.wave.quotient (a.cap s)
def X (a b : Profile n) (s : Smoothing n) (z : Pt) :=
  a.wave.currentX (a.cap s) z + b.wave.currentX (b.cap s) z +
  a.wave.stressX b.wave z
def T (a b : Profile n) (s : Smoothing n) (z : Pt) :=
  a.wave.currentT (a.cap s) z + b.wave.currentT (b.cap s) z +
  a.wave.stressT b.wave z

lemma T_swap (a b : Profile n) (s : Smoothing n) (z : Pt) :
    a.T b s z = b.T a s z := by
  unfold T Wave.stressT Wave.cross
  ring

lemma regular (a b : Profile n) (s : Smoothing n) (ht : 0 < z.2) :
    Once (a.X b s) z ∧ Once (a.T b s) z := by
  obtain ⟨hx,hy⟩ := Wave.current_reg (a.solves ht) (a.cap_gauge s ht)
  obtain ⟨kx,ky⟩ := Wave.current_reg (b.solves ht) (b.cap_gauge s ht)
  obtain ⟨ax,ay⟩ := Wave.stress_reg (a.solves ht) (b.solves ht) ht
  exact ⟨(ContDiffAt.add hx kx).add ax,(ContDiffAt.add hy ky).add ay⟩

lemma H_pos (a : Profile n) (s : Smoothing n) (ht : 0 < z.2) :
    0 < a.H s z :=
  div_pos (a.solves ht).pos (a.cap_gauge s ht).pos

lemma cross_pos (a b : Profile n) (ht : 0 < z.2) :
    0 < a.wave.cross b.wave z :=
  mul_pos (div_pos (a.solves ht).pos ht) (div_pos (b.solves ht).pos ht)

lemma cross_le (h : a.admissible b) (s : Smoothing n) (ht : 0 < z.2) :
    a.wave.cross b.wave z ≤ a.H s z * b.H s z := by
  unfold Wave.cross Wave.low H Wave.quotient
  rw [div_mul_div_comm,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_left
    (mul_pos (a.solves ht).pos (b.solves ht).pos).le
    (mul_pos (a.cap_gauge s ht).pos (b.cap_gauge s ht).pos) (cap_mul s ht h)

lemma positive_form {A B C u v : ℝ} (hc : 0 ≤ C) (h : C ≤ A*B) :
    0 ≤ A^2*u^2 + B^2*v^2 + 2*C*u*v := by
  rcases le_total 0 (u*v) with h₁ | h₁
  · linarith only [sq_nonneg (A*u),sq_nonneg (B*v),mul_nonneg hc h₁]
  · linarith only [sq_nonneg (A*u+B*v),mul_le_mul_of_nonpos_right h h₁]

lemma nonnegative_divergence (cert : Certificate) (h : a.admissible b)
    (s : Smoothing n) (ht : 0 < z.2) :
    0 ≤ Dx (a.X b s) z + Dt (a.T b s) z := by
  obtain ⟨hx,hy⟩ := Wave.current_reg (a.solves ht) (a.cap_gauge s ht)
  obtain ⟨kx,ky⟩ := Wave.current_reg (b.solves ht) (b.cap_gauge s ht)
  obtain ⟨ax,ay⟩ := Wave.stress_reg (a.solves ht) (b.solves ht) ht
  have e₁ := Wave.div_current cert (a.solves ht) (a.cap_gauge s ht)
  have e₂ := Wave.div_current cert (b.solves ht) (b.cap_gauge s ht)
  have e₃ := Wave.div_stress (a.solves ht) (b.solves ht) ht
  have e₄ := positive_form (u := a.wave.u z) (v := b.wave.u z)
    (cross_pos a b ht).le (cross_le h s ht)
  unfold H at e₄
  unfold Wave.density at e₁ e₂
  unfold X T
  rw [(((selfJet hx.diff).add (selfJet kx.diff)).add (selfJet ax.diff)).dx,
    (((selfJet hy.diff).add (selfJet ky.diff)).add (selfJet ay.diff)).dt]
  linarith only [e₁,e₂,e₃,e₄]

end Profile

end RankCompetition.NR01.Transfer
