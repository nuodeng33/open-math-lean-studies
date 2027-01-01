import JpAssemble

noncomputable section

open Finset Classical
namespace Jump

def reduce (p : ℕ) (a : Atom) : Atom := {a with n:=a.n/p}

theorem root (p : ℕ) (hp : 0 < p) (t : G) : ∃ u : G, p • u = t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨((x / (p:ℚ) : ℚ) : G),?_⟩
    have h : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ h]

theorem reduce_mask (p : ℕ) (a : Atom) (dv : p ∣ a.n) (u : G) :
    (reduce p a).mask (p • u) = a.mask u := by
  simp [reduce,Atom.mask, ← mul_smul, Nat.div_mul_cancel dv]

theorem reduce_ok {d p : ℕ} (a : Atom) (h : Atom.regular d a) (dv : p ∣ a.n) :
    Atom.regular d (reduce p a) :=
  ⟨Nat.div_pos (Nat.le_of_dvd h.1 dv) (Nat.pos_of_dvd_of_pos dv h.1),h.2⟩

variable {I : Type} {s : Finset I} {w : I → Atom} {p d : ℕ}

theorem reduce_zeros (hp : p.Prime) (dv : ∀ i ∈ s, p ∣ (w i).n)
    (hw : Vanishes s w) : Vanishes s (fun i => reduce p (w i)) := by
  ext t
  obtain ⟨u,rfl⟩ := root p hp.pos t
  simp only [Finset.sum_apply,Pi.zero_apply]
  have e := sum_congr (s₂:=s) rfl (fun i hi => reduce_mask p (w i) (dv i hi) u)
  rw [e]
  simpa using congrFun hw u

theorem reduce_sum (hp : p.Prime) (ok : Legal d s w) (ne : s.Nonempty) :
    (∑ i ∈ s, (reduce p (w i)).n) < ∑ i ∈ s, (w i).n := by
  obtain ⟨j,hj⟩ := ne
  exact sum_lt_sum (fun _ _ => Nat.div_le_self _ _) ⟨j,hj,
    Nat.div_lt_self (ok j hj).1 hp.one_lt⟩

end Jump
