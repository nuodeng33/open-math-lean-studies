import KSFinalIlCode

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

lemma Expr.pin (hf : Expr P f) (h : Antitone P) (hab : a ≠ b) :
    Expr P (fun J ↦ f (oneOut a b J)) := by
  induction hf with
  | const hc => exact .const hc
  | sub _ _ ih jk => exact .sub (ih h) (jk h)
  | @mask P f u _ ih =>
    by_cases hua : u = a
    · subst u
      simpa [gate, oneOut] using
        ((ih (shift_anti h)).relax (Q := P) fun i ↦ h (Nat.le_succ i))
    by_cases hub : u = b
    · subst u
      simpa [gate, oneOut, hab.symm] using
        (Expr.const (ι := ι) (P := P) ((P 0).zero_mem))
    have hm := Expr.mask (P := P) u (ih (shift_anti h))
    unfold gate at hm
    simpa [gate, oneOut, hua, hub] using hm

lemma Expr.diff (hf : Expr P f) (h : Antitone P) (hab : a ≠ b) :
    Expr (shift P) (swapD a b f) := by
  induction hf with
  | @const P c hc =>
    unfold swapD
    simpa using (Expr.const (ι := ι) (P := shift P) (AddSubgroup.zero_mem _))
  | sub _ _ ih jk =>
    unfold swapD
    simpa only [swapD, sub_sub_sub_comm] using (ih h).sub (jk h)
  | @mask P f u hf ih =>
    by_cases hua : u = a
    · subst u
      unfold swapD
      simpa [gate, oneOut, hab] using hf.pin (shift_anti h) hab
    by_cases hub : u = b
    · subst u
      unfold swapD
      simpa [gate, oneOut, hab.symm] using
        (Expr.const ((shift P 0).zero_mem)).sub (hf.pin (shift_anti h) hab.symm)
    have hil : swapD a b (gate u f) = gate u (swapD a b f) := by
      funext J
      by_cases hJ : u ∈ J <;> simp [gate, swapD, oneOut, hua, hub, hJ]
    rw [hil]
    exact .mask u (ih (shift_anti h))

end IntegralLimit
end KSFinal
