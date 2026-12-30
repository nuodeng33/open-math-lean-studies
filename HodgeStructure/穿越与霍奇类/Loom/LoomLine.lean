import LoomForms
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

theorem aligned {x : Row3 K} (h : x ≠ 0) (y : Row3 K)
    (hy : alternating K x y = 0) : y ∈ Submodule.span K {x} := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [Submodule.mem_span_singleton]
  refine ⟨y i / x i,?_⟩
  ext j
  have he : x i * y j = y i * x j :=
    sub_eq_zero.mp (show x i*y j-y i*x j = 0 from congrFun (congrFun hy i) j)
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,← he,mul_comm (x i),mul_div_cancel_right₀]
  exact hi

theorem small_side {T S : Submodule K (Row3 K)}
    (h : mute (alternating K) T S) (hT : T ≠ ⊥) : finrank K S ≤ 1 := by
  obtain ⟨x,hx,h0⟩ := (Submodule.ne_bot_iff _).mp hT
  have hs : S ≤ Submodule.span K {x} := fun y hy => aligned h0 y (h _ hx _ hy)
  exact (Submodule.finrank_mono hs).trans (finrank_span_singleton h0).le

theorem reverse_mute {T S : Submodule K (Row3 K)} (h : mute (alternating K) T S) :
    mute (alternating K) S T := by
  intro x hx y hy
  have he : rectangle K y x - rectangle K x y = 0 := h y hy x hx
  exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

end
end Sections
