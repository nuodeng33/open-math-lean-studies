import SpecialFiberReject

namespace SpecialFiber

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Submodule K V}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V'] [Module K U'] [Module K V']
variable {a : Cut K U V} {b : Cut K U' V'}

theorem nil_projector {T : Module.End K V} (ht : T * T = T)
    {n : ℕ} (hn : T ^ n = 0) : T = 0 := by
  have alln (m : ℕ) : T ^ (m+1) = T := by
    induction m with
    | zero => rw [pow_one]
    | succ m ih => rw [pow_succ, ih, ht]
  have h := alln n
  rw [pow_succ, hn, zero_mul] at h
  exact h.symm

theorem via_zero (f : Arrow a b) (g : Arrow b a)
    (h : Full b) : send (compose g f) = 0 := by
  rw [send_comp,vanish_in h f,comp_zero]

theorem through (e : Arrow a a) (f : Arrow a b) (g : Arrow b a)
    (h : Full b) (he : send e * send e = send e) {n : ℕ}
    (hx : (send e - send (compose g f))^n=0) : send e = 0 := by
  rw [via_zero f g h,sub_zero] at hx
  exact nil_projector he hx

theorem scaled (f : Arrow a b) (g : Arrow b a) (c : K) (hc : c ≠ 0)
    (h : (send g).comp (send f) = c • LinearMap.id) : Function.Injective (send f) := by
  intro x y he
  have hs := congrArg (send g) he
  change (send g).comp (send f) x = (send g).comp (send f) y at hs
  rw [h, LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.id_apply] at hs
  exact (smul_right_injective _ hc) hs

end SpecialFiber
