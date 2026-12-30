import TridentDifference
namespace Cross

variable {B : Type*} [AddCommGroup B] (p q r : B →+ B)

def missing (x : B) : Prop :=
  ∃ u v w : B, p u = u ∧ q v = v ∧ r w = w ∧ x = u + v + w

theorem step_fixed (x : B) (h : p x = x) : step p x = 0 := sub_eq_zero.mpr h.symm

theorem erase (hpq : Function.Commute p q) (hpr : Function.Commute p r)
    (hqr : Function.Commute q r) (x : B) (h : missing p q r x) :
    delta p q r x = 0 := by
  obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := h
  unfold delta
  simp only [step_add,step_fixed r w hw]
  rw [step_comm p q hpq (step r u), step_comm p r hpr u, step_fixed p u hu,
      step_comm q r hqr v, step_fixed q v hv]
  simp [step]

theorem low_erase {K : Type*} [AddCommGroup K]
    (hpq : Function.Commute p q) (hpr : Function.Commute p r)
    (hqr : Function.Commute q r)
    (a b c : K →+ K) (g : K →+ B)
    (ha : ∀ x, g (a x) = p (g x)) (hb : ∀ x, g (b x) = q (g x))
    (hc : ∀ x, g (c x) = r (g x)) (x : K) (h : missing p q r (g x)) :
    g (delta a b c x) = 0 := by
  rw [delta_map a b c p q r g ha hb hc]
  exact erase _ _ _ hpq hpr hqr _ h

end Cross
