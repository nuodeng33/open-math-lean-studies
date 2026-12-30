import KfourLines

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]

inductive Built (P : R → Prop) : R → Prop
  | seed {x} : P x → Built P x
  | join {x y} : Built P x → Built P y → Built P (x+y)
  | scale (k : ℤ) {x} : Built P x → Built P ((k:R)*x)

variable {M : Model K R} (S : Stock M)

def pair_span (d : R) : Prop :=
  Built (fun a => ∃ x y, S.available x ∧ S.available y ∧ a = x*y) d

def triple_span (d : R) : Prop :=
  Built (fun a => ∃ x y z, S.available x ∧ S.available y ∧ S.available z ∧ a = x*y*z) d

theorem realise_pair {d : R} (h : pair_span S d) : image M 0 0 (4*d) 0 := by
  induction h with
  | seed h =>
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    exact double_pair S hx hy
  | join _ _ ih ig => apply change (plus ih ig) <;> ring
  | scale k _ ih => apply change (times k ih) <;> ring

theorem realise_triple {d : R} (h : triple_span S d) : image M 0 0 0 (6*d) := by
  induction h with
  | seed h =>
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := h
    exact triple S hx hy hz
  | join _ _ ih ig => apply change (plus ih ig) <;> ring
  | scale k _ ih => apply change (times k ih) <;> ring

end Kfour
