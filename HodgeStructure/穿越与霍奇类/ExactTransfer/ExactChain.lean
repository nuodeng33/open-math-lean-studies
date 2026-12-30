import ExactGoal

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

variable {D : Submodule ℤ V} {d : ℕ} {B : Space}

/-- The selected divisor and the new integral companion need not be the same. -/
def realized (Q : Form ℤ V) (D : Submodule ℤ V) (x : V) (m : ℤ) : Prop :=
  ∃ a ∈ D, ∃ y ∈ D, ∃ z F : V,
    Q.q (x+a+m • z)=m ∧ Q.b (x+a+m • z) F=1 ∧ Q.q F=0 ∧
      IsCoprime m (Q.b (x+a+m • z) y)

theorem realize_slot (hd : d ≠ 0) (g : Frame Q e f u v)
    (h : slot Q D x d) : realized Q D x d := by
  obtain ⟨a,ha,y,hy,hq,hb⟩ := h
  obtain ⟨z,F,hz,hf,hF⟩ := lift_value hd g (dvd_sub (dvd_refl _) hq) hb
  exact ⟨a,ha,y,hy,z,F,hz,hf,hF,(preserve y z hq hb).2⟩

theorem slot_of_realized (h : realized Q D x m) : slot Q D x m := by
  obtain ⟨a,ha,y,hy,z,F,hq,_,_,hb⟩ := h
  have hh : m ∣ Q.q (x+a+m • z) := by rw [hq]
  have r := preserve y (-z) hh hb
  refine ⟨a,ha,y,hy,?_⟩
  simpa only [smul_neg, ←sub_eq_add_neg,add_sub_cancel_right] using r

/-- The same modulus already realizes the exact norm, with no divisibility loss. -/
theorem criterion (hd : d ≠ 0) (g : Frame Q e f u v) :
    available (state Q D x d) ↔ realized Q D x d :=
  (one_column hd).trans ⟨realize_slot hd g,slot_of_realized⟩

/-- Use the original integral chain theorem to produce an exact representative. -/
theorem from_chain (hd : d ≠ 0) (g : Frame Q e f u v)
    (r : Chain (state Q D x d) B) (h : available B) :
    realized Q D x d :=
  (criterion hd g).mp (pull r h)

end Transit.Exact
