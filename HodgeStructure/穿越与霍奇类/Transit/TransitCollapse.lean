import TransitPractical

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

variable {d p : ℕ} {B : Space}

theorem chain_at (hp : p.Prime) (hd : p ∣ d)
    (r : Chain (state Q D x d) B) (w : available B) : slot Q D x p := by
  have a : hasPlane (lattice Q D x d) := pull r w
  exact read_all a p hp hd

theorem compress (hd : d≠0) (r : Chain (state Q D x d) B) (w : available B) :
    tuned Q D x d := by
  apply tune
  exact simultaneous hd (fun _ hp h => chain_at hp h r w)

theorem collapse_test (hd : d≠0) :
    available (state Q D x d) ↔ tuned Q D x d := by
  constructor
  · exact compress hd (Chain.nil _)
  · exact fun h => plane_of_slot (tune_slot h)

theorem obstruction (hp : p.Prime) (hd : p ∣ d)
    (h : ∀ n ∈ D, ∀ y ∈ D, (Q.b (x+n) y : ZMod p) = 0)
    (r : Chain (state Q D x d) B) : ¬available B := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro w
  exact all_vanish h (chain_at hp hd r w)

end Transit
