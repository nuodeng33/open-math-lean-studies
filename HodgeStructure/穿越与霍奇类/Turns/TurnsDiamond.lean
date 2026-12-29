import TurnsConnect

namespace GridTurns

variable {k : ℕ}


abbrev Route (k : ℕ) := Cut k × Cut k × Bool

def other (z t w : Bool) : Bool := !(w ^^ z ^^ t)

def mate (z t : Bool) (p : Route k) : Route k :=
  (p.2.1,p.1,other z t p.2.2)

def finish (x : Vertex k) (t : Bool) (p : Route k) : Vertex k :=
  step (step x p.1 p.2.2) p.2.1 t

theorem undo (z t : Bool) (p : Route k) : mate z t (mate z t p) = p := by
  have e : ∀ a b w : Bool, other a b (other a b w) = w := by decide
  simp [mate,e]

theorem flip_ne (z w : Bool) : other z z w ≠ w := by
  have : ∀ a b, other a a b ≠ b := by decide
  exact this z w

def endbit (e r z a b w t : Bool) : Bool :=
   patch (e ^^ a) (patch e r z (e ^^ a) w) w (e ^^ a ^^ b) t

set_option maxRecDepth 4096 in
theorem same_tilt : ∀ e r z a b w t : Bool,
    endbit e r z a b w t = endbit e r z b a (other z t w) t := by
  decide

theorem same_target (x : Vertex k) (t : Bool) (p : Route k) :
    finish x t (mate x.mark t p) = finish x t p := by
  have h : ∀ e a b : Bool, (e ^^ a ^^ b) = (e ^^ b ^^ a) := by decide
  symm
  refine vertex_eq ?_ rfl ?_
  · exact funext fun i => h (x.row i) (bit p.1 i) (bit p.2.1 i)
  · exact funext fun i => same_tilt (x.row i) (x.tilt i) x.mark
      (bit p.1 i) (bit p.2.1 i) p.2.2 t

theorem different_rows {x : Vertex k} {t : Bool} {p : Route k} :
    (finish x t p).row ≠ x.row ↔ p.1 ≠ p.2.1 := by
  apply not_congr
  constructor
  · intro h
    have hv : ∀ e a b : Bool, (e ^^ a ^^ b) = e → a = b := by decide
    exact prefix_inj (funext fun i => hv (x.row i) _ _ (congrFun h i))
  · intro h
    have hb : ∀ e a : Bool, (e ^^ a ^^ a) = e := by decide
    funext i
    change (x.row i ^^ bit p.1 i ^^ bit p.2.1 i) = x.row i
    rw [h,hb]

theorem nonempty_cut {a b : Cut k} (h : a ≠ b) : ∃ i, bit a i ≠ bit b i :=
  Function.ne_iff.mp (fun e => h (prefix_inj e))

theorem diff_middle (x : Vertex k) (t : Bool) (p : Route k) (ha : p.1 ≠ p.2.1) :
    step x p.1 p.2.2 ≠ step x (mate x.mark t p).1 (mate x.mark t p).2.2 := by
  exact fun h => ha (step_inj x h).1

end GridTurns
