module

public import AScalar.Decode

/-! MEAN-PAIR. At degree 32 the original square16 wire and the abstract ordered history have the same actual outputs. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


def parse (v : Fin 35 → ℝ) : Wiring :=
  ⟨(v 0,v 1),(v 2,v 3),(v 4,v 5),(v 6,v 7),((v 8,v 9),v 10),(v 11,v 12),
    (((v 13,v 14),v 15),v 16),((((v 17,v 18),v 19),v 20),v 21),
    ((((v 22,v 23),v 24),v 25),v 26),v 27,
    ((((((v 28,v 29),v 30),v 31),v 32),v 33),v 34)⟩

def Wiring.weights (x : Wiring) : Fin 35 → ℝ :=
  ![x.x.1,x.x.2,x.l.1,x.l.2,x.r.1,x.r.2,x.u.1,x.u.2,x.v.1.1,x.v.1.2,x.v.2,
    x.s.1,x.s.2,x.t.1.1.1,x.t.1.1.2,x.t.1.2,x.t.2,
    x.i.1.1.1.1,x.i.1.1.1.2,x.i.1.1.2,x.i.1.2,x.i.2,
    x.j.1.1.1.1,x.j.1.1.1.2,x.j.1.1.2,x.j.1.2,x.j.2,x.off,
    x.out.1.1.1.1.1.1,x.out.1.1.1.1.1.2,x.out.1.1.1.1.2,x.out.1.1.1.2,
    x.out.1.1.2,x.out.1.2,x.out.2]

def wire (v : Fin 35 → ℝ) := Rank32.wire .square16 (fun i => C (v i)) X

lemma wire_parse (v : Fin 35 → ℝ) : wire v = (parse v).value := rfl

lemma Wiring.parse_weights (x : Wiring) : parse x.weights = x := rfl

theorem Wiring.wire_weights (x : Wiring) : wire x.weights = x.value := by
  rw [wire_parse,x.parse_weights]

theorem path_iff_wire :
    Path p ↔ p.natDegree = 32 ∧ ∃ v, v 1 = 0 ∧ wire v = p := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := h.wiring
    exact ⟨h.1,x.weights,hx,x.wire_weights.trans he⟩
  rintro ⟨h,v,_,rfl⟩
  rw [wire_parse] at h ⊢
  exact (parse v).path h

end
end MultiplicationBudget.AScalar
