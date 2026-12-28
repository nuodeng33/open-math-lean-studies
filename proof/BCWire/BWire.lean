module

public import BCWire.BStage

/-! PAIR-CHARTS. The genuine B path and the original 35 real product20 coordinates. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

namespace B

def parse (v : Fin 35 → ℝ) : Wire :=
  ⟨⟨(v 0,v 1),(v 2,v 3),(v 4,v 5),(v 6,v 7),((v 8,v 9),v 10)⟩,
    ((v 11,v 12),v 13),(((v 14,v 15),v 16),v 17),(((v 18,v 19),v 20),v 21),((((v 22,v 23),v 24),v 25),v 26),
    v 27,((((((v 28,v 29),v 30),v 31),v 32),v 33),v 34)⟩

def Wire.weights (w : Wire) : Fin 35 → ℝ :=
  ![w.p.x.1,w.p.x.2,w.p.l.1,w.p.l.2,w.p.r.1,w.p.r.2,w.p.u.1,w.p.u.2,
    w.p.v.1.1,w.p.v.1.2,w.p.v.2,w.s.1.1,w.s.1.2,w.s.2,
    w.t.1.1.1,w.t.1.1.2,w.t.1.2,w.t.2,w.i.1.1.1,
    w.i.1.1.2,w.i.1.2,w.i.2,w.j.1.1.1.1,
    w.j.1.1.1.2,w.j.1.1.2,w.j.1.2,w.j.2,w.off,
    w.out.1.1.1.1.1.1,w.out.1.1.1.1.1.2,w.out.1.1.1.1.2,w.out.1.1.1.2,w.out.1.1.2,w.out.1.2,w.out.2]

def original (v : Fin 35 → ℝ) := Rank32.wire .product20 (fun i => C (v i)) X

lemma parse_original (v : Fin 35 → ℝ) : original v = (parse v).value := rfl

lemma Wire.parse_weights (w : Wire) : parse w.weights = w := rfl

theorem path_iff {P : ℝ[X]} :
    BCScalar.Path .B P ↔ P.natDegree = 32 ∧ ∃ v, v 1 = 0 ∧ original v = P := by
  constructor
  · intro h
    obtain ⟨w,hx,he⟩ := decode h
    exact ⟨h.1,w.weights,hx,by rw [parse_original,w.parse_weights,he]⟩
  rintro ⟨h,v,_,rfl⟩
  rw [parse_original] at h ⊢
  exact (parse v).actual _ (parse v).mem h

theorem mem_closure (v : Fin 35 → ℝ) :
    BCScalar.coeffs (original v) ∈ closure (BCScalar.outputs .B) := by
  rw [parse_original]
  exact wire_limit _ _ (parse v).mem (parse v).actual

end B

end
end MultiplicationBudget.BCWire
