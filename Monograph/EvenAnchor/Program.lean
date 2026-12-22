module

public import EvenAnchor.Forms

/-! Compile the independent monic coefficients into the previously verified five-product program. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section


def linearTerm (v : V) := d v 5 - c v 3
def constantTerm (v : V) := d v 4 - c v 2 - c v 3 * linearTerm v
def correction (v : V) := d v 3 - c v 1 - c v 2*linearTerm v - c v 3*constantTerm v
def rem2 (v : V) := d v 2 - c v 0 - (c v 1+correction v)*linearTerm v - c v 2*constantTerm v
def rem1 (v : V) := d v 1 - c v 0*linearTerm v - (c v 1+correction v)*constantTerm v
def rem0 (v : V) := d v 0 - c v 0*constantTerm v

def wires (v : V) : Fin 17 → ℝ :=
  ![c v 0,c v 1,c v 2,c v 3,correction v,linearTerm v,constantTerm v,rem2 v,rem1 v,rem0 v,
    b v 0,b v 1,b v 2,e v 0,e v 1,e v 2,1]

def encode (v : V) (i : Fin 17) : ℝ := wires v i - origin i

lemma gate_two (v : V) :
    X*X*(X*X+C (c v 3)*X) + C (c v 2)*(X*X) + C (c v 1)*X + C (c v 0) = quartic v := by
  rw [quartic_form]
  ring

lemma gate_three (v : V) :
    (quartic v+C (correction v)*X)*(X*X+C (linearTerm v)*X+C (constantTerm v)) +
      C (rem2 v)*(X*X) + C (rem1 v)*X + C (rem0 v) = sextic v := by
  rw [quartic_form,sextic_form]
  simp only [rem0,rem1,rem2,correction,constantTerm,linearTerm,map_add,map_mul,map_sub]
  ring

theorem encode_eq (v : V) : output (encode v) = value v := by
  have h (i : Fin 17) : weights (encode v) i = wires v i := by
    unfold weights encode
    ring
  simp only [output,h,wire]
  change C (1:ℝ) * _ + _ = _
  simp only [map_one,one_mul]
  let A : ℝ[X] := X*X*(X*X+C (c v 3)*X) + C (c v 2)*(X*X) + C (c v 1)*X + C (c v 0)
  let D := (A+C (correction v)*X)*(X*X+C (linearTerm v)*X+C (constantTerm v)) +
    C (rem2 v)*(X*X) + C (rem1 v)*X + C (rem0 v)
  change D * (A * (D + (C (b v 0)+C (b v 1)*X+C (b v 2)*(X*X))) +
    (C (e v 0)+C (e v 1)*X+C (e v 2)*(X*X))) + C 256 = value v
  have ha : A = quartic v := gate_two v
  have hd : D = sextic v := by unfold D; rw [ha]; exact gate_three v
  rw [ha,hd,← sq,value,offset_form,tail_form]

theorem value_program (v : V) : Computes (inputs ℝ) 5 (value v) :=
  encode_eq v ▸ chart_computes (encode v)

end
end MultiplicationBudget.Even32.Manuscript
