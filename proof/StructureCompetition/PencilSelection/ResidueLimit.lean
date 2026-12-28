module

public import StructureCompetition.PencilSelection.MixedGuard

/-!
# Continuity of the two residues on the seven-row space

PAIR-OBSTRUCTION.md §3. Each division in the square root uses the
fixed denominator two. The entire recursion is continuous before
specializing the two quartic parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure OddLimit (g : ℕ → OddRows) (G : OddRows) : Prop where
  h2 : Tendsto (fun j => (g j).x2) atTop (𝓝 G.x2)
  h3 : Tendsto (fun j => (g j).x3) atTop (𝓝 G.x3)
  h4 : Tendsto (fun j => (g j).x4) atTop (𝓝 G.x4)
  h5 : Tendsto (fun j => (g j).x5) atTop (𝓝 G.x5)
  h6 : Tendsto (fun j => (g j).x6) atTop (𝓝 G.x6)
  h7 : Tendsto (fun j => (g j).x7) atTop (𝓝 G.x7)
  h9 : Tendsto (fun j => (g j).x9) atTop (𝓝 G.x9)

variable {g : ℕ → OddRows} {G : OddRows} {a b : ℕ → ℝ} {A B : ℝ}
variable {p : ℕ → ℝ[X]} {P : ℝ[X]}

theorem CoeffLimit.read (h : CoeffLimit p P) : OddLimit (fun n => readOdd (p n)) (readOdd P) :=
  ⟨h 18,h 17,h 16,h 15,h 14,h 13,h 11⟩

theorem OddLimit.divide (h : OddLimit g G) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) :
    OddLimit (fun n => (g n).divide (a n) (b n)) (G.divide A B) := by
  have h2 := h.h2.sub ha
  have h3 := h.h3.sub hb
  have h4 := h.h4.sub (ha.mul h2)
  have h5 := (h.h5.sub (ha.mul h3)).sub (hb.mul h2)
  have h6 := (h.h6.sub (ha.mul h4)).sub (hb.mul h3)
  have h7 := (h.h7.sub (ha.mul h5)).sub (hb.mul h4)
  exact ⟨h2,h3,h4,h5,h6,h7,(h.h9.sub (ha.mul h7)).sub (hb.mul h6)⟩

theorem OddLimit.residue (h : OddLimit g G) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => (g n).residue) atTop (𝓝 G.residue) ∧
    Tendsto (fun n => (g n).slope (a n) (b n)) atTop (𝓝 (G.slope A B)) := by
  have ht : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h2 := h.h2.div_const 2
  have h3 := h.h3.div_const 2
  have h4 := (h.h4.sub (h2.pow 2)).div_const 2
  have h5 := (h.h5.sub ((ht.mul h2).mul h3)).div_const 2
  have h6 := ((h.h6.sub (h3.pow 2)).sub ((ht.mul h2).mul h4)).div_const 2
  have h7 := ((h.h7.sub ((ht.mul h2).mul h5)).sub ((ht.mul h3).mul h4)).div_const 2
  have h9 := ht.mul (((h2.mul h7).add (h3.mul h6)).add (h4.mul h5))
  have slope := ((h5.sub (ha.mul h3)).sub (hb.mul h2)).add ((ht.mul ha).mul hb)
  exact ⟨(h.h9.sub h9).div_const 2,slope.neg.div_const 2⟩

end
end StructureCompetition.PencilSelection
