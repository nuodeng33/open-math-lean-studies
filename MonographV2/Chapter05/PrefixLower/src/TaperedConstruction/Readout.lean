module

public import TaperedConstruction.Row

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

namespace Row

variable {ι : Type*} {p : Widths} {s k r : ℕ} {u : Row}
  {V : Bank ι} {F G : ℕ → Formal ι} {d g : Request ι}

theorem Valid.readout (h : u.Valid p s) (base : Base V) (ready : p.Ready s V)
    (hf : p.Carries s V F d) (hg : p.freeCarries s V G g) (hr : r ≤ 2^k)
    (bound : u.length p + (p.cap u.depth+p.cap u.depth) ≤ r) :
    ∃ W, Build r V (u.cost k) W ∧ ∃ P,
      Usable W (u.length p + (p.cap u.depth+p.cap u.depth)) P ∧
        TaperedConstruction.origin P = 0 ∧
        ∀ l, variation l P = u.segment p (fun i => d i l) (fun i => g i l) := by
  have eq : u.length p = u.M * (u.C * u.stride p) := by rw [length,count,Nat.mul_assoc]
  have h₁ : p.L u.depth ≤ u.stride p := Nat.le_add_right _ _
  have h₂ := bound
  rw [eq] at h₂
  obtain ⟨U,hu,hp⟩ := base.packed hr h₁ h.cell h₂
    (F := fun j => F (u.first+j)) (G := fun j => G (u.first+j))
    (fun _ hj => (h.carry hf hg hj).1) (fun _ hj => (h.carry hf hg hj).2.1)
  rw [←eq] at hp
  change Usable U _ (u.sectionValue p F G) at hp
  have ha : X ^ u.first ∈ U := by
    have hn : u.first < p.w 0 := by have := h.pos; have := h.within; omega
    have hm := ready.initial u.first hn
    rw [fixed_power] at hm
    exact hu.include hm
  have hprep := (ready.transport hu.include).restrict h.stage
  obtain ⟨W,hw,hq⟩ := hprep.base_block (base.transport hu.include) hr ha h.pos
    (h.room.trans bound)
  refine ⟨W,.merge hu hw ?_,_,(hp.transport hw.include).sub (hq.weaken h.room),?_,fun l => ?_⟩
  · rw [cost,count]
    omega
  · rw [origin_sub,origin_fixed,h.origin hf hg,sub_self]
  · rw [variation_sub,variation_fixed,h.differential hf hg,sub_zero]

end Row
end
end MultiplicationBudget.TaperedConstruction
