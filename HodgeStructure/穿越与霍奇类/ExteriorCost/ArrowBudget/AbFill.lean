import AbPrice

namespace ArrowBudget

def up : Step := (1/4,1/2)
def down : Step := (3/4,1/2)
def cross : Step := (3/4,1/4)
def back : Step := (1/2,1/4)

def block (x y z : ℕ) : Table :=
  List.replicate x up ++ List.replicate y down ++ List.replicate z cross

def model (a r w n : ℕ) : Table :=
  block (a+w) (a+r) w ++ List.replicate n up ++ List.replicate n back

theorem four (s : Step) (h : s = up ∨ s = down ∨ s = cross ∨ s = back) :
    valid s := by
  rcases h with h|h|h|h <;> subst s <;> norm_num [up,down,cross,back,valid]

theorem marks (a r w n : ℕ) (s : Step) (h : s ∈ model a r w n) : valid s := by
  apply four
  simp only [model,block,List.mem_append,List.mem_replicate] at h
  tauto

theorem gval : degree up = 1 ∧ degree down = -1 ∧ degree cross = -1 ∧ degree back = -1 := by
  norm_num [degree,up,down,cross,back]

theorem mature (a r w n : ℕ) :
    mass (model a r w n) degree = -(r:ℤ) := by
  simp only [model,block,mass_add,mass_repeat,gval.1,gval.2.1,gval.2.2.1,gval.2.2.2]
  push_cast
  ring

theorem rows (a r w n : ℕ) (f : ℚ → ℤ) :
    mass (model a r w n) (flow f) = goal a (a+(r:ℤ)+w) f := by
  simp only [model,block,mass_add,mass_repeat]
  simp only [goal,flow,up,down,cross,back]
  push_cast
  ring

theorem build (a r w n : ℕ) :
    Fits a (a+(r:ℤ)+w) r (model a r w n) :=
  ⟨marks a r w n,mature a r w n,fun x => rows a r w n (pt x)⟩

theorem size (a r w n : ℕ) :
    (model a r w n).length = 2*a+r+2*w+2*n := by
  rw [model,block]
  simp only [List.length_append,List.length_replicate]
  omega

theorem spectrum (a r w h : ℕ) :
    (∃ L : Table, Fits a (a+(r:ℤ)+w) r L ∧ L.length = h) ↔
          ∃ n : ℕ, h = 2*a+r+2*w+2*n := by
  constructor
  · rintro ⟨L,H,Lh⟩
    have T := price H
    have P := (clean L).1
    exact ⟨(mass L fine).toNat,by omega⟩
  · rintro ⟨n,rfl⟩
    exact ⟨model a r w n,build a r w n,size a r w n⟩

end ArrowBudget
