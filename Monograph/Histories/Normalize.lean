module

public import Histories.Wires

/-! Factoring the actual labelled runs into raw wire coordinates. Normalized products may differ by old registers. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section


abbrev Row := ℕ → ℝ

/-- This order of addition is the one used by Rank32.wire. Coefficient
0 goes with the newest register in bs. -/
def mix (f : Poly) : List Poly → Row → Poly
  | [], _ => f
  | g::gs, u => mix f gs (u ∘ Nat.succ) + C (u 0)*g

def operand (bs : List Poly) (i : ℕ) (u : Row) : Poly :=
  match bs.drop (bs.length-i) with
  | [] => 1
  | f::fs => mix f fs u

def affine (bs : List Poly) (c : ℝ) (u : Row) := mix (C c) bs u

theorem mix_exists (f : Poly) (bs : List Poly) (xs : List ℝ) :
    ∃ u, f + linearPart bs xs = mix f bs u := by
  induction bs generalizing xs with
  | nil => exact ⟨fun _ => 0,by simp [mix,linearPart]⟩
  | cons b bs ih =>
    cases xs with
    | nil =>
      obtain ⟨u,h⟩ := ih []
      refine ⟨fun i => Nat.casesOn i 0 u,?_⟩
      change f + 0 = mix f bs u + C 0*b
      rw [←h]
      cases bs <;> simp [linearPart]
    | cons a xs =>
      obtain ⟨u,h⟩ := ih xs
      refine ⟨fun i => Nat.casesOn i a u,?_⟩
      change f + (a • b + linearPart bs xs) = mix f bs u + C a*b
      rw [←h,smul_eq_C_mul]
      abel

theorem operand_exists (bs : List Poly) (i : ℕ) (xs : List ℝ) :
    ∃ u, Normal.factor bs i xs = operand bs i u := by
  unfold Normal.factor operand
  cases bs.drop (bs.length-i) with
  | nil => exact ⟨fun _ => 0,rfl⟩
  | cons b bs => exact mix_exists b bs xs

def Stage (bs : List Poly) (ds : Degrees) (h : History) (p : Poly) :=
  Compatible bs ds ∧ Reaches (spanList bs) h p

variable {p : Poly} {ds : Degrees} {bs : List Poly} {a b : ℕ} {h : History}

theorem Stage.step (stage : Stage bs ds ((a,b)::h) p) (hr : Growing ds a b)
    (i j : ℕ) (hi : ds.idxOf a=i) (hj : ds.idxOf b=j) :
    ∃ u v : Row,
      Stage (operand bs i u * operand bs j v :: bs) (extendDegrees ds a b) h p := by
  obtain ⟨c,W,run,hp⟩ := stage
  obtain ⟨xs,ys,_,_,V,inc,tail⟩ := normalized_step run c le_rfl hr.1
  obtain ⟨u,hu⟩ := operand_exists bs i xs
  obtain ⟨v,hv⟩ := operand_exists bs j ys
  refine ⟨u,v,?_⟩
  rw [←hu,←hv,←hi,←hj]
  exact ⟨compatible_product c hr xs ys,Reaches.mono ⟨_,tail,hp⟩ inc⟩

theorem Stage.output (stage : Stage bs ds [] p) :
    ∃ c u, p = affine bs c u := by
  obtain ⟨_,W,pr,hp⟩ := stage
  obtain rfl := walk_nil_iff.mp pr
  obtain ⟨c,xs,_,eq⟩ := repr_linear hp
  obtain ⟨u,hu⟩ := mix_exists (C c) bs xs
  exact ⟨c,u,eq.trans hu⟩

/-- The common prefix. Each successive frame contains the actual previous
space. The corresponding degrees are certified at every substitution. -/
theorem stage_twelve (pr : Reaches (inputs ℝ) (stem ++ h) p) :
    ∃ b₁ b₂ c₁ c₂ d₁ d₂ : Row,
      let a := (X*X : Poly)
      let b := (a+C (b₁ 0)*X)*(a+C (b₂ 0)*X)
      let c := (b+C (c₁ 1)*X+C (c₁ 0)*a)*(b+C (c₂ 1)*X+C (c₂ 0)*a)
      let d := (b+C (d₁ 1)*X+C (d₁ 0)*a)*(c+C (d₂ 2)*X+C (d₂ 1)*a+C (d₂ 0)*b)
      Stage [d,c,b,a,X] [0,1,2,4,8,12] h p := by
  have start : Stage [X] [0,1] (stem ++ h) p := ⟨compatible_start,pr.mono inputs_le⟩
  obtain ⟨_,_,s₂⟩ := start.step (by decide) 1 1 rfl rfl
  obtain ⟨b₁,b₂,s₄⟩ := s₂.step (by decide) 2 2 rfl rfl
  obtain ⟨c₁,c₂,s₈⟩ := s₄.step (by decide) 3 3 rfl rfl
  obtain ⟨d₁,d₂,s₁₂⟩ := s₈.step (by decide) 3 4 rfl rfl
  exact ⟨b₁,b₂,c₁,c₂,d₁,d₂,s₁₂⟩

end
end MultiplicationBudget.Histories
