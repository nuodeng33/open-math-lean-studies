import SwPoly

namespace ScaleWords

variable {K A : Type} [Field K] [AddCommGroup A] [Module K A]
variable {n : ℕ} {f g : K → A}

theorem poly_more (p : Poly n f) : Poly (n+1) f := by
  induction n generalizing f with
  | zero =>
    exact fun a => ⟨_,poly_const 0 0,fun t => by rw [p t a,sub_self,smul_zero]⟩
  | succ n ih =>
    intro a
    obtain ⟨v,i,r⟩ := p a
    exact ⟨v,ih i,r⟩

theorem poly_next (p : Poly n f) : Poly (n+1) (fun t => t • f t) := by
  induction n generalizing f with
  | zero =>
    intro a
    refine ⟨_,poly_const (f a) 0,?_⟩
    intro t
    dsimp only
    rw [p t a,sub_smul]
  | succ n ih =>
    intro a
    obtain ⟨v,i,r⟩ := p a
    refine ⟨_,poly_add (poly_const (f a) (n+1)) (ih i),?_⟩
    intro t
    dsimp only
    rw [smul_add,sub_smul,smul_comm (t-a),← r t,smul_sub]
    abel

end ScaleWords
