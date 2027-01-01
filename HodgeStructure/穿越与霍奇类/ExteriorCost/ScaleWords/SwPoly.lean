import SwBridge

namespace ScaleWords

variable {K A : Type} [Field K] [AddCommGroup A] [Module K A]
variable {n : ℕ} {f g : K → A}

def Poly : ℕ → (K → A) → Prop
  | 0, h => ∀ t a, h t = h a
  | k+1, h => ∀ a, ∃ v, Poly k v ∧ ∀ t, h t - h a = (t-a) • v t

theorem poly_const (x : A) (n : ℕ) : Poly n (fun _ : K => x) := by
  induction n generalizing x with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih 0,fun _ => by rw [sub_self,smul_zero]⟩

theorem poly_add (p : Poly n f) (q : Poly n g) : Poly n (fun u => f u + g u) := by
  induction n generalizing f g with
  | zero => exact fun t u => by dsimp only; rw [p t u,q t u]
  | succ n ih =>
    intro a
    obtain ⟨v,i,r⟩ := p a
    obtain ⟨w,j,s⟩ := q a
    refine ⟨_,ih i j,?_⟩
    intro t
    dsimp only
    rw [smul_add,← r t,← s t]; abel

theorem poly_map (p : Poly n f) (T : A →ₗ[K] A) : Poly n (fun u => T (f u)) := by
  induction n generalizing f with
  | zero => exact fun t u => congrArg T (p t u)
  | succ n ih =>
    intro a
    obtain ⟨v,i,r⟩ := p a
    exact ⟨_,ih i,fun t => by rw [← map_sub,r t,map_smul]⟩

end ScaleWords
