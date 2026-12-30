import KSFinalHwPeel

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)}

def Denom (S : Set (Vec ι)) (q : RatVec ι) : Prop :=
  ∃ (n : ℕ) (x : Vec ι), 0 < n ∧ Reach S x ∧ ∀ i, (x i : ℚ) = n*q i

theorem Denom.add {x y : RatVec ι} (h : Denom S x) (g : Denom S y) :
    Denom S (x+y) := by
  obtain ⟨n,u,p,r,e⟩ := h
  obtain ⟨m,v,s,t,f⟩ := g
  refine ⟨n*m, m • u + n • v, Nat.mul_pos p s,(r.times m).plus (t.times n),?_⟩
  intro i
  simp [e,f]; ring

theorem Denom.scale {x : RatVec ι} (p : Paired S) (h : Denom S x) (a : ℚ) :
    Denom S (a • x) := by
  obtain ⟨n,u,hu,r,e⟩ := h
  refine ⟨a.den*n, a.num • u, Nat.mul_pos a.den_pos hu,r.intTimes p _,?_⟩
  intro i
  have ha : (a.num : ℚ) = a * (a.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast a.den_ne_zero)).mp a.num_div_den
  simp only [Pi.smul_apply, Int.cast_mul, e, Nat.cast_mul, smul_eq_mul]
  rw [ha]; ring

theorem clear_span {q : RatVec ι} (p : Paired S) (h : Known S q) : Denom S q := by
  apply Submodule.span_induction (p := fun v _ => Denom S v) _ _ _ _ h
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨1,x,by decide,⟨1,single hx⟩,by simp [lift]⟩
  · exact ⟨1,0,by decide,⟨0,Word.nil⟩,by simp⟩
  · exact fun _ _ _ _ a b => a.add b
  · exact fun a _ _ b => b.scale p a

theorem fit_from_box {q : RatVec ι} {x : Vec ι} {n : ℕ} (b : Box q)
    (h : ∀ i, (x i : ℚ) = n*q i) : Fits (n+n) (x+x) := by
  intro i
  have lo : -(n : ℚ) ≤ (x i : ℚ) := by
    rw [h]; simpa using mul_le_mul_of_nonneg_left (b i).1 (Nat.cast_nonneg (α := ℚ) n)
  have hi : (x i : ℚ) ≤ n := by
    rw [h]; simpa using mul_le_mul_of_nonneg_left (b i).2 (Nat.cast_nonneg (α := ℚ) n)
  have p : -(n : ℤ) ≤ x i := by exact_mod_cast lo
  have r : x i ≤ n := by exact_mod_cast hi
  rw [Pi.add_apply]
  omega

theorem clear_point {q : RatVec ι} (p : Paired S) (h : q ∈ Q S) :
    ∃ (n : ℕ) (x : Vec ι), 0 < n ∧ Reach S x ∧ Fits n x ∧ average n x = q := by
  obtain ⟨n,x,pos,r,e⟩ := clear_span p h.2
  refine ⟨n+n,x+x, by omega, r.plus r, fit_from_box h.1 e,?_⟩
  funext i
  have hn : ((n+n : ℕ) : ℚ) ≠ 0 := by positivity
  rw [average,div_eq_iff hn]
  simp [e]; ring

end HodgeWidth
end KSFinal
