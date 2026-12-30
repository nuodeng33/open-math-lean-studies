import KSFinalHwRay

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)}

theorem pad {m n : ℕ} {x : Vec ι} [Nonempty ι] (sig : Signs S) (pair : Paired S)
    (ne : S.Nonempty) (w : Word S m x) (e : Fits n x) (mn : m ≤ n) : Word S n x := by
  obtain ⟨s,hs⟩ := ne
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have a := (w.fits sig i).2.2
  have b := (e i).2.2
  have h0 : Word S 2 0 := by simpa using (single hs).plus (single (pair _ hs))
  have t := w.plus (h0.repeat ((n-m)/2))
  rwa [show m+(n-m)/2*2 = n by omega, smul_zero, add_zero] at t

theorem exact_at_minimum [Nonempty ι] (sig : Signs S) (p : Paired S) (ne : S.Nonempty) :
    P S = Q S ↔ ∀ (x : Vec ι) (n : ℕ), Reach S x → Fits n x →
      (∀ m, Fits m x → n ≤ m) → Word S n x := by
  constructor
  · exact fun h x n r f _ => of_equality sig p h n x r f
  intro h
  apply of_exact sig p
  intro n x r f
  classical
  have ex : ∃ m, Fits m x := ⟨n,f⟩
  exact pad sig p ne (h x _ r (Nat.find_spec ex) (fun _ => Nat.find_min' ex)) f
    (Nat.find_min' ex f)

theorem gap_grows [Nonempty ι] [Fintype S] (sig : Signs S) (p : Paired S)
    (ne : S.Nonempty) (miss : P S ≠ Q S) :
    ∃ (x : Vec ι) (n a b : ℕ), 0 < b ∧ Reach S x ∧ Fits n x ∧
      b*n < a ∧ Word S a (b • x) ∧
      ∀ k m : ℕ, Word S m (k • x) → (k*n)*b + k ≤ m*b := by
  obtain ⟨n,x,_,r,f,fail⟩ := persistent_gap sig p miss
  obtain ⟨a,b,hb,h,low⟩ := ray_minimum r
  have large : b*n < a := by
    by_contra! le
    exact (fail b hb).2.2 (pad sig p ne h (f.scale b) le)
  refine ⟨x,n,a,b,hb,r,f,large,h,?_⟩
  intro k m w
  calc
    _ = k*(b*n+1) := by ring
    _ ≤ k*a := Nat.mul_le_mul_left k large
    _ ≤ m*b := low k m w

end HodgeWidth
end KSFinal
