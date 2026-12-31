import FourProducts

namespace BitWindows.Binary

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem misses (f : Vec (Option J) → ℤ) (x : Vec (Option J))
    (h : f (x+pole J) ≠ f x) : mark f = 0 := by
  unfold mark
  exact ite_eq_right (fun hx => h (hx _))

theorem otherThree (a b : J) (hab : a ≠ b) :
    mark (face a b (point b) (last J)) = 0 ∧
      mark (face a b (point a + point b) (last J)) = 0 ∧
      mark (face a b (point a) (point b + last J)) = 0 := by
  let x : Vec (Option J) := fun i => if i = some a then 0 else 1
  let y : Vec (Option J) := fun _ => 1
  have hx := rectified a b x (by intro i ha _; simp [x,ha])
  have hx' := rectified a b (x+pole J) (by intro i ha _; simp [x,pole,ha])
  have hy := rectified a b y (by intro i _ _; rfl)
  have hy' := rectified a b (y+pole J) (by intro i _ _; simp [y,pole])
  constructor
  · apply misses _ x
    simp only [face,Bits.cons,hx,hx',lowBit,lastBit]
    simp [x,pole,hab.symm,zeroRead,oneRead,charTwo]
  constructor
  · apply misses _ x
    simp only [face,Bits.cons,hx,hx',Bits.xor,lowBit,lastBit]
    simp [x,pole,hab.symm,zeroRead,oneRead,charTwo]
  · apply misses _ y
    simp only [face,Bits.cons,hy,hy',Bits.xor,lowBit,lastBit]
    simp [y,pole,zeroRead,oneRead,charTwo]

theorem nonextension (a b : J) (hab : a ≠ b) :
    ¬∃ A : (system (Option J)).lattice (Fintype.card J) →+ F,
      ∀ f : Vec (Option J) → ℤ, ∀ h : (system (Option J)).Test (Fintype.card J) f,
        A (Bits.ofTest h) = mark f := by
  rintro ⟨A,hA⟩
  have he :
      Bits.ofTest (shape a b hab (point b) (last J)) -
      Bits.ofTest (shape a b hab (point a + point b) (last J)) -
      Bits.ofTest (shape a b hab (point a) (point b)) +
      Bits.ofTest (shape a b hab (point a) (point b + last J)) = 0 := by
    apply Subtype.ext
    exact linked a b (point a) (point b) (last J)
  have p := congrArg A he
  obtain ⟨h₁,h₂,h₄⟩ := otherThree a b hab
  simp only [map_add,map_sub,map_zero,hA,h₁,h₂,chosen,h₄] at p
  exact absurd p (by decide)

theorem sharp (k : ℕ) (hk : 2 ≤ k) :
    let B := system (Option (Fin k))
    let v := mark (J := Fin k)
    (∀ a : Vec (Option (Fin k)), ∃ l : List (Option (Fin k)), a = (l.map unit).sum) ∧
    B.realizes unit ∧
    (∀ l : List (Vec (Option (Fin k))), l.length ≤ k →
      ∃ F' : (Vec (Option (Fin k)) → ℤ) →+ F, ∀ f, B.depends l f → v f = F' f) ∧
    ¬∃ A : B.lattice k →+ F,
      ∀ f, ∀ h : B.Test k f, A (Bits.ofTest h) = v f := by
  refine ⟨spanning, complete _, ?_, ?_⟩
  · intro l hl
    exact eachWindow l (by rw [Fintype.card_fin]; exact hl)
  · let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    have p := nonextension a b (by intro eq; have := congrArg Fin.val eq; simp [a,b] at this)
    rw [Fintype.card_fin] at p
    exact p

end BitWindows.Binary
