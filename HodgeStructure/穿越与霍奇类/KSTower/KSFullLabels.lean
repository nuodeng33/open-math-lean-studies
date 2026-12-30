import KSFullIntegrate

namespace KSGrid
open NineTable Finset

/-- A row group is either the full support, one of the two lines
read by a double support, or the complete double support. -/
inductive Shape
  | base | fst | snd | both

def shape : V → Shape :=
 ![.base,.base,.fst,.fst,.snd,.snd,.both,.both]

abbrev All (n : ℕ) := Fin 32 × Fin 32 × Fin n

def part (n : ℕ) : Shape → Type
  | .base => Unit
  | .fst | .snd => Fin 32
  | .both => All n

def extra (n : ℕ) : Shape → Type
  | .base => All n
  | .fst | .snd => Fin 32 × Fin n
  | .both => Unit

instance (n : ℕ) (s : Shape) : Fintype (part n s) := by
  cases s <;> unfold part <;> infer_instance

instance (n : ℕ) (s : Shape) : Fintype (extra n s) := by
  cases s <;> unfold extra <;> infer_instance

def separate (n : ℕ) : (s : Shape) → All n ≃ (part n s × extra n s)
  | .base => ⟨fun x => ((),x), fun y => y.2, fun _ => rfl, fun _ => rfl⟩
  | .fst => Equiv.refl _
  | .snd => ⟨fun x => (x.2.1, x.1, x.2.2), fun y => (y.2.1, y.1, y.2.2),
            fun _ => rfl, fun _ => rfl⟩
  | .both => ⟨fun x => (x,()), fun y => y.1, fun _ => rfl, fun _ => rfl⟩

/-- The second isogeny contributes a factor 2^4 on the right
double supports, in addition to 32 choices for each original line. -/
abbrev Component (p : Node) := part 1 (shape p.1) × part 16 (shape p.2)
abbrev Padding (p : Node) := extra 1 (shape p.1) × extra 16 (shape p.2)
abbrev Labels := All 1 × All 16

def tagEquiv (p : Node) : Labels ≃ Component p × Padding p where
  toFun r :=
    let x := separate 1 (shape p.1) r.1
    let y := separate 16 (shape p.2) r.2
    ((x.1,y.1),(x.2,y.2))
  invFun z := ((separate 1 (shape p.1)).symm (z.1.1,z.2.1),
               (separate 16 (shape p.2)).symm (z.1.2,z.2.2))
  left_inv := by intro r; simp
  right_inv := by intro z; simp

def tag (p : Node) (r : Labels) := (tagEquiv p r).1

theorem constantRoot (r s : Labels) : tag (0,0) r = tag (0,0) s := rfl

theorem onto (p : Node) (b : Component p) : ∃ r, tag p r = b := by
  let r : Labels := ((0,0,0),(0,0,0))
  refine ⟨(tagEquiv p).symm (b,(tagEquiv p r).2),?_⟩
  simp [tag]

def sizes (n : ℕ) : Shape → ℕ
   | .base => 1
   | .fst | .snd => 32
   | .both => 32*(32*n)

theorem cardPart (n : ℕ) (s : Shape) : Fintype.card (part n s) = sizes n s := by
  cases s
  · change Fintype.card Unit = _
    simp [sizes]
  · exact Fintype.card_fin _
  · exact Fintype.card_fin _
  · change Fintype.card (All n) = _
    simp [All,sizes]

theorem countParts (n : ℕ) : (∑ i, sizes n (shape i)) = 130+2048*n := by
  simp [shape,Fin.sum_univ_succ,sizes]
  omega

theorem branchCount : Fintype.card (Σ p, Component p) = 71651844 := by
  rw [Fintype.card_sigma,Fintype.sum_prod_type]
  simp only [Component,Fintype.card_prod,cardPart]
  change (∑ i : V, ∑ j : V, sizes 1 (shape i) * sizes 16 (shape j)) = _
  simp only [←mul_sum,←sum_mul,countParts]
  norm_num

theorem uniform (p : Node) (f : Component p → ℤ) :
    ∑ r : Labels, f (tag p r) =
      (Fintype.card (Padding p):ℤ) * ∑ b, f b := by
  rw [Fintype.sum_equiv (tagEquiv p) _ (fun z => f z.1) (by intro r; rfl),
      Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]

end KSGrid
