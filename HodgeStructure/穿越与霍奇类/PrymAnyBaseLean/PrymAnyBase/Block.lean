/-! Recover all coordinate translations from one marked branch in each block. -/
namespace PrymAnyBase

section

variable {I C : Type} [DecidableEq I] [Lean.Grind.AddCommGroup C]

def oneSlot (i : I) (a : C) (j : I) : C := if j=i then a else 0

theorem supported (P : (I → C) → Prop) (zero : P (fun _ => 0))
    (add : ∀ f g, P f → P g → P (fun i => f i + g i))
    (one : ∀ i a, P (oneSlot i a)) (L : List I)
    (f : I → C) (h : ∀ i, i ∉ L → f i=0) : P f := by
  induction L generalizing f with
  | nil =>
    have he : f = fun _ => 0 := funext (fun i => h i (by simp))
    exact he.symm ▸ zero
  | cons i L ih =>
    let g := fun j => if j=i then (0:C) else f j
    have hg : P g := by
      apply ih
      intro j hj
      by_cases e : j=i
      · simp [g,e]
      · simp [g,e,h j (by simp [e,hj])]
    have he : f=fun j => g j+oneSlot i (f i) j := by
      funext j
      by_cases e : j=i
      · simp only [g,oneSlot,e,ite_true,Lean.Grind.AddCommMonoid.zero_add]
      · simp only [g,oneSlot,e,ite_false,Lean.Grind.AddCommMonoid.add_zero]
    exact he.symm ▸ add g _ hg (one i (f i))

theorem full_kernel (P : (I → C) → Prop) (zero : P (fun _ => 0))
    (add : ∀ f g, P f → P g → P (fun i => f i + g i))
    (a : I) (one : ∀ c, P (oneSlot a c))
    (move : ∀ i c, P (oneSlot a c) → P (oneSlot i c))
    (L : List I) (h : ∀ i, i ∈ L) : ∀ f, P f := by
  intro f
  exact supported P zero add (fun i c => move i c (one c)) L f (fun i h1 => False.elim (h1 (h i)))

end

theorem split_size (g b : Nat) (hg : 0 < g) (hb : 3 ≤ b) :
    3 ≤ 2*g+b-2 ∧ 2*g < 2*g+b-2 ∧
    (2*g)^2 < (2*g+b-2)^2 - 1 := by
  have h1 : 2*g+1 ≤ 2*g+b-2 := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 : (2*g+1)^2=(2*g)^2+4*g+1 := by grind
  omega

end PrymAnyBase
