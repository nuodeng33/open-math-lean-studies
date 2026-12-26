module

public import TensorFrontiers.TR10.Cubic.Upper.Chosen

/-! Index conventions for the table certificate. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ}

abbrev Faces (n m : ℕ) := Fin m → Fin 4 → Fin n
abbrev Edges (n : ℕ) := Fin 4 → Fin n → Fin n → ℤ
abbrev Near (n : ℕ) := Fin n → Option (Fin 4)

noncomputable def θ (v : Fin n) : Vec := curve (v.val : ℂ)

def tag (v : Fin n) : Option (Fin 4) :=
  if h : v.val < 12 then some ⟨v.val / 3, by omega⟩ else none

def corners (hn : 12 ≤ n) (a : Fin 4) (i : Fin 3) : Fin n :=
  ⟨3 * a.val + i.val, by omega⟩

noncomputable def duals (v : Fin n) : Vec :=
  bases (((v.val / 3) * 3 : ℕ) : ℂ) ⟨v.val % 3, by omega⟩

theorem unmarked (v : Fin n) : tag v = none ↔ 12 ≤ v.val := by
  unfold tag
  split_ifs <;> simp_all

theorem marked (hn : 12 ≤ n) (a : Fin 4) (i : Fin 3) :
    tag (corners hn a i) = some a := by
  unfold tag
  rw [dite_eq_left (by simp [corners]; omega)]
  congr 1
  apply Fin.ext
  simp [corners]
  omega

theorem triples (hn : 12 ≤ n) : Triples tag (corners hn) := by
  constructor
  · intro a i j he
    apply Fin.ext
    simpa [corners] using he
  intro a v
  constructor
  · unfold tag
    split
    · intro ha
      cases Option.some.inj ha
      refine ⟨⟨v.val % 3, by omega⟩, Fin.ext ?_⟩
      simp [corners]
      omega
    simp
  rintro ⟨i,rfl⟩
  exact marked hn a i

theorem duals_corners (hn : 12 ≤ n) (a : Fin 4) (i : Fin 3) :
    duals (corners hn a i) = bases ((3 * a.val : ℕ) : ℂ) i := by
  unfold duals
  rw [show (corners hn a i).val / 3 * 3 = 3 * a.val from by
    simp only [corners]; omega]
  congr 1
  apply Fin.ext
  simp only [corners]
  omega

theorem θ_corners (hn : 12 ≤ n) (a : Fin 4) (i : Fin 3) :
    θ (corners hn a i) = curve (marks ((3 * a.val : ℕ) : ℂ) i) := by
  fin_cases i <;> simp [θ,corners,marks]

theorem paired (hn : 12 ≤ n) : Paired (θ (n := n)) duals tag := by
  constructor
  intro a v w hv hw
  obtain ⟨i,rfl⟩ := ((triples hn).fiber a v).mp hv
  obtain ⟨j,rfl⟩ := ((triples hn).fiber a w).mp hw
  rw [duals_corners,θ_corners,marked_dual,((triples hn).distinct a).eq_iff]
  by_cases h : j = i <;> simp [h]

theorem det_ne (hn : 12 ≤ n) (i : Fin 3) :
    vol (duals (corners hn 0 i)) (duals (corners hn 1 0))
      (duals (corners hn 2 0)) ≠ 0 := by
  rw [duals_corners,duals_corners,duals_corners]
  fin_cases i <;> norm_num [bases,lag,vol_scale,vol]

end TensorFrontiers.TR10.Cubic.Upper.Check
