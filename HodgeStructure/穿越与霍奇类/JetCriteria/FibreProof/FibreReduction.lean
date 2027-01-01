namespace FibreReduction

def bit (b : Bool) := if b then 1 else 0

/-- Parity of vertical factors at zero, the two simple roots, infinity.
    The two diagonal factors are added separately. -/
def vertical (l i : Bool) := 2 + bit (xor l i) + bit i + bit i + bit (xor l i)

def horizontal (j : Bool) := 2 + bit j + bit (!j) + bit j + bit (!j)

def fourfold (l i j : Bool) :=
  bit (xor l i && j) + bit (xor l i && !j)

theorem rows (l i j : Bool) :
    horizontal j = 4 ∧
    ((vertical l i = 2 ∧ fourfold l i j = 0) ∨
      (vertical l i = 4 ∧ fourfold l i j ≤ 1) ∨
      (vertical l i = 6 ∧ fourfold l i j = 1)) := by
  cases l <;> cases i <;> cases j <;> decide

theorem afterBlowups (l i j : Bool)
    (hasForm : 2 + fourfold l i j ≤ vertical l i / 2) :
    horizontal j = 4 ∧ vertical l i / 2 - fourfold l i j = 2 ∧
      ((vertical l i = 4 ∧ fourfold l i j = 0) ∨
       (vertical l i = 6 ∧ fourfold l i j = 1)) := by
  obtain ⟨hh, hv⟩ := rows l i j
  exact ⟨hh, by omega⟩

theorem exactlyTwo (l : Bool) :
    (List.filter (fun p : Bool × Bool =>
        decide (2 + fourfold l p.1 p.2 ≤ vertical l p.1 / 2))
        [(false,false),(false,true),(true,false),(true,true)]).length = 2 := by
  cases l <;> decide

end FibreReduction