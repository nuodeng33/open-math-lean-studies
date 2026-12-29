import FiberBlocks

noncomputable section
namespace TraceLimit

variable {F : Type*} [Field F] [CharZero F]

abbrev Tile := Fin 256

def hits : Finset Tile := {1,2,4,8,16,32,64,128,14,13,11,7,224,208,176,112}

theorem count : hits.card = 16 ∧ (0:Tile) ∉ hits := by decide

def extra (j : F) := -mixed j rot + mixed j (parity ∘ rot) +
                      mixed j (hop ∘ rot) + mixed j (leap ∘ rot)

def entry (j : F) (k : Tile) :=
  pure j + (if k = 0 then extra j else 0) +
                    (if k ∈ hits then mixed j (parity ∘ rot) else 0)

omit [CharZero F] in
theorem values (j : F) (hj : j*j = -1) (k : Tile) :
    entry j k = if k = 0 then 24 else if k ∈ hits then 12 else 8 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := lowSlots j hj
  have h := count.2
  rw [entry,pureSlot j hj,extra,h₀,h₁,h₂,h₃]
  by_cases hk : k = 0
  · subst k
    simp [h]
    ring
  · by_cases hn : k ∈ hits
    · simp [hn,hk]
      ring
    · simp [hn,hk]

theorem neverZero (j : F) (hj : j*j = -1) (k : Tile) : entry j k ≠ 0 := by
  rw [values j hj k]
  split
  · norm_num
  · split <;> norm_num

abbrev Rows (F : Type*) := Tile → F × F

def around (j : F) (x : Rows F) : Rows F :=
  fun k => (entry j k * (x k).2, -entry j k * (x k).1)

theorem closed (j : F) (hj : j*j = -1) (x : Rows F) (h : around j x = 0) : x = 0 := by
  funext k
  have ha := congrArg Prod.fst (congrFun h k)
  have hb := congrArg Prod.snd (congrFun h k)
  have hn := neverZero j hj k
  simp only [around,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,mul_eq_zero,
    neg_eq_zero,hn,false_or] at ha hb
  exact Prod.ext hb ha

end TraceLimit
