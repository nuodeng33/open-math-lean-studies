import JetLengthBound

namespace JetLength

abbrev Faces (B I K : Type) := B → Finset I → K

variable {K B I J : Type} [Field K]

def vacuum : Faces B I K := fun _ S => if S.card = 0 then 1 else 0

def part (d : ℕ) : Faces B I K →ₗ[K] Faces B I K where
  toFun f b S := if S.card = d then f b S else 0
  map_add' f g := by ext b S; by_cases h : S.card = d <;> simp [h]
  map_smul' r f := by ext b S; by_cases h : S.card = d <;> simp [h]

def Starts (d : ℕ) (f : Faces B I K) : Prop := ∀ b S, S.card < d → f b S = 0

def Pure (d : ℕ) (f : Faces B I K) : Prop := ∀ b S, S.card ≠ d → f b S = 0

theorem zero_below {f : Faces B I K} {d : ℕ} (h : Starts d f) (j : ℕ) (hj : j < d) :
    part j f = 0 := by
  ext b S
  by_cases he : S.card = j
  · simp [part,he,h b S (by omega)]
  simp [part,he]

theorem pure_return {f : Faces B I K} {d : ℕ} (h : Pure d f) : part d f = f := by
  ext b S
  by_cases he : S.card = d
  · simp [part,he]
  simp [part,he,h b S he]

theorem pure_stop [Fintype I] {f : Faces B I K} {d : ℕ} (h : Pure d f)
    (hd : Fintype.card I < d) : f = 0 := by
  ext b S
  exact h b S (ne_of_lt (lt_of_le_of_lt (Finset.card_le_univ S) hd))

end JetLength
