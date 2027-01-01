import FermatLaneBasis

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

variable {v : ℕ → A} (h : Laws v)
include h

theorem normalized :
    alpha v = v 2 - v 16 + v 24 - v 26 + v 32 - v 36 - v 38 - v 48 + v 52 + v 54 := by
  unfold alpha
  rw [odd_shift h (j:=1) (by decide) (by decide),
    show (55:ℕ)-1=54 from rfl,
    show (2:ℕ)*1=2 from rfl,
    odd_shift h (j:=31) (by decide) (by decide),
    show (55:ℕ)-31=24 from rfl,
    show (2:ℕ)*31=62 from rfl,
    mirror h (j:=48) (k:=62) rfl (by decide) (by decide),
    mirror h (j:=29) (k:=81) rfl (by decide) (by decide),
    odd_shift h (j:=29) (by decide) (by decide),
    show (55:ℕ)-29=26 from rfl,
    show (2:ℕ)*29=58 from rfl,
    mirror h (j:=52) (k:=58) rfl (by decide) (by decide),
    mirror h (j:=19) (k:=91) rfl (by decide) (by decide),
    odd_shift h (j:=19) (by decide) (by decide),
    show (55:ℕ)-19=36 from rfl,
    show (2:ℕ)*19=38 from rfl,
    mirror h (j:=39) (k:=71) rfl (by decide) (by decide),
    odd_shift h (j:=39) (by decide) (by decide),
    show (55:ℕ)-39=16 from rfl,
    show (2:ℕ)*39=78 from rfl,
    mirror h (j:=32) (k:=78) rfl (by decide) (by decide),
    h.half]
  abel

end FermatLane
