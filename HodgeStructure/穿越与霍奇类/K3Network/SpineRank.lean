import SpineNumbers

namespace KSSpine

def Balanced (d : Nat) : Prop :=
  ∃ paired fixed : Nat, d*d = 1 + 2*paired + fixed ∧ (-1 : Int)^fixed = 1

theorem parity (f : Nat) (h : (-1 : Int)^f = 1) : f % 2 = 0 := by
  have h2 : 2*(f/2) + f%2 = f := Nat.div_add_mod f 2
  have hl : f%2 < 2 := Nat.mod_lt f (by decide)
  by_cases he : f%2 = 0
  · exact he
  have ho : f = 2*(f/2) + 1 := by omega
  have hn : (-1 : Int)^f = -1 := by
    conv => lhs; rw [ho, Int.pow_succ, Int.pow_mul]
    have hu : (-1 : Int)^2 = 1 := by decide
    rw [hu, Int.one_pow, Int.one_mul]
  omega

theorem rank_one {d : Nat} (hb : Balanced d) : d % 2 = 1 := by
  obtain ⟨p, f, he, hs⟩ := hb
  have he' : d*d%2 = 1 := by
    have := parity f hs
    omega
  rw [Nat.mul_mod] at he'
  have : d%2 < 2 := Nat.mod_lt d (by decide)
  by_cases h : d%2 = 0
  · simp [h] at he'
  · omega

theorem no_tensor {a d e x y : Nat} (ha : Carrier a) (hd : 2 ≤ d)
    (ho : d ≤ e) (hn : d*e = vol a) (hg : 62 ≤ d + e)
    (hx : 0 < x) (hy : 0 < y) (hr : 2*a*d*e = x*(e*e) + y*(d*d))
    (hb : x = 1 → Balanced d) : False := by
  have hc := listed ha hd ho hn hg hx hy hr
  obtain ⟨_,rfl,_,hx',_⟩ := numeric ha hc hx hy hr
  exact (by decide : ¬6%2 = 1) (rank_one (hb hx'))

end KSSpine