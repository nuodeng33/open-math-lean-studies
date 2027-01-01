import HpScale

namespace HiggsPower

def Whole (e n d : ℕ) : Prop := ∀ j < d, Nat.Coprime j d → Visible e (n*j)

theorem orbit (e n d : ℕ) (he : 0 < e) (hn : 0 < n) (h : n*d=12*e) :
    Whole e n d ↔ d ∈ sizes := by
  have hd : 0 < d := by by_contra z; rw [show d=0 by omega, Nat.mul_zero] at h; omega
  rw [all]
  constructor
  · intro w
    refine ⟨hd,?_⟩
    rintro ⟨j,u,v,g⟩
    have hj : j<d := by omega
    exact ((see _ _ _ _ he hn h hj).mp (w j hj g)).1 ⟨u,v⟩
  · rintro ⟨_, z⟩ j hj g
    rw [see _ _ _ _ he hn h hj]
    constructor
    · exact fun e => z ⟨j,e.1,e.2,g⟩
    · have g' : Nat.Coprime (d-j) d := by
        rw [← Nat.coprime_sub_self_right (show d-j ≤ d by omega)]
        rw [Nat.sub_sub_self (Nat.le_of_lt hj)]
        rw [Nat.coprime_comm,Nat.coprime_sub_self_right hj.le]
        exact g
      exact fun e => z ⟨d-j,e.1,e.2,g'⟩

end HiggsPower
