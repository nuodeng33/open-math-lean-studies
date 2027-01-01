import SeamTraceMatrix

namespace SeamTrace
variable {R : Type*} [Ring R] (T N : R)

def successor (B C : R) : Prop := T*C = N*B ∧ C*T = B*N
def viable : ℕ → R → Prop
  | 0,_ => True
  | i+1,B => ∃ C, viable i C ∧ successor T N B C

theorem descent (i : ℕ) (B : R) :
    viable T N (i+1) B → viable T N i B := by
  induction i generalizing B with
  | zero => intro; trivial
  | succ i ih =>
    rintro ⟨C,hC,h⟩
    exact ⟨C,ih C hC,h⟩

theorem tail_forever (s : ℕ → R) (h : ∀ j, successor T N (s j) (s (j+1))) (i j : ℕ) :
    viable T N i (s j) := by
  induction i generalizing j with
  | zero => trivial
  | succ i ih => exact ⟨s (j+1),ih (j+1),h j⟩

theorem solve {i : ℕ} (stable : ∀ B, viable T N i B → viable T N (i+1) B)
    (B : R) :
    viable T N i B ↔ ∃ s : ℕ → R, s 0 = B ∧ ∀ j, successor T N (s j) (s (j+1)) := by
  constructor
  · intro hv
    let W := {x : R // viable T N i x}
    have ex (x : W) : ∃ y : W, successor T N x.1 y.1 := by
      obtain ⟨y,hy,h⟩ := stable x.1 x.2
      exact ⟨⟨y,hy⟩,h⟩
    let S (x : W) := Classical.choose (ex x)
    let s : ℕ → W := Nat.rec ⟨B,hv⟩ fun _ x => S x
    exact ⟨fun j => (s j).1,rfl,fun j => Classical.choose_spec (ex (s j))⟩
  · rintro ⟨s,rfl,hs⟩
    exact tail_forever T N s hs i 0

theorem correction {a : ℕ} (h : 2 ≤ a) (comm : Commute T N) {J : R}
    (hJ : successor T N (T^(a-1)) J) :
    T*(J-T^(a-2)*N)=0 ∧ (J-T^(a-2)*N)*T=0 := by
  rw [mul_sub, sub_mul, hJ.1, hJ.2, ← mul_assoc T, ← pow_succ',
      mul_assoc, ← comm.eq, ← mul_assoc, ← pow_succ,
      show a-2+1 = a-1 by omega, (comm.pow_left (a-1)).eq]
  simp

end SeamTrace
