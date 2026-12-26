import JetWords.Sound
import JetWords.Engine

namespace JetWords
noncomputable section
variable {m : Layout}

def linearJet (c : ℤ) (a : X m → ℤ) : Jet m := ⟨c,a,fun _ => 0⟩
def inputJet (i : Fin m.k) (c : ℤ) (a : X m → ℤ) : Jet m :=
  shifted (linearJet c a) i (↑m.n + 1)

theorem linear_before (c : ℤ) (a : X m → ℤ) (p : ℕ) :
    (linearJet (m:=m) c a).Before p := fun _ _ => rfl

theorem input_before (i : Fin m.k) (c : ℤ) (a : X m → ℤ) :
    (inputJet (m:=m) i c a).Before (i.val+1) :=
  shifted_support _ i _ (linear_before c a _)

theorem linear_value (c : ℤ) (a : X m → ℤ) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    (linearJet c a).value v u = c + dot a v := by
  simp [linearJet,Jet.value,dot]

theorem encode_inputJet (i : Fin m.k) (c : ℤ) (a : X m → ℤ) :
    (inputJet (m:=m) i c a).encode =
      initial m i.val c (word places Fin.val a) (word places (wideIndex m) a) (mass a) := by
  have hq : mass (noise (m:=m) i (↑m.n+1)) = ↑m.n+1 := by
    unfold mass
    rw [Finset.sum_eq_single (Sum.inr i)]
    · rw [noise, ite_eq_left rfl, abs_of_nonneg (by positivity)]
    · intro j _ hj
      simp [noise, hj]
    · simp
  have hz : word places (slot m) (noise (m:=m) i (↑m.n+1)) =
      (↑m.n+1) * singleton (m.n*m.n+i.val) := by
    unfold noise
    rw [single_eq,slot_tail]
  dsimp only [inputJet, shifted, Jet.encode, linearJet,initial]
  simp only [zero_add,hz,hq]

private theorem sum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset f (List.nodup_range : (List.range n).Nodup),
    List.toFinset_range,← Fin.sum_univ_eq_sum_range]

def Input.linear (x : Input) (m : Layout) (i : X m) : ℤ := x.atIndex i.val

theorem input_pack (x : Input) (i : Fin m.k) :
    x.pack m i.val = (inputJet i x.center (x.linear m)).encode := by
  rw [encode_inputJet]
  simp [Input.pack,sum_range,word,Input.linear,singleton,Nat.shiftLeft_eq,
    wideIndex,mass]

theorem const_pack (i : Fin m.k) (c : ℤ) :
    initial m i.val c 0 0 0 = (inputJet (m:=m) i c (fun _ => 0)).encode := by
  rw [encode_inputJet]
  simp [word,mass]

def Within (z : Input) (v : X m → ℝ) (value : ℝ) : Prop :=
  |(scale:ℝ)*value - (z.center + dot (z.linear m) v)| ≤ (m.n:ℝ)+1

theorem input_sound (z : Input) (i : Fin m.k) {u : Fin m.k → ℝ}
    (hu : UnitBox u) {v : X m → ℝ} {a : ℝ} (h : Within z v a) :
    ∃ u' : Fin m.k → ℝ, UnitBox u' ∧ Extends i.val u u' ∧
      (inputJet i z.center (z.linear m)).value v u' = scale*a := by
  have hx := linear_before z.center (z.linear m) i.val
  apply extend _ _ _ hx v hu
  rw [linear_value,Int.cast_add,Int.cast_natCast,Int.cast_one]
  exact h

theorem const_sound (i : Fin m.k) {u : Fin m.k → ℝ} (hu : UnitBox u)
    (v : X m → ℝ) (a b : ℤ) (hb : 0 < b) :
    ∃ u' : Fin m.k → ℝ, UnitBox u' ∧ Extends i.val u u' ∧
      (inputJet i (a*scale/b) (fun _ => 0)).value v u' = scale*((a:ℝ)/b) := by
  refine extend _ i _ (linear_before (m:=m) _ _ _) v hu _ ?_
  have he := floor_err (a*scale) b hb
  rw [Int.cast_mul,mul_comm,mul_div_assoc] at he
  rw [linear_value,Int.cast_add,Int.cast_natCast,Int.cast_one]
  simp only [dot,Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
  exact he.trans (by simp)

#print axioms input_sound
#print axioms const_sound
end
end JetWords
