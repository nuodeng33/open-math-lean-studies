import DyadicBit

namespace DyadicBit

def pulse (i t : ℕ) : F := if t = i then 1 else 0

def edge (w : ℕ → F) (i j : ℕ) (c : F) (n : ℕ) : F :=
  c + (w (n+i) + w (n+j))

theorem pulseValue {i d : ℕ} (h : i < d) (w : ℕ → F) (n : ℕ) :
    conv d w (pulse i) n = w (n+i) := by
  simp only [conv,pulse,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_range,ite_eq_left h]

theorem combined (d : ℕ) (w u v : ℕ → F) (n : ℕ) :
    conv d w (fun i => u i + v i) n = conv d w u n + conv d w v n := by
  simp only [conv,add_mul,Finset.sum_add_distrib]

theorem edgeUnique {k i j a b : ℕ} {w : ℕ → F} {c e : F}
    (hw : Opposite (2^k) w) (hij : i < j) (hj : j < 2^k)
    (hab : a < b) (hb : b < 2^k)
    (same : ∀ n, edge w i j c n = edge w a b e n) :
    i = a ∧ j = b ∧ c = e := by
  let u := fun t => pulse i t + pulse j t
  let v := fun t => pulse a t + pulse b t
  have hc : ∀ n, conv (2^k) w (fun t => u t + v t) n = c + e := by
    intro n
    rw [combined]
    unfold u v
    rw [combined,combined,pulseValue (hij.trans hj),pulseValue hj,
      pulseValue (hab.trans hb),pulseValue hb]
    have h := (vanish _ _).mpr (same n)
    unfold edge at h
    rw [add_add_add_comm] at h
    exact ((vanish _ _).mp h).symm
  have hz := independent k hw hc
  have ha := hz i (hij.trans hj)
  have hb' := hz j hj
  have hmem : i = a ∨ i = b := by
    by_contra! h
    simp [u,v,pulse,h.1,h.2,hij.ne] at ha
  have hmem' : j = a ∨ j = b := by
    by_contra! h
    simp [u,v,pulse,h.1,h.2,hij.ne'] at hb'
  have hi : i = a := by omega
  have hj' : j = b := by omega
  subst a b
  exact ⟨rfl,rfl,add_right_cancel (same 0)⟩

theorem singleUnique {k i j : ℕ} {w : ℕ → F} {c e : F}
    (hw : Opposite (2^k) w) (hi : i < 2^k) (hj : j < 2^k)
    (same : ∀ n, c + w (n+i) = e + w (n+j)) : i = j ∧ c = e := by
  have hc : ∀ n, conv (2^k) w (fun t => pulse i t + pulse j t) n = c + e := by
    intro n
    rw [combined,pulseValue hi,pulseValue hj]
    have h := (vanish _ _).mpr (same n)
    rw [add_add_add_comm] at h
    exact ((vanish _ _).mp h).symm
  have hi' := independent k hw hc i hi
  have he : i = j := by
    by_contra bad
    simp [pulse,bad] at hi'
  subst j
  exact ⟨rfl,add_right_cancel (same 0)⟩

theorem phase {d : ℕ} {w : ℕ → F} (h : Opposite d w) (i : ℕ) (hi : i < d+d) :
    ∃ j < d, ∃ c : F, (i = j ∧ c = 0 ∨ i = j+d ∧ c = 1) ∧
      ∀ n, w (n+i) = c + w (n+j) := by
  by_cases hl : i < d
  · exact ⟨i,hl,0,Or.inl ⟨rfl,rfl⟩,fun _ => (zero_add _).symm⟩
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  refine ⟨j,by omega,1,Or.inr ⟨rfl,rfl⟩,fun n => ?_⟩
  rw [← add_assoc,h _,neg]

theorem shiftUnique {k i j : ℕ} {w : ℕ → F}
    (hw : Opposite (2^k) w) (hi : i < 2^k+2^k) (hj : j < 2^k+2^k)
    (same : ∀ n, w (n+i) = w (n+j)) : i = j := by
  obtain ⟨i',hi',c,hc,eqi⟩ := phase hw i hi
  obtain ⟨j',hj',e,he,eqj⟩ := phase hw j hj
  obtain ⟨rfl,rfl⟩ := singleUnique hw hi' hj' (fun n =>
    (eqi n).symm.trans ((same n).trans (eqj n)))
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> first | rfl | contradiction

theorem period {d : ℕ} {w : ℕ → F} (hw : Opposite d w)
    (i j : ℕ) (c : F) (n : ℕ) : edge w i j c (n+d) = edge w i j c n := by
  unfold edge
  rw [add_right_comm n d i,add_right_comm n d j,hw _,hw _,neg,neg,
    add_add_add_comm,double,zero_add]

theorem nonperiod {k i j : ℕ} {w : ℕ → F} (hw : Opposite (2^(k+1)) w)
    (hij : i < j) (hj : j < 2^(k+1)) (c : F) :
    ¬∀ n, edge w i j c (n + 2^k) = edge w i j c n := by
  intro p
  rw [pow_succ,Nat.mul_two] at hw hj
  have q : ∀ n, diff (2^k) w (n+i) = diff (2^k) w (n+j) := by
    intro n
    have e := p n
    unfold edge at e
    have h := (vanish _ _).mpr (add_left_cancel e).symm
    rw [add_add_add_comm,add_right_comm n (2^k) i,add_right_comm n (2^k) j] at h
    exact (vanish _ _).mp h
  exact hij.ne (shiftUnique (shorter hw) (hij.trans hj) hj q)

end DyadicBit
