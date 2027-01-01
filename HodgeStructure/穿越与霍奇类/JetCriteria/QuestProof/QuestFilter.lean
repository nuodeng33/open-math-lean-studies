import QuestCases

namespace Quest

theorem repeatJ (f t : Nat) : J f (t%114) = J f t := by
  unfold J
  rw [show 16*(t%114)%19 = 16*t%19 by omega,show 2*(t%114)%3 = 2*t%3 by omega,
      show t%114%2 = t%2 by omega]

theorem scaleLimit (f n : Nat) (hf : Fine f n) {q : Nat}
    (t : Nat) : scaled q f t ≤ 8192 := by
  have h := hf.1 (t%114) (by omega)
  have k := hf.1 ((23*t)%114) (by omega)
  rw [repeatJ] at h k
  unfold scaled
  split <;> omega

theorem members {t : Label} (hit : t ∈ tickets) (q : Nat)
    (hq : q=2 ∨ q=5) :
    (∀ x, x < 114 → J t.row x = 4096 → x ∈ t.lo) ∧
      ∀ x, x < 114*q → x%q ≠ 0 → scaled q t.row x = 8192 → x ∈ t.big q := by
  have h := boundRows
  rw [List.all_eq_true] at h
  specialize h t hit
  unfold bounded at h
  rw [Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  rw [List.all_eq_true] at b
  have b' := b q (by simpa using hq)
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    List.contains_iff_mem] at a b'
  constructor
  · intro x hx hu
    exact (a x hx).resolve_left (fun h => h hu)
  intro x hx hu hv
  exact (b' x hx).resolve_left (fun h => h.elim hu fun j => j hv)

theorem collapse {t : Label} (hit : t ∈ tickets)
    {q x y z a b : Nat} (hq : q=2 ∨ q=5) (hxy : x ≤ y) (hyz : y ≤ z) (hab : a ≤ b)
    (hx : x ∈ t.lo) (hy : y ∈ t.lo) (hz : z ∈ t.lo)
    (ha : a ∈ t.big q) (hb : b ∈ t.big q)
    (hs : (q*(x+y+z)+a+b)%(114*q) = 0)
    (hp : 4*(t.need - J probe x - J probe y - J probe z) =
      scaled q probe a + scaled q probe b) :
    ∃ s, violates (114*q) (q*x) (q*y) (q*z) a b s = true := by
  have h := noJoint
  rw [List.all_eq_true] at h
  specialize h t hit
  rw [List.all_eq_true] at h
  specialize h q (by simpa using hq)
  simp only [rejects,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have g := (h x hx y hy).resolve_left (by omega)
  have k := (g z hz).resolve_left (by omega)
  have r := (k a ha b hb).resolve_left (by omega)
  simp only [miss,hs,hp,bne_self_eq_false,Bool.false_or,bad,List.any_eq_true] at r
  obtain ⟨s,_,hh⟩ := r
  exact ⟨s,hh⟩

end Quest
