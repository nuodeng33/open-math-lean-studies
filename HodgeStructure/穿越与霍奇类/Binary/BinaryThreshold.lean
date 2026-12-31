import BinaryAssemble

namespace Binary
variable {I : Type} [Fintype I] {q B : ℕ} {u v : I → ℕ}

theorem one_at_most (u : I → ℕ) (i : I) : u i ≤ ∑ k, u k :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem small_valid (h : valid q u v)
    (hs : (∑ i, u i) + (∑ i, v i) < 2 * q) : u = v := by
  funext i
  have ht := h.2
  have hu := one_at_most u i
  have hv := one_at_most v i
  have e : u i % q = v i % q := h.1 i
  rwa [Nat.mod_eq_of_lt (show u i < q by omega),
    Nat.mod_eq_of_lt (show v i < q by omega)] at e

theorem small_joined (h : joined q B u v) (hb : B < 2 * q) : u = v := by
  obtain ⟨J,inst,x,y,h1,h2,h3,h4⟩ := h
  funext i
  rw [← h3,← h4]
  exact Finset.sum_congr rfl fun j _ => congrFun
    (small_valid (h1 j) (lt_of_le_of_lt (h2 j) hb)) i

theorem tiny_left (h : joined q B u v) (hb : B < 2) : u = 0 := by
  obtain ⟨J,inst,x,y,h1,h2,h3,_⟩ := h
  funext i
  rw [← h3,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h4 := (h1 j).2
  have hs := h2 j
  have hu := one_at_most (x j) i
  omega

theorem empty (q B : ℕ) : joined q B (0 : I → ℕ) 0 := by
  refine ⟨Empty,inferInstance,0,0,fun j => isEmptyElim j,fun j => isEmptyElim j,?_,?_⟩ <;> simp

theorem exact_budget (hq : 0 < q) :
    joined q B u v ↔ valid q u v ∧ (u = v ∨ 2*q ≤ B) ∧ (u = 0 ∨ 2 ≤ B) := by
  constructor
  · intro h
    refine ⟨joined_valid h,or_iff_not_imp_right.mpr ?_,or_iff_not_imp_right.mpr ?_⟩
    · exact fun hb => small_joined h (lt_of_not_ge hb)
    · exact fun hb => tiny_left h (lt_of_not_ge hb)
  · rintro ⟨h,hu,hb⟩
    rcases hu with rfl | hu
    · rcases hb with rfl | hb
      · exact empty q B
      · exact paired _ hb
    · exact assemble hq h hu

theorem test_distinct [DecidableEq I] (hq : 0 < q) (i j : I) (hij : i ≠ j) :
    joined q B (packet q i) (packet q j) ↔ 2*q ≤ B := by
  have ne : packet q i ≠ packet q j := by
    intro he
    have h := congrFun he j
    simp [packet,hij] at h
    omega
  exact ⟨fun h => ((exact_budget hq).mp h).2.1.resolve_left ne,
    fun hb => assemble hq (packet_valid ..) hb⟩

end Binary
