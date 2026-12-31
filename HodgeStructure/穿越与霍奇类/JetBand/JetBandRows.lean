import JetBandColumn

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}

/-- The geometric input is vertical exactness for positive powers,
except in the column carrying top cohomology on the divisor. -/
structure Rows (D : Step F G) (E : Step G H) : Prop where
  sq : ∀ x, diff E (diff D x) = 0
  vertical : ∀ i a b, 0 < a → a < b → i ≠ 1 →
    ∀ z, z ∈ G.val i a → E.v i z ∈ H.val i b →
    ∃ u, u ∈ F.val i a ∧ z - D.v i u ∈ G.val i b

variable {D : Step F G} {E : Step G H} {a b : ℕ → ℕ} {N : ℕ}

def Until (G : Layers B) (b : ℕ → ℕ) (z : ℕ → B) (i : ℕ) : Prop :=
  ∀ j, j < i → z j ∈ G.val j (b j)

theorem lead_mem (E : Step G H) (hb : Descends b) {z : ℕ → B}
    (hz : diff E z ∈ band H b) {i : ℕ} (h : Until G b z i) :
    E.v i (z i) ∈ H.val i (b i) := by
  cases i with
  | zero => exact hz 0
  | succ j =>
    have hs := hz (j+1)
    rw [diff_succ] at hs
    have hv := H.anti _ _ _ (hb j) (E.across j _ _ (h j (by omega)))
    simpa only [add_sub_cancel_right] using (H.val _ _).sub_mem hs hv

theorem fix_next (R : Rows D E) (hb : Descends b) (S : Gap a b N)
    {z : ℕ → B} (hz : z ∈ band G a) (he : diff E z ∈ band H b)
    {i : ℕ} (h : Until G b z i) :
    ∃ w ∈ band F a, Until G b (z - diff D w) (i+1) := by
  have hu : ∃ u ∈ F.val i (a i), z i - D.v i u ∈ G.val i (b i) := by
    rcases (S.le i).eq_or_lt with heq | lt
    · refine ⟨0,(F.val i _).zero_mem,?_⟩
      simpa only [map_zero,sub_zero,← heq] using hz i
    · obtain ⟨pos,ne,_⟩ := S.columns i lt
      exact R.vertical i _ _ pos lt ne _ (hz i) (lead_mem E hb he h)
  obtain ⟨u,h1,h2⟩ := hu
  refine ⟨unitCol i u, unit_mem h1, ?_⟩
  intro j hj
  rw [Pi.sub_apply]
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
  · rw [diff_at]
    exact h2
  · rw [diff_before D lt,sub_zero]
    exact h j lt

theorem reach (R : Rows D E) (ha : Descends a) (hb : Descends b)
    (S : Gap a b N) {x : ℕ → B} (hx : x ∈ band G a) (he : diff E x ∈ band H b)
    (i : ℕ) : ∃ u ∈ band F a, Until G b (x - diff D u) i := by
  induction i with
  | zero => exact ⟨0,(band F a).zero_mem,fun _ h => by omega⟩
  | succ j ih =>
    obtain ⟨u,hu,hh⟩ := ih
    have hz := (band G a).sub_mem hx (diff_mem D ha hu)
    have hq : diff E (x - diff D u) ∈ band H b := by
      rw [map_sub,R.sq,sub_zero]
      exact he
    obtain ⟨v,hv,hh'⟩ := fix_next R hb S hz hq hh
    refine ⟨u+v,(band F a).add_mem hu hv,?_⟩
    rw [map_add,← sub_sub]
    exact hh'

theorem row_exact (R : Rows D E) (ha : Descends a) (hb : Descends b)
    (S : Gap a b N) {x : ℕ → B} (hx : x ∈ band G a) (he : diff E x ∈ band H b) :
    ∃ u ∈ band F a, x - diff D u ∈ band G b := by
  obtain ⟨u,hu,hh⟩ := reach R ha hb S hx he N
  refine ⟨u,hu,?_⟩
  intro i
  by_cases hi : i < N
  · exact hh i hi
  have heq : b i = a i := by
    rcases (S.le i).eq_or_lt with h | lt
    · exact h.symm
    · exact (hi (S.columns _ lt).2.2).elim
  rw [heq]
  exact (band G a).sub_mem hx (diff_mem D ha hu) i

end JetBand
