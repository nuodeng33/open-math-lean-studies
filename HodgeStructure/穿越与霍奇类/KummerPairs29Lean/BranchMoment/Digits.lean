namespace BranchMoment

def read (q : Int) : List Int → Int
  | [] => 0
  | a :: ds => a + q * read q ds

def short (ds : List Int) : Prop :=
  ∀ a ∈ ds, -1 ≤ a ∧ a ≤ 1

theorem bounded (q : Int) (hq : 2 ≤ q) (ds : List Int) (h : short ds) :
    (q-1)*read q ds ≤ q^ds.length-1 ∧
    -(q^ds.length-1) ≤ (q-1)*read q ds := by
  induction ds with
  | nil => simp [read]
  | cons a ds ih =>
    have hd : short ds := fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨hu,hl⟩ := ih hd
    obtain ⟨ha,hb⟩ := h a (by simp)
    have U := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ q by omega)
    have L := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ q by omega)
    have A := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ q-1 by omega)
    have B := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ q-1 by omega)
    rw [read, List.length_cons, Int.pow_succ]
    grind

theorem leading (q : Int) (hq : 2 ≤ q) (ds : List Int)
    (h : short ds) (hz : read q ds = 0) : ∀ a ∈ ds, a = 0 := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have hd : short ds := fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨ha,hb⟩ := h a (by simp)
    rw [read] at hz
    have w : read q ds = 0 := by
      by_cases hneg : read q ds < 0
      · have t := Int.mul_le_mul_of_nonneg_left
            (show read q ds ≤ -1 by omega) (show 0 ≤ q by omega)
        grind
      by_cases hpos : 0 < read q ds
      · have t := Int.mul_le_mul_of_nonneg_left
            (show 1 ≤ read q ds by omega) (show 0 ≤ q by omega)
        grind
      omega
    intro b hb'
    cases List.mem_cons.mp hb' with
    | inl H => grind
    | inr H => exact ih hd w b H

theorem far (k U S z M : Int) (hk : 2 ≤ k) (hu : 0 < U)
    (hM : (2*k+1)*U = M) (hS : S = k*U+z*M) :
    ¬ (3*S ≤ M ∧ -M ≤ 3*S) := by
  have hk' := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ U by omega)
  have hm : 0 < M := by grind
  intro h
  by_cases hz : 0 ≤ z
  · have w := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ M by omega)
    grind
  · have w := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ M by omega)
    grind

theorem gap (q k U z : Int) (hq : 4 ≤ q) (hk : 2 ≤ k) (hu : 0 < U)
    (ds : List Int) (h : short ds)
    (hM : (2*k+1)*U = q^ds.length-1)
    (hS : read q ds = k*U+z*(q^ds.length-1)) : False := by
  obtain ⟨u,l⟩ := bounded q (by omega) ds h
  apply far k U (read q ds) z (q^ds.length-1) hk hu hM hS
  by_cases w : 0 ≤ read q ds
  · have t := Int.mul_le_mul_of_nonneg_left (show 3 ≤ q-1 by omega) w
    grind
  · have t := Int.mul_le_mul_of_nonpos_left (show read q ds ≤ 0 by omega)
          (show 3 ≤ q-1 by omega)
    grind

theorem active_digit (q : Int) (hq : 3 ≤ q) (ds : List Int) (h : short ds)
    (active : ∃ a ∈ ds, a ≠ 0) (z : Int) (hz : read q ds = z*(q^ds.length-1)) :
    False := by
  obtain ⟨u,l⟩ := bounded q (by omega) ds h
  have hp : 0 < q^ds.length-1 := by
    apply Classical.byContradiction
    intro bad
    have h0 : read q ds = 0 := by
      have k : (q-1)*read q ds = 0 := by omega
      grind
    obtain ⟨a,ha,hne⟩ := active
    exact hne (leading q (by omega) ds h h0 a ha)
  by_cases zh : z = 0
  · have h0 : read q ds = 0 := by grind
    obtain ⟨a,ha,hne⟩ := active
    exact hne (leading q (by omega) ds h h0 a ha)
  by_cases hpz : 0 < z
  · have w := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega)
        (show 0 ≤ q^ds.length-1 by omega)
    have hh : 0 ≤ read q ds := by grind
    have y := Int.mul_le_mul_of_nonneg_left (show 2 ≤ q-1 by omega) hh
    grind
  · have w := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega)
        (show 0 ≤ q^ds.length-1 by omega)
    have hh : read q ds ≤ 0 := by grind
    have y := Int.mul_le_mul_of_nonpos_left hh (show 2 ≤ q-1 by omega)
    grind

theorem all_embeddings (q k U : Int) (n : Nat) (block : List Int → Prop)
    (hk : 2 ≤ k) (hu : 0 < U) (den : (2*k+1)*U = q^n-1)
    (active : ∃ ds, block ds ∧ ds.length=n ∧ short ds ∧ ∃ a ∈ ds, a ≠ 0)
    (orbit :
      (∀ ds, block ds → ds.length=n → short ds → ∃ z, read q ds = z*(q^n-1))
      ∨ (∀ j : Int, 1 ≤ j → j ≤ 2*k →
        ∃ ds, ds.length=n ∧ short ds ∧ ∃ z, read q ds = j*U+z*(q^n-1))) :
    q ≤ 3 := by
  apply Classical.byContradiction
  intro bad
  cases orbit with
  | inl h =>
    obtain ⟨ds,hb,hn,hs,ha⟩ := active
    obtain ⟨z,hz⟩ := h ds hb hn hs
    subst n
    exact active_digit q (by omega) ds hs ha z hz
  | inr h =>
    obtain ⟨ds,hn,hs,z,hz⟩ := h k (by omega) (by omega)
    subst n
    exact gap q k U z (by omega) hk hu ds hs den hz

end BranchMoment
