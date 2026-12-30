import KSFinalSDimension

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


/-- Scalar rational linear queries. A continuation is an arbitrary
    function of the last scalar answer. Leaves may terminate early. -/
inductive Tree : ℕ → Type where
  | out {n : ℕ} (b : Prop) : Tree n
  | ask {n : ℕ} (a : Actual.O →ₗ[ℚ] ℚ) (next : ℚ → Tree n) : Tree (n+1)

def Tree.verdict : {n : ℕ} → Tree n → Actual.O → Prop
  | _, .out b, _ => b
  | _, .ask a next, x => (next (a x)).verdict x

def prepend {n : ℕ} (u : Actual.O →ₗ[ℚ] ℚ) (v : Actual.O →ₗ[ℚ] (Fin n → ℚ)) :
    Actual.O →ₗ[ℚ] (Fin (n+1) → ℚ) where
  toFun x := Fin.cons (u x) (v x)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    simp
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    simp

theorem silent {n : ℕ} (T : Tree n) :
    ∃ L : Actual.O →ₗ[ℚ] (Fin n → ℚ), ∀ M, L M=0 → (T.verdict M ↔ T.verdict 0) := by
  induction T with
  | out b => exact ⟨0,fun _ _ => Iff.rfl⟩
  | @ask n a next ih =>
    obtain ⟨L,hL⟩ := ih 0
    refine ⟨prepend a L,?_⟩
    intro M h
    have ha : a M=0 := by
      have he := congrFun h 0
      simpa [prepend] using he
    have hl : L M=0 := by
      funext k
      have he := congrFun h k.succ
      simpa [prepend] using he
    rw [Tree.verdict,Tree.verdict,ha,map_zero]
    exact hL M hl

theorem scan {n : ℕ} (a : Fin n → Actual.O →ₗ[ℚ] ℚ) :
    ∃ T : Tree n, ∀ M, T.verdict M ↔ ∃ i, a i M≠0 := by
  induction n with
  | zero =>
    refine ⟨.out False,?_⟩
    intro M
    simp [Tree.verdict]
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih (fun i => a i.succ)
    refine ⟨.ask (a 0) (fun v => if v=0 then T else .out True),?_⟩
    intro M
    rw [Tree.verdict]
    by_cases h : a 0 M=0
    · rw [ite_eq_left h,hT]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨i.succ,hi⟩
      rintro ⟨i,hi⟩
      revert hi
      refine Fin.cases ?_ (fun k hk => ⟨k,hk⟩) i
      exact fun hn => (hn h).elim
    rw [ite_eq_right h]
    exact ⟨fun _ => ⟨0,h⟩,fun _ => True.intro⟩

theorem probe_linear {n : ℕ} (L : Actual.O →ₗ[ℚ] (Fin n → ℚ)) :
    ∃ T : Tree n, ∀ M, T.verdict M ↔ L M≠0 := by
  let a := fun i => (LinearMap.proj i).comp L
  obtain ⟨T,hT⟩ := scan a
  refine ⟨T,?_⟩
  intro M
  rw [hT]
  constructor
  · rintro ⟨i,h⟩ he
    exact h (congrFun he i)
  intro he
  by_contra! h
  exact he (funext h)

end Signal
end
end KSFinal
