import CurveScanFinite

/-! Equality modulo three is tested on a finite alphabet. -/
namespace CurveScan
variable {I G : Type*} [Group G] [DistribMulAction G (I → ℤ)]

def reduceVec (v : I → ℤ) : I → Fin 3 := fun i => ⟨(v i % 3).toNat, by omega⟩

def reprVec (w : I → Fin 3) : I → ℤ := fun i => ((w i).val : ℤ)

theorem decomposition (v : I → ℤ) :
    v = reprVec (reduceVec v) + (3:ℕ) • (fun i => v i / 3) := by
  funext i
  simp only [reprVec, reduceVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  omega

def state (g : G) : (I → Fin 3) → (I → Fin 3) :=
  fun d => reduceVec (g • reprVec d)

theorem same_state {g h : G} (he : state (I:=I) g = state h) (v : I → ℤ) :
    ∃ w : I → ℤ, g • v - h • v = (3:ℕ) • w := by
  let x := reprVec (reduceVec v)
  let y := fun i => v i / 3
  have hr : reduceVec (g • x) = reduceVec (h • x) := congrFun he _
  have hg : g • v = g • x + (3:ℕ) • (g • y) := by
    exact (congrArg (g • ·) (decomposition v)).trans (by rw [smul_add, smul_comm])
  have hh : h • v = h • x + (3:ℕ) • (h • y) := by
    exact (congrArg (h • ·) (decomposition v)).trans (by rw [smul_add, smul_comm])
  refine ⟨(fun i => (g • x) i / 3) - (fun i => (h • x) i / 3) +
          (g • y - h • y), ?_⟩
  rw [hg, hh]
  have eg := decomposition (g • x)
  rw [hr] at eg
  have eh := decomposition (h • x)
  funext i
  have e1 := congrFun eg i
  have e2 := congrFun eh i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at e1 e2 ⊢
  omega

theorem congruent_pair {g h : G} (he : state (I:=I) g = state h) :
    congruent (linear (I:=I) (h⁻¹*g)) := by
  intro v
  obtain ⟨w,hw⟩ := same_state he v
  refine ⟨h⁻¹ • w,?_⟩
  have e := congrArg (linear (I:=I) h⁻¹) hw
  rw [map_sub, map_nsmul] at e
  change h⁻¹ • (g • v) - h⁻¹ • (h • v) = _ at e
  rw [inv_smul_smul, ← mul_smul] at e
  exact e

theorem state_mul (g h : G) (v : I → Fin 3) :
    state (g*h) v = state g (state h v) := by
  let y := h • reprVec v
  have ht := congrArg (linear (I:=I) g) (decomposition y)
  rw [map_add,map_nsmul] at ht
  change g • y = g • reprVec (reduceVec y) + (3:ℕ) • (g • (fun i => y i / 3)) at ht
  change reduceVec ((g*h) • reprVec v) = _
  rw [mul_smul]
  change reduceVec (g • y) = reduceVec (g • reprVec (reduceVec y))
  rw [ht]
  funext i
  apply Fin.ext
  simp only [reduceVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  omega

variable [Finite I]

theorem level_test (x : I → ℤ) :
    (MulAction.orbit G x).Finite ↔
      ∀ g h : G, state (I:=I) g = state h → g • x = h • x := by
  classical
  constructor
  · intro hf g h he
    have hv := finite_fixes x hf _ (congruent_pair he)
    rw [mul_smul] at hv
    exact (inv_smul_eq_iff.mp hv)
  · intro ht
    let s : G → (I → Fin 3) → (I → Fin 3) := state
    let rep : Set.range s → G := fun t => t.property.choose
    let act : Set.range s → (I → ℤ) := fun t => rep t • x
    apply (Set.finite_range act).subset
    rintro _ ⟨g,rfl⟩
    let t : Set.range s := ⟨s g,⟨g,rfl⟩⟩
    exact ⟨t,ht (rep t) g t.property.choose_spec⟩

end CurveScan
