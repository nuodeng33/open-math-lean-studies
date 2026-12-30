import FourWidth.Upper
import Mathlib.Algebra.Group.Units.Basic

namespace FourWidth

variable {I D K : Type*} [CommRing D] [CommRing K] {p : D}

def Parts (q : D) : Prop := ∀ x : D, x = 0 ∨ ∃ n : ℕ, ∃ u : Dˣ, x = q^n * u

def HasRatio (ρ : D →+* K) (y x : D) : Prop := ∃ u, ρ u = 0 ∧ y = u*x

theorem angle_data (ρ : D →+* K) (hp : Parts p) {c : ℕ} (hc : 0 < c)
    (hr : ρ (p^c) = 0) (x : I → D) :
    ∃ col : I → Option (Fin c × K), ∃ v : I → ℕ, ∀ i j, col i = col j →
       (v i < v j → HasRatio ρ (x j) (x i)) ∧
       (v i = v j → HasRatio ρ (x j - x i) (x i)) := by
  classical
  have h (i : I) : ∃ n : ℕ, ∃ u : Dˣ, x i ≠ 0 → x i = p^n * u := by
    rcases hp (x i) with he|⟨a,b,e⟩
    · exact ⟨0,1,fun hne => (hne he).elim⟩
    exact ⟨a,b,fun _ => e⟩
  choose n u hn using h
  let col : I → Option (Fin c × K) := fun i =>
    if x i = 0 then none else some (⟨n i % c,Nat.mod_lt _ hc⟩,ρ (u i))
  let v : I → ℕ := fun i => n i / c
  have form (i) (hi : x i ≠ 0) : x i = p^(n i % c) * (p^c)^(v i) * u i := by
    rw [hn i hi,← pow_mul,← pow_add,show n i % c + c * v i = n i from Nat.mod_add_div _ _]
  refine ⟨col,v,?_⟩
  intro i j hcol
  by_cases hi : x i = 0
  · have hj : x j = 0 := by
      by_contra hh
      simp [col, hi, hh] at hcol
    rw [hi,hj,sub_zero]
    have h0 : HasRatio ρ 0 0 := ⟨0,map_zero _, by simp⟩
    exact ⟨fun _ => h0,fun _ => h0⟩
  have hj : x j ≠ 0 := by
    intro he
    simp [col, hi, he] at hcol
  simp only [col,ite_eq_right hi,ite_eq_right hj,Option.some.injEq,Prod.mk.injEq,
    Fin.mk.injEq] at hcol
  have hu : (↑((u i)⁻¹) : D) * u i = 1 := Units.inv_mul (u i)
  constructor
  · intro hv
    refine ⟨(p^c)^(v j - v i) * u j * ↑((u i)⁻¹), ?_, ?_⟩
    · simp only [map_mul,map_pow,hr,zero_pow (Nat.sub_ne_zero_of_lt hv),zero_mul]
    rw [form _ hi,form _ hj, hcol.1]
    calc
      _ = p^(n j % c) * ((p^c)^(v j - v i) * (p^c)^(v i)) * u j *
            (↑((u i)⁻¹) * (u i : D)) := by
             rw [hu,mul_one,← pow_add,Nat.sub_add_cancel hv.le]
      _ = _ := by ring
  intro hv
  refine ⟨((u j : D) - u i) * ↑((u i)⁻¹), ?_, ?_⟩
  · rw [map_mul,map_sub,hcol.2,sub_self,zero_mul]
  rw [form _ hi,form _ hj,hcol.1,hv]
  calc
    _ = p^(n j % c) * (p^c)^(v j) * ((u j : D) - u i) *
          (↑((u i)⁻¹) * (u i : D)) := by rw [hu]; ring
    _ = _ := by ring

end FourWidth
