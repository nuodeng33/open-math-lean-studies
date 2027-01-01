import PencilWitness
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace KSPencil

abbrev Index := ℤ × ℤ × ℤ
abbrev Forms := Index →₀ ℚ

noncomputable def mon (i l m : ℤ) : Forms := Finsupp.single (i,l,m) 1

inductive Gen (b c a : ℚ) : Forms → Prop
| simplex (i l m : ℤ) : Gen b c a
    (mon (i+1) l m + mon i (l+1) m + mon i l (m+1) - mon i l m)
| derivX (i l m : ℤ) : Gen b c a
    ((b+(i:ℚ)) • mon i l (m+1) - (a+(m:ℚ)) • mon (i+1) l m)
| derivY (i l m : ℤ) : Gen b c a
    ((c+(l:ℚ)) • mon i l (m+1) - (a+(m:ℚ)) • mon i (l+1) m)

noncomputable def readForm (b c a : ℚ) : Forms →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun (i,l,m) => test b c a i l m)

theorem readMon (b c a : ℚ) (i l m : ℤ) :
    readForm b c a (mon i l m) = test b c a i l m := by
  simp [readForm, mon]

theorem vanishing (j : ℤ) :
    Submodule.span ℚ {v | Gen (beta j) (gamma j) (-7/2) v} ≤
        LinearMap.ker (readForm (beta j) (gamma j) (-7/2)) := by
  obtain ⟨_,hs,hx,hy,_,_⟩ := probe j
  refine Submodule.span_le.mpr ?_
  intro v hv
  apply LinearMap.mem_ker.mpr
  cases hv with
  | simplex i l m =>
    simp only [map_sub,map_add,readMon]
    exact sub_eq_zero.mpr (hs i l m)
  | derivX i l m =>
    simp only [map_sub,map_smul,readMon,smul_eq_mul]
    exact sub_eq_zero.mpr (hx i l m)
  | derivY i l m =>
    simp only [map_sub,map_smul,readMon,smul_eq_mul]
    exact sub_eq_zero.mpr (hy i l m)

theorem survives (j : ℤ) :
    mon 0 0 0 ∉ Submodule.span ℚ {v | Gen (beta j) (gamma j) (-7/2) v} := by
  intro h
  have hh := LinearMap.mem_ker.mp (vanishing j h)
  rw [readMon,normalized] at hh
  exact one_ne_zero hh

end KSPencil