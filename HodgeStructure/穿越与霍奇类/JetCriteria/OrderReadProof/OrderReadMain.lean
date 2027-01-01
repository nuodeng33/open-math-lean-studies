import OrderReadBlocks
import OrderReadTrace

noncomputable section
namespace OrderRead

open Module

variable {R W V T : Type*}
    [AddCommGroup R] [Module ℚ R] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup T] [Module ℚ T]
    [FiniteDimensional ℚ R] [FiniteDimensional ℚ V]
    {a b : R →ₗ[ℚ] W}
    {s : T →ₗ[ℚ] V} {lift : R →ₗ[ℚ] T} {p : V →ₗ[ℚ] W}

theorem price (r : Rows a b) (h : Witness a b s lift p)
    (B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    let k := finrank ℚ a.range
    let l := finrank ℚ (fixed a b).range
    (k + l = finrank ℚ R) ∧
      k + l ≤ finrank ℚ V ∧
      l ≤ k ∧
      (k - l) % 2 = 0 ∧
      2 * ((k + 1) / 2) ≤ finrank ℚ V ∧
      ((∀ x y, B (a x) (a y) = B (b x) (b y)) →
        ∀ u ∈ (fixed a b).range, ∀ v ∈ a.range, B u v = 0) ∧
      (finrank ℚ V ≤ k + l → (k + l = finrank ℚ V) ∧
        Function.Bijective (s.comp lift) ∧ p.range = a.range) := by
  have size := both r
  have low := LinearMap.finrank_le_finrank_of_injective (trace_inj r h)
  obtain ⟨d,e⟩ := paired r
  have incl : (fixed a b).range ≤ a.range := by
    intro x hx
    obtain ⟨y,hy,_⟩ := (fixed_mem x).mp hx
    exact ⟨y,hy⟩
  refine ⟨size,by omega,Submodule.finrank_mono incl,by omega,by omega,radical B,?_⟩
  intro upper
  have e' : finrank ℚ R = finrank ℚ V := by omega
  have inj := trace_inj r h
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e').mp inj
  exact ⟨size.trans e',⟨inj,surj⟩,on_cover h surj⟩

variable {D C : Type*} [AddCommGroup D] [Module ℚ D]
    [AddCommGroup C] [Module ℚ C]

theorem build (i : (D × C × C) →ₗ[ℚ] W) (hi : Function.Injective i)
    (B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (g : C →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (form : ∀ x y u v a b, B (i (x,u,v)) (i (y,a,b)) = g u b - g v a) :
    ∃ A B' : Double D C →ₗ[ℚ] W, Nonempty (Rows A B') ∧
      A.range = i.range ∧ (fixed A B').range = (i.comp single).range ∧
      ∀ x y, B (A x) (A y) = B (B' x) (B' y) :=
  ⟨_,_,⟨by_pairs i hi⟩,all_image i,marked_image i hi,preserved i B g form⟩

end OrderRead
