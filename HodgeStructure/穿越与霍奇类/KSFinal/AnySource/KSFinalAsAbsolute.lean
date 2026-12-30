import KSFinalAsDenominator

namespace KSFinal
namespace AnySource

open HodgeWidth UniversalSource

variable {ι α : Type*} {S : Set (Vec ι)}
    (U : Submodule ℚ (RatVec ι)) (t : Tests α ι)

theorem feasible (y : Vec ι) :
    (∃ n : ℕ, Occurs S U t n y) ↔ Reach (letters S U t) y :=
  exists_congr fun _ => realizes _ t

theorem forbidden {x : Vec ι} (h : ¬ t.Quiet x) (d : ℕ) (hd : 0 < d) (n : ℕ) :
    ¬ Occurs S U t n (d • x) :=
  fun w => no_multiple U t h hd ((feasible _ _ _).mp ⟨n,w⟩)

theorem multiples {x : Vec ι} (h : Known (letters S U t) (lift x)) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, (∃ n, Occurs S U t n (k • x)) ↔ d ∣ k := by
  obtain ⟨d,hd,q⟩ := divides (pairs U t) h
  exact ⟨d,hd,fun k => (feasible _ _ _).trans (q k)⟩

theorem universal_multiplier {X : Set (Vec ι)} (fin : X.Finite) :
    (∀ x ∈ X, Known (letters S U t) (lift x)) ↔
    (∃ d : ℕ, 0 < d ∧ ∀ y, Reach X y → ∃ n, Occurs S U t n (d • y)) := by
  constructor
  · intro h
    obtain ⟨d,hd,q⟩ := common_denominator (pairs U t) fin h
    exact ⟨d,hd,fun y r => (feasible _ _ _).mpr (q y r)⟩
  rintro ⟨d,hd,q⟩ x hx
  exact (span_iff (pairs U t)).mpr ⟨d,hd,(feasible _ _ _).mp (q _ ⟨1,single hx⟩)⟩

/-- On every ray one either never appears, or appears at exactly the
multiples of a positive integer. At these the minimum across all input
systems is eventually affine on residue classes, with one common slope. -/
theorem ray [Finite ι] (S : Set (Vec ι)) (x : Vec ι) :
    (¬ Known (letters S U t) (lift x) ∧
      ∀ d : ℕ, 0 < d → ∀ n, ¬ Occurs S U t n (d • x)) ∨
    ∃ (d a b N : ℕ) (f : ℕ → ℕ), 0 < d ∧ 0 < b ∧
      (∀ k : ℕ, (∃ n, Occurs S U t n (k • x)) ↔ d ∣ k) ∧
      (∀ k, Occurs S U t (f k) ((k*d) • x) ∧
        ∀ n, Occurs S U t n ((k*d) • x) → f k ≤ n) ∧
      (∀ k, k*a ≤ f k*b) ∧ f b = a ∧
      (∀ k ≥ N, f (k+b) = f k + a) := by
  classical
  by_cases h : Known (letters S U t) (lift x)
  · right
    obtain ⟨d,hd,q⟩ := multiples U t h
    have r := (feasible _ _ _).mp ((q d).mpr (dvd_refl d))
    let _ := (letters_finite (S := S) U t).fintype
    obtain ⟨a,b,N,f,hb,w,p⟩ := eventual_linear r
    refine ⟨d,a,b,N,f,hd,hb,q,fun k => ?_,p⟩
    rw [mul_smul]
    exact ⟨(realizes _ t).mpr (w k).1,fun n v => (w k).2 n ((realizes _ t).mp v)⟩
  exact .inl ⟨h,fun d hd n v => h ((span_iff (pairs U t)).mpr
    ⟨d,hd,(feasible _ _ _).mp ⟨n,v⟩⟩)⟩

theorem finite_demands [Finite ι] (p : Paired S) :
    (test S).Finite ∧
    (All S (Occurs S U t) ↔ ∀ d ∈ test S, Occurs S U t d.1 d.2) := by
  have eq : Occurs S U t = Word (letters S U t) :=
    funext fun _ => funext fun _ => propext (realizes U t)
  rw [eq]
  exact ⟨test_finite,test_exact p _⟩

end AnySource
end KSFinal
