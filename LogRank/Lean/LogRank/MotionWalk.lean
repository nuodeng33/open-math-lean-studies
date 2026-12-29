module

public import LogRank.MotionObserved

/-! A dense collection of cheap public moves generates a subgroup of cheap moves. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

def Cheap (g : X → Y → Bool) (ρ : G → Y → Y) (c : ℕ) (t : G) :=
  Computes (Translates.change (ρ t) g) c

omit [Fintype G] in
theorem Cheap.join (ha : Acts ρ) {t s : G} (ht : Cheap g ρ c t) (hs : Cheap g ρ d s) :
    Cheap g ρ (c+d) (t+s) := by
  have h := chain (a := id) (b := ρ t) (d := ρ s ∘ ρ t) (g := g)
    ht (Computes.pullInputs hs id (ρ t))
  rw [Cheap,add_comm t s,show ρ (s+t) = ρ s ∘ ρ t from funext (ha.add s t)]
  exact h

omit [Fintype G] in
theorem trace_walk (hG : Spread.Binary G) (ha : Acts ρ) {x : G}
    (hs : ∀ t ∈ S, Cheap g ρ c t) (hu : ∀ t ∈ U, Cheap g ρ d t)
    (hr : spreadMass U n S x ≠ 0) : Cheap g ρ (c+n*d) x := by
  induction n generalizing x with
  | zero =>
    rw [zero_mul,add_zero]
    by_cases h : x ∈ S
    · exact hs _ h
    simp [spreadMass,walk,h] at hr
  | succ n ih =>
    have he : ∑ a ∈ U, spreadMass U n S (x+a) ≠ 0 := by
      intro hz
      apply hr
      rw [show spreadMass U (n+1) S x = avg U (fun a => spreadMass U n S (x+a))
        from smooth_entry _ _ _ _ _,avg,hz,zero_div]
    obtain ⟨a,ha',hn⟩ := exists_ne_zero_of_sum_ne_zero he
    have hh := Cheap.join ha (ih hn) (hu _ ha')
    rw [add_assoc x,hG a,add_zero,add_assoc c,← Nat.succ_mul] at hh
    exact hh

theorem cheap_subgroup [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ) (ha : Acts ρ)
    (hd : Fintype.card G ≤ 2^b * S.card) (hs : ∀ t ∈ S, Cheap g ρ c t) :
    ∃ H : AddSubgroup G, Fintype.card G ≤ 2^(2*b) * (points H).card ∧
      ∀ t ∈ H, Cheap g ρ (sumCost b c) t := by
  obtain ⟨H,U,hq,hu,_,hbal,hfast⟩ := balance hG hχ hd (P := Cheap g ρ (c+c))
    (fun x hx y hy => Cheap.join ha (hs _ hx) (hs _ hy))
  refine ⟨H,hq,?_⟩
  intro x hx
  obtain ⟨y,hy,hz⟩ := overlap hG hχ hu hbal hd hx
  have hh := Cheap.join ha (trace_walk hG ha hs hfast hy) (trace_walk hG ha hs hfast hz)
  rw [Spread.cancel2 hG] at hh
  exact hh

end LogRank.Motion
