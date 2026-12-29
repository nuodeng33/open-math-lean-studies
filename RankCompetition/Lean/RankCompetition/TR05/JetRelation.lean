module

public import RankCompetition.TR05.JetFrame

/-!
The angular partial derivatives and one initial value span the entire coefficient image when the amplitude is one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q I : Type} {b : I → ℕ} [DecidableEq K]

def liftAlong (b : I → ℕ) (p : I → K → ℝ[X])
    (a : ∀ i, Local (b i)) : Arrays b (Option K) :=
  fun i k => match k with
    | none => a i
    | some j => red (b i) (p i j)

theorem omit_none {R : Type} [CommMonoid R] (s : Finset K) (x : Option K → R) :
    ∏ k ∈ (insertNone s).erase none, x k = ∏ k ∈ s, x (some k) := by
  rw [← map_some_eraseNone,eraseNone_insertNone,prod_map]
  rfl

theorem omit_some {R : Type} [CommMonoid R] (s : Finset K) (x : Option K → R) (t : K) :
    ∏ k ∈ (insertNone s).erase (some t), x k =
      x none * ∏ k ∈ s.erase t, x (some k) := by
  have he : (insertNone s).erase (some t) = insertNone (s.erase t) := by
    ext (_ | j) <;> simp
  rw [he,prod_insertNone]

variable (H : Chart K Q) (hb : ∀ i, 0 < b i) (p : I → K → ℝ[X])
  (a : ∀ i, Local (b i))

theorem fixed_base (i : I) (v : ℝ[X]) :
    col (radialMask H) hb (liftAlong b p a) i none (red (b i) v) =
      term (fun q => basePoly H.mask (p i) q * v) (b i - 1) := by
  funext q
  rw [col,radialMask,ite_eq_left none_mem_insertNone,omit_none]
  simp only [liftAlong,← map_prod,← map_mul,last_red,term,basePoly]
  rw [mul_comm v]

theorem fixed_angle (i : I) (k : K) (z : Local (b i)) (v : ℝ[X])
    (hv : z * a i = red (b i) v) :
    col (radialMask H) hb (liftAlong b p a) i (some k) z =
      term (fun q => anglePoly H.mask (p i) k q * v) (b i - 1) := by
  funext q
  simp only [col,radialMask,some_mem_insertNone,omit_some,liftAlong,term,anglePoly]
  by_cases h : k ∈ H.mask q
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc,hv,← map_prod,← map_mul,last_red,mul_comm v]
  · rw [ite_eq_right h,ite_eq_right h,zero_mul,coeff_zero]

theorem bound_frame [Fintype K] :
    columns (radialMask H) hb (liftAlong b p a) ≤ room H.mask p b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,_ | k,v,rfl⟩
  · obtain ⟨g,rfl⟩ := red_onto _ v
    rw [fixed_base]
    exact coeff_mix _ _ _ _ fun d hd => base_in _ _ _ _ (by have := hb i; omega)
  · obtain ⟨g,hg⟩ := red_onto _ (v * a i)
    rw [fixed_angle H hb p a i k v g hg.symm]
    exact coeff_mix _ _ _ _ fun d hd => angle_in _ _ _ _ _ (by have := hb i; omega)

theorem term_shift (V : Q → ℝ[X]) {m : ℕ} (i : Fin m) :
    term (fun q => V q * X^(m-1-i.val)) (m-1) = term V i.val := by
  funext q
  rw [term,term,coeff_mul_X_pow',ite_eq_left (by omega),show m-1-(m-1-i.val)=i.val by omega]

theorem embed_frame :
    room H.mask p b ≤ columns (radialMask H) hb (liftAlong b p (fun _ => 1)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,_ | ⟨k,j⟩⟩,rfl⟩
  · change term _ 0 ∈ _
    rw [← term_shift (basePoly H.mask (p i)) (⟨0,hb i⟩ : Fin (b i)),← fixed_base H hb p (fun _ => 1)]
    exact col_mem _ _ _ _ _ _
  · change term _ j.val ∈ _
    let g : ℝ[X] := X^(b i - 1 - j.val)
    rw [← term_shift (anglePoly H.mask (p i) k) j,
      ← fixed_angle H hb p (fun _ => 1) i k (red (b i) g) g (mul_one _)]
    exact col_mem _ _ _ _ _ _

end RankCompetition.TR05.Jet
