import SixthBranchLink

/-! Polynomial checks for the two omitted faces. The two scale
identities are identities on arbitrary field elements. Together with
the constant terms they imply the valuation tests for every solution. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly
open Chart RatJet RatJet.Sixth RatJet.Sixth.Solution Reduction MultiplicationBudget
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 30000
variable {K E R κ Γ : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    [CommRing R] [Field κ] [CharZero κ] [LinearOrderedCommGroupWithZero Γ]

abbrev Hull (K : Type) [CommRing K] := Column (MvPolynomial (Fin 14) K)

namespace Hull
open MvPolynomial
def joint {A : Type} (x : Column A) (r s t : A) : Fin 14 → A :=
  Fin.lastCases t (Fin.lastCases s (fill x r))

theorem joint_map {A B : Type} (g : A → B) (x : Column A) (r s t : A) :
    g ∘ joint x r s t=joint (g ∘ x) (g r) (g s) (g t) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rfl
    · simpa only [Function.comp_apply,joint,Fin.lastCases_castSucc] using congrFun (fill_map g x r) k

def value {A : Type} [CommRing A] (p : Hull K) (g : K →+* A)
    (x : Column A) (r s t : A) : Column A :=
  fun i => eval₂Hom g (joint x r s t) (p i)

def atOrigin (p : Hull K) : Column (MvPolynomial (Fin 11) K) := value p C X 0 0 0

omit [CharZero K] in
theorem value_map {A B : Type} [CommRing A] [CommRing B] (p : Hull K)
    (g : K →+* A) (h : A →+* B) (x : Column A) (r s t : A) (i : Fin 11) :
    h (value p g x r s t i)=value p (h.comp g) (h ∘ x) (h r) (h s) (h t) i := by
  unfold value
  rw [map_eval₂Hom]
  exact eval₂Hom_congr rfl (joint_map h x r s t) rfl

omit [CharZero K] in
theorem origin_eval {A : Type} [CommRing A] (p : Hull K)
    (g : K →+* A) (x : Column A) (i : Fin 11) :
    eval₂Hom g x (atOrigin p i)=value p g x 0 0 0 i := by
  unfold atOrigin
  rw [value_map]
  have c : (eval₂Hom g x).comp C=g := by ext t;simp
  have v : (eval₂Hom g x) ∘ X=x := funext fun _ => eval₂Hom_X' _ _ _
  rw [c,v,map_zero]

variable {ι : K⟦X⟧ →+* E} {ν : Valuation E Γ}
    {φ : R →+* E} {f : R →+* κ} {g : K →+* R}

omit [CharZero K] [CharZero E] [CharZero κ] in
theorem residue_zero (v : Pair.Place ι ν φ f g) (p : Hull K)
    {r s t : E} (hr : ν r<1) (hs : ν s<1) (ht : ν t<1) (u : Column R)
    (zero : ∀ i, value p (ι.comp PowerSeries.C) (φ ∘ u) r s t i=0) (i : Fin 11) :
    eval₂Hom (f.comp g) (f ∘ u) (atOrigin p i)=0 := by
  obtain ⟨a,ha⟩ := v.reduction.lifts _ hr.le
  obtain ⟨b,hb⟩ := v.reduction.lifts _ hs.le
  obtain ⟨c,hc⟩ := v.reduction.lifts _ ht.le
  have z : value p g u a b c i=0 := by
    apply v.reduction.injective
    rw [value_map,ha,hb,hc,v.constant,zero,map_zero]
  have e := congrArg f z
  rw [value_map,map_zero,
    (v.reduction.kernel a).mp (by rw [ha];exact hr),
    (v.reduction.kernel b).mp (by rw [hb];exact hs),
    (v.reduction.kernel c).mp (by rw [hc];exact ht)] at e
  rw [origin_eval]
  exact e
end Hull

def order : Fin 11 → ℕ := ![1,2,1,2,1,2,2,3,4,1,2]

def motion (y t : E) (x : Column E) : Column E :=
  fun i =>
    match i.val with
    | 0 => 3*y/8+t*x 0
    | 1 => t*x 1
    | 2 => x 2
    | 3 => x 3
    | 4 => x 4
    | 5 => t*x 5
    | 6 => y/16+t*x 6
    | 7 => t*x 7
    | 8 => x 8
    | 9 => x 9
    | _ => t^2*x 10

structure Faces (s : Pair K) (γ : K →+* E) where
  far : Hull K
  seam : Hull K
  far_zero : ∀ i, Hull.atOrigin far i=initial 0 (First.table.row i)
  seam_zero : ∀ i, Hull.atOrigin seam i=initial s.b (Boundary.common i)
  far_expansion : ∀ x : Column E, ∀ t c : E, t≠0 → c≠0 → ∀ i,
    Hull.value far γ x t c 0 i=c^order i*atPoint s.outer γ (fun j => x j/c^firstWeight j) (t*c) i
  seam_expansion : ∀ x : Column E, ∀ Z t : E, Z≠0 → t≠0 → ∀ i,
    t^Boundary.gain i*Hull.value seam γ x Z t (Z^3/t) i=
      atPoint s.outer γ (motion (γ (s.b 10)) t x) Z i

variable {ι : K⟦X⟧ →+* E} {ν : Valuation E Γ}
    {φ : R →+* E} {f : R →+* κ} {g : K →+* R}
    [Algebra ℚ R]

omit [CharZero E] [Algebra ℚ R] in
theorem divide_far {Z t : E} {x : Column E} {u : Column R} (hz : Z≠0) (ht : t≠0)
    (rep : Represents φ firstWeight x t u) :
    Pair.down firstWeight x Z (fun j => φ (u j)/(Z/t)^firstWeight j) := by
  intro j
  change x j=Z ^ firstWeight j * (φ (u j)/(Z/t)^firstWeight j)
  rw [rep,div_pow]
  field_simp

omit [CharZero K] [CharZero κ] in
theorem along_seam (v : Pair.Place ι ν φ f g) (y : K) {u : Column R} {t : E} {z : Fin 6 → R}
    (rep : Represents φ extraWeight (φ ∘ shifted (g y) u) t z) :
    motion (ι (PowerSeries.C y)) t (φ ∘ augment u z)=φ ∘ u := by
  have y' : φ (g y)=ι (PowerSeries.C y) := DFunLike.congr_fun v.constant _
  have h₀ : φ (u 0-algebraMap ℚ R (3/8)*g y)=t^1*φ (z 0) := rep 0
  have h₁ : φ (u 1)=t^1*φ (z 1) := rep 1
  have h₂ : φ (u 5)=t^1*φ (z 2) := rep 2
  have h₃ : φ (u 6-algebraMap ℚ R (1/16)*g y)=t^1*φ (z 3) := rep 3
  have h₄ : φ (u 7)=t^1*φ (z 4) := rep 4
  have h₅ : φ (u 10)=t^2*φ (z 5) := rep 5
  rw [left_const,y',pow_one] at h₀
  rw [right_const,y',pow_one] at h₃
  rw [pow_one] at h₁ h₂ h₄
  funext j
  fin_cases j
  · change 3*ι (PowerSeries.C y)/8+t*φ (z 0)=φ (u 0)
    linear_combination -h₀
  · exact h₁.symm
  · rfl
  · rfl
  · rfl
  · exact h₂.symm
  · change ι (PowerSeries.C y)/16+t*φ (z 3)=φ (u 6)
    linear_combination -h₃
  · exact h₄.symm
  · rfl
  · rfl
  · exact h₅.symm

theorem Faces.limits {s : Pair K} (v : Pair.Place ι ν φ f g)
    (face : Faces s (ι.comp PowerSeries.C))
    {y : AffineB.Labels E} (id : s.Identifies ι y) : s.Limits ι ν y φ f g := by
  constructor
  · intro Z a hz he hw rel eq t ht lt u rep
    have pos : 0<ν t := zero_le.trans_lt ht
    have nt : t≠0 := by intro h;rw [h,map_zero] at pos;exact lt_irrefl _ pos
    have ratio : ν (Z/t)<1 := by rw [map_div₀,div_lt_one₀ pos];exact ht
    have h := (id.outer Z a hz he hw rel _ (divide_far hz nt rep)).mp eq
    have vanish (i : Fin 11) :
        Hull.value face.far (ι.comp PowerSeries.C) (φ ∘ u) t (Z/t) 0 i=0 := by
      rw [face.far_expansion _ _ _ nt (div_ne_zero hz nt),mul_div_cancel₀ _ nt]
      exact (congrArg (fun r => (Z/t)^order i*r) (h i)).trans (mul_zero _)
    intro i
    have e := Hull.residue_zero v face.far lt ratio
      (show ν 0<1 by rw [map_zero];exact zero_lt_one) u vanish i
    rw [face.far_zero,initial_eval] at e
    have b : f.comp g ∘ (0 : ℕ → K)=0 := by funext j;simp
    rw [b] at e
    exact e
  · intro Z a hz he hw rel eq u rep _ t ht lt z rep'
    have pos : 0<ν t := zero_le.trans_lt ht
    have nt : t≠0 := by intro h;rw [h,map_zero] at pos;exact lt_irrefl _ pos
    have ratio : ν (Z^3/t)<1 := by rw [map_div₀,div_lt_one₀ pos];exact ht
    have small : ν Z<1 := by
      by_contra! le
      have h := ht.trans lt
      rw [map_pow] at h
      exact h.not_ge (one_le_pow₀ le)
    have h := (id.outer Z a hz he hw rel (φ ∘ u) rep).mp eq
    have vanish (i : Fin 11) : Hull.value face.seam (ι.comp PowerSeries.C)
        (φ ∘ augment u z) Z t (Z^3/t) i=0 := by
      apply (mul_eq_zero_iff_left (pow_ne_zero (Boundary.gain i) nt)).mp
      rw [face.seam_expansion _ _ _ hz nt]
      change atPoint _ _ (motion (ι (PowerSeries.C (s.b 10))) t (φ ∘ augment u z)) Z i=0
      rw [along_seam v (s.b 10) rep',h]
    intro i
    have e := Hull.residue_zero v face.seam small lt ratio (augment u z) vanish i
    rw [face.seam_zero,initial_eval] at e
    have b : f ∘ augment u z=augment (f ∘ u) (f ∘ z) := by funext j;fin_cases j <;> rfl
    rw [b] at e
    exact e

theorem Faces.ordered [IsAlgClosed K] [IsAlgClosed E] [IsAlgClosed κ]
    {s : Pair K} (hi : Function.Injective ι) (v : Pair.Place ι ν φ f g)
    (face : Faces s (ι.comp PowerSeries.C))
    {y : AffineB.Labels E} (id : s.Identifies ι y)
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y) (h29 : y 29=s.packet.direction ι) :
    Nat.card (s.packet.Points ι ν y)=36 ∧ Nat.card (OrderedCenter ν (y 29) F hf y hy he)=12 :=
  s.ordered y hi v id (face.limits v id) F hf hy he h29

#print axioms Hull.residue_zero
#print axioms divide_far
#print axioms along_seam
#print axioms Faces.limits
#print axioms Faces.ordered
end
end MF25.ReflectionSixthPacket.Lift.Poly
