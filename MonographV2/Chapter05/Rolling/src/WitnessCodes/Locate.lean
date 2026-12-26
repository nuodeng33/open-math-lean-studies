module

public import WitnessCodes.Shapes

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

variable {h r : ℕ} {p : Fin r → Edge h} {a b c : Fin h}
  {F E : Finset (Fin r)} {i : Fin r}
variable {ι : Type} {A D : Finset ℤ}

def diff (x : ι → ℤ) (g : Fin r × Bool → ι) (i : Fin r) :=
  x (g (i,false))-x (g (i,true))

def fits (x : ι → ℤ) (g : Fin r × Bool → ι) (p : Fin r → Edge h) : Prop :=
  Function.Injective g ∧ ∃ z : Fin h → ℤ, ∀ i, diff x g i = value p z i

lemma locate (x : ι → ℤ) (mem : (A : Set ℤ) ⊆ Set.range x)
    (w : Certificate A D h r) :
    ∃ (p : Fin r → Edge h) (g : Fin r × Bool → ι), fits x g p := by
  obtain ⟨z,u,p,_,inA,inj,eq⟩ := w
  choose g hg using (fun i => mem (inA i))
  refine ⟨p,g,?_,z,?_⟩
  · intro i j same
    apply inj
    rw [←hg,←hg,same]
  exact fun i => by rw [diff,hg,hg];exact eq i

lemma reorder {x : ι → ℤ} {g : Fin r × Bool → ι} {q : Fin r → Edge h}
    (w : fits x g p) {σ : Equiv.Perm (Fin r)} (eq : ∀ i, p (σ i) = q i) :
    ∃ u, fits x u q := by
  obtain ⟨inj,z,hz⟩ := w
  let τ := Equiv.prodCongr σ (Equiv.refl Bool)
  refine ⟨g ∘ τ,inj.comp τ.injective,z,?_⟩
  intro i
  change diff x g (σ i) = _
  rw [hz,value,value,eq]

open scoped Pointwise

def failure (h : ℕ) (x : ι → ℤ) :=
  ∃ (A D : Finset ℤ) (M : ℕ), (A : Set ℤ) ⊆ Set.range x ∧ A.card = D.card ∧
    sparse A M ∧ 2048*h^4*M ≤ D.card ∧ 17*(A+D).card < D.card^2

theorem locate_all (large : 3 ≤ h) (ι : Type) :
    ∃ S : Finset (Fin (h^2) → Edge h), S.card ≤ 4^(h^2) ∧
      ∀ x : ι → ℤ, failure h x → ∃ p ∈ S, ∃ g : Fin (h^2) × Bool → ι, fits x g p := by
  obtain ⟨S,size,univ⟩ := forms h (by omega)
  refine ⟨S,size,?_⟩
  rintro x ⟨A,D,M,inA,ha,mult,enough,bad⟩
  obtain ⟨p,g,w⟩ := locate x inA (polynomial ha large mult enough bad)
  obtain ⟨q,hq,σ,eq⟩ := univ p
  exact ⟨q,hq,reorder w eq⟩

end
end MultiplicationBudget.WitnessCodes
