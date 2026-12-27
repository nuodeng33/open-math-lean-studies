module

public import FixedXC.Branch
public import FixedXC.GuardedSplit

/-! The abstract regions are the same on all branches and are chosen
before any of the vectors are known. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

variable {r t k m z : ℕ} {H : Fin m → Fin t → Fin z}

lemma rate_pos (t r : ℕ) : 0 < rate t r := by unfold rate; positivity

theorem Guarded.restrict {X Y : Type} {s : ℕ} {K : ℝ} {U V : Fin t → Row s}
    {A : Fin t → Y → Row s} (g : Guarded U V A K) (e : Fin t → X → Y) :
    Guarded U V (fun i x => A i (e i x)) K :=
  ⟨g.left,g.right,fun i x => g.pos i (e i x),fun i x => g.between i (e i x),g.endpoints,
    fun p q h i x => g.lower p q h i (e i x),fun p q h i x => g.upper p q h i (e i x),g.buffer⟩

def Fits {X S : Type} (L : Layout X S k) (r b N : ℕ) :=
  ∀ n ≥ N, ∀ P : Fin n → Row r, ∃ e : X ↪ Fin n, Plan L b (P ∘ e)

theorem Fits.step {X S : Type} [Fintype X] [Nonempty X] {L : Layout X S k} {D b : ℕ}
    (fit : Fits L r b D) (hD : 0 < D) (hb : 0 < b)
    (ht : 0 < t) (hr : 0 < r) (hh : Separates H r) :
    Fits (next L H r) r (rate t r*b) (splitFactor r t * D) := by
  intro n hn P
  obtain ⟨e,l,hl,U,V,A,hg,hc⟩ := split_guarded_at r t D hD n hn P
  choose f hf using fun i => fit D le_rfl (fun x => P (e (i,x)))
  let pack (x : Fin t × X) := (x.1,f x.1 x.2)
  have hi : Function.Injective pack := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change (i,f i x) = (j,f j y) at h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((f _).injective he)
  let sel := (⟨pack,hi⟩ : Fin t × X ↪ Fin t × Fin D).trans e
  refine ⟨sel,combine (hg.restrict (fun i x => f i x)) hl hb ht hr L hh (P ∘ sel) ?_ hf⟩
  intro c
  obtain ⟨w,hw⟩ := hc c
  exact ⟨w,fun i x => hw i (f i x)⟩

theorem tree (ht : 0 < t) (hr : 0 < r) (hh : Separates H r) (hk : 0 < k) (l : ℕ) :
    ∃ (X S : Type) (_ : Fintype X) (_ : Fintype S) (L : Layout X S k),
      Fintype.card X = t^l * k ∧ Fintype.card S = (m*z*(r*r))^l ∧
        Fits L r (rate t r ^ l) (splitFactor r t ^ l * k) := by
  induction l with
  | zero =>
    refine ⟨Fin k,Unit,inferInstance,inferInstance,initial k,by simp,by simp,fun n hn P => ?_⟩
    have hkn : k ≤ n := by simpa using hn
    exact ⟨Fin.castLEEmb hkn,initial_plan _ _⟩
  | succ l ih =>
    obtain ⟨X,S,fx,fs,L,hx,hs,hfit⟩ := ih
    have ne : Nonempty X := Fintype.card_pos_iff.mp (hx.symm ▸ Nat.mul_pos (pow_pos ht l) hk)
    refine ⟨Fin t × X, Branch m z r × S,inferInstance,inferInstance,next L H r,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin,hx,pow_succ',mul_assoc]
    · simp only [Branch,Fintype.card_prod,Fintype.card_fin,hs,pow_succ']
    · rw [pow_succ',pow_succ' (splitFactor r t),mul_assoc]
      exact hfit.step (Nat.mul_pos (pow_pos (splitFactor_pos _ _) _) hk)
        (pow_pos (rate_pos _ _) _) ht hr hh

end FixedXC.Power
