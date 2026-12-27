module

public import LogRank.AddressClasses

/-! A criterion allowing different gates, index sets, alphabets and
correlated address words at every layer. The rank budget is on all
local dictionaries over those words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Address

open Finset Orbit
variable {X I Q : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {f : Finset I → Bool} {g : X → X → Bool}
    {m n d r t : ℕ}

open Profile
variable [Fintype X] [Fintype Q] {R k : ℕ}

def Realizes (g : X → X → Bool) (r : ℕ) : Prop :=
  ∃ (I Q : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype Q) (_ : DecidableEq Q)
    (a : X → I → Q) (f : Finset I → Bool), Rule g f a ∧ (bitMatrix (full f a)).rank ≤ r

theorem Realizes.clusters (h : Realizes g R) : Clusters g (2^(30*height R^4)) := by
  obtain ⟨I,Q,i,j,l,k,a,f,hr,hf⟩ := h
  exact hr.clusters hf

omit [Fintype X] in
theorem Clusters.realizes (h : Clusters g k) : Realizes g k := by
  obtain ⟨p,hp⟩ := h
  let a (x : X) (_ : Unit) := p x
  let f (H : Finset Unit) := decide (H = ∅)
  refine ⟨Unit,Fin k,inferInstance,inferInstance,inferInstance,inferInstance,a,f,
    ⟨by simp [f],fun x y hxy => ?_⟩,?_⟩
  · exact ⟨{()},by simp [f],fun _ _ he => by have := hp x y he; simp_all⟩
  let w (z : Fin k) (_ : Unit) := z
  exact (rank_pullInputs (full f w) p id).trans
    ((Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le)

omit [Fintype X] in
theorem of_cover (h : Covers g true k) (hd : ∀ x, g x x = true) :
    Clusters g k := by
  obtain ⟨A,B,he⟩ := h
  choose c hc using fun x => (he x x).mp (hd x)
  exact ⟨c,fun x y hx => (he _ _).mpr ⟨c x,(hc x).1,show y ∈ B (c x) by rw [hx]; exact (hc _).2⟩⟩

omit [Fintype X] in
theorem Clusters.common {N : ℕ} {G : Fin t → Grid.Layer N}
    (h : ∀ i, Clusters (G i) k) (ht : 0 < k) (hn : k^t*m ≤ N) :
    Grid.Common G m := by
  unfold Clusters at h
  choose c hc using h
  let _ : Nonempty (Fin k) := ⟨⟨0,ht⟩⟩
  obtain ⟨_,l,he⟩ := Grid.same_class (s := m) (fun x i => c i x)
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using hn)
  exact ⟨l,fun i j q => hc i _ _ (congrFun ((he j).trans (he q).symm) i)⟩

theorem shared (G : Fin t → Grid.Layer (2^(t*(2*(30*height R^4+1)))))
    (h : ∀ i, Realizes (G i) R) :
    Grid.Common G (t*(2*(30*height R^4+1))) := by
  apply Clusters.common (fun i => (h i).clusters) (Nat.two_pow_pos _)
  rw [← pow_mul,Nat.mul_comm (30*height R^4)]
  exact Grid.many_menu_price _ _

end LogRank.Address
