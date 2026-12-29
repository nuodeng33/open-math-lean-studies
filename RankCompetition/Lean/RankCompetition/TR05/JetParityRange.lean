module

public import RankCompetition.TR05.JetParityShort
public import RankCompetition.TR05.JetTwinRise

/-!
At exact balance, all but the smallest middle sides allow direct repeated frames.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge.Balance

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j w u z M P : ℕ}
open Twin.Test (Axes height prod upper)
variable {l : List ℕ}

theorem full (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (ht : Disjoint T S) (hs : (∑ i∈T,(n i-1))=u) (hm : ∀ i∈T, n i≤n B.x)
    (hu : 2 ≤ u) (hab : n B.x≤n B.y) (hb : 11≤n B.y)
    (hc : n B.z=n B.x+n B.y-2+u) :
    Twin.Reaches p (T∪S) (((∏ i∈T,n i)*(n B.x*n B.y))/2) := by
  have ha := hn B.x
  obtain ⟨he,hf⟩ := Triangle.Lift.index_eq hn B
  by_cases ht' : n B.x=2
  · have H := half_frame p hn B hab (by omega) (by omega)
    rw [ht',show 2*n B.y/2=n B.y by omega] at H
    rw [ht'] at he hf hc ⊢
    have hh := H.grid ht (fun j _ => by have := hn j;omega) (by
      rw [hs,he,hf,show u+(2+n B.y+n B.z-3)=2*n B.z-1 by omega]
      nlinarith only [hb,congrArg (fun w => n B.y*w)
        (show 2*n B.z-1+1=2*n B.z by omega)])
    exact ⟨_,_,by rw [mul_left_comm];omega,hh⟩
  have hg := grow_half hn ht (by omega) hb hm he hf hs.le hc
    (upper_half p hn B hab (by omega) (by omega))
  exact ⟨_,_,Nat.div_le_div_right (Nat.le_succ _),hg⟩

theorem small_range (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (ht : Disjoint T S) (hs : (∑ i∈T,(n i-1))=u) (hm : ∀ i∈T, n i≤n B.x)
    (hu : 2 ≤ u) (hab : n B.x≤n B.y) (hb : n B.y≤10)
    (hc : n B.z=n B.x+n B.y-2+u) :
    let M := (∏ i∈T,n i)*(n B.x*n B.y)
    Twin.Reaches p (T∪S) (M/2) ∨ (2*n B.z)^2 ≤ M ∨
      M/2+upper (M/2) (n B.z)*(n B.z-1) ≤ M := by
  intro M
  have ha := hn B.x
  obtain ⟨k,hx,h⟩ := walk ha hab hn (first ha hab hb) hm le_rfl Axes.nil (disjoint_empty_right _)
  rw [union_empty] at hx
  have h₁ : height k=u := hx.count.1.symm.trans hs
  have h₂ : prod k*(n B.x*n B.y)=M := by rw [← hx.count.2.1]
  rcases h with h|h
  · right;left
    rw [tall,decide_eq_true_eq,h₁,← hc,h₂] at h
    rwa [mul_pow]
  simp only [localFit,h₁,← hc,h₂,Bool.or_eq_true,decide_eq_true_eq] at h
  have go (s : ℕ) (hh : run (n B.x) (n B.y) (n B.z) s k (M/2) = true) :
      Twin.Reaches p (T∪S) (M/2) :=
    ⟨_,_,le_rfl,run_ok p hn B hab (by omega) hx ht hh⟩
  rcases h with ((h|h)|h)|h
  · omega
  · exact .inr (.inr h)
  · exact .inl (go _ h)
  exact .inl (go _ h)

end RankCompetition.TR05.Jet.Edge.Balance
