module

public import RankCompetition.TR05.JetClusterPackedSound
public import RankCompetition.TR05.JetTriangleBand

/-!
Test one certificate at the dimension bound for each pair of sides in an interval.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Cluster.Packed

open Triangle

def first (b : ℕ) := max 6 (b/6+1)
def entry (b a : ℕ) : Step
  | f::k::w::out =>
    if (Sheet.mk a f k w).verified b (b+a-1) (a*b*(b+a-1)/(a+b+(b+a-1)-2)) then some out else none
  | _ => none
def stage (b : ℕ) := sweep (first b) (entry b) (b+1-first b)
def Covered (lo hi : ℕ) : Prop :=
  ∀ a b, lo ≤ b → b < hi → 6 ≤ a → a ≤ b → b < 6*a →
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin a) T),
      D.Ready b (b+a-1) (a*b*(b+a-1)/(a+b+(b+a-1)-2))

theorem check {lo n : ℕ} {ws : Tape} (h : sweep lo stage n ws = some []) :
    Covered lo (lo+n) := by
  intro a b hl hu ha hab hb
  obtain ⟨u,v,h₁⟩ := swept h hl hu
  have hm : first b ≤ a := by unfold first;omega
  unfold stage at h₁
  obtain ⟨w,t,h₂⟩ := swept h₁ hm (by omega : a < _)
  match w with
  | [] | [_] | [_,_] => contradiction
  | f::k::z::w' =>
    simp only [entry] at h₂
    split at h₂
    · next hx => exact Sheet.sound hx
    contradiction

theorem Covered.join {l m n : ℕ} (h : Covered l m) (g : Covered m n) : Covered l n :=
  fun a b hb ht => (lt_or_ge b m).elim (fun hh => h a b hb hh) (fun hh => g a b hh ht)

end RankCompetition.TR05.Jet.Cluster.Packed
