import PairsLinear

noncomputable section
namespace RootBudget
open Polynomial Finset
variable {L d n m k r : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Polynomial ℂ} {p q u v : ℕ → Polynomial ℂ}

abbrev Cost (ι : Type) [Fintype ι] (m k : ℕ) := Fintype.card ι * m + k

abbrev Parameter (ι : Type) [Fintype ι] (n m k : ℕ) :=
  {z : (ι → ℕ) × (ι → Coef n (Cost ι m k)) //
      ∑ i, z.1 i ≤ Cost ι m k ∧ ∀ i, enc (z.2 i) 0 ≠ 0 ∧ Cap n (z.1 i) (enc (z.2 i))}

def plan (b : Parameter ι n m k) : Scheme ℂ ι m k :=
  ⟨b.val.1,fun i => enc (b.val.2 i),b.property.1⟩

def permitted (n m k : ℕ) (s : ℂ[X]) (b : Parameter ι n m k) (w : Word ι) : Prop :=
  handles n s (plan b) w

omit [DecidableEq ι] in
theorem lowerClosedModel :
    lowerData n s m k (permitted (ι:=ι) n m k s) :=
  fun b => ⟨plan b,fun _ h => h⟩

theorem fitTransport {e : Bool} (hn : 1 ≤ n) (hp : Fit n s m p e)
    (eq : ∀ i < n, q i = p i) : Fit n s m q e := by
  obtain ⟨h,hp,w,hw,hg⟩ := hp
  refine ⟨by rw [eq 0 hn]; exact h, fun i hi => by rw [eq i hi]; exact hp i hi,w,hw,?_⟩
  cases e
  · change Jet n s p w at hg
    change Jet n s q w
    intro i hi
    rw [eq i hi]
    exact hg i hi
  · change Jet n s w p at hg
    change Jet n s w q
    intro i hi
    rw [hg i hi]
    apply sum_congr rfl
    intro z hz
    have := mem_antidiagonal.mp hz
    rw [eq z.2 (by omega)]

omit [DecidableEq ι] in
theorem package (hn : 1 ≤ n) {p : Scheme ℂ ι m k} {w : Word ι} (hw : handles n s p w) :
    ∃ b : Parameter ι n m k, ∀ v, handles n s p v → permitted n m k s b v := by
  let y := fun i => represent n n (Cost ι m k) (p.part i)
  have he (i : ι) : ∀ j < n, enc (y i) j = p.part i j := by
    have hd : p.fees i ≤ Cost ι m k :=
      (single_le_sum (f:=p.fees) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans p.total
    exact enc_repr (hw i).2.1 le_rfl hd
  have hz (i : ι) : enc (y i) 0 ≠ 0 ∧ Cap n (p.fees i) (enc (y i)) := by
    have ht := fitTransport hn (hw i) (he i)
    exact ⟨ht.1,ht.2.1⟩
  exact ⟨⟨(p.fees,y),p.total,hz⟩,fun v hv i => fitTransport hn (hv i) (he i)⟩

omit [DecidableEq ι] in
theorem nonemptyParameter (n m k : ℕ) (ι : Type) [Fintype ι] (hn : 1 ≤ n) :
    Nonempty (Parameter ι n m k) := by
  let p : ℕ → ℂ[X] := fun _ => 1
  have hh : Cap n 0 p := by intro i _;simp [p]
  let y := represent n n (Cost ι m k) p
  have he : ∀ i < n, enc y i = p i := enc_repr hh le_rfl (Nat.zero_le _)
  exact ⟨⟨(fun _ => 0,fun _ => y),by simp,fun _ => ⟨by rw [he 0 hn];exact one_ne_zero,
    fun i hi => by rw [he i hi];exact hh i hi⟩⟩⟩


end RootBudget
