module
public import S193.FirstEleven
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.AffineQuick
set_option maxHeartbeats 1000000

def code (g : Layer) : ℕ × ℕ := (64*g.step,(B-1)*g.low)

def step (p : ℕ × ℕ) (x : ℕ) :=
  let y := (x ^^^ (x >>> p.1)) &&& p.2
  (x ^^^ y) ^^^ (y <<< p.1)

theorem step_eq (g : Layer) (x : ℕ) : step (code g) x = g.act x := by
  simp only [step,code,Layer.act,Layer.delta,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    pow_mul,show 2^64=B from rfl]

def actions : List (ℕ × ℕ) → ℕ → ℕ
  | [],x => x
  | p::ps,x => actions ps (step p x)

theorem actions_eq (path : List Layer) (x : ℕ) :
    actions (path.map code) x=action path x := by
  induction path generalizing x with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,actions,step_eq,ih,action]

def Prepared (s : Scheme) (k mask : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∃ keep gs, Routes s k keep gs ∧ mask=(B-1)*keep ∧ ps=gs.map code

theorem prepared {s : Scheme} {k keep mask : ℕ} {gs : List Layer} {ps : List (ℕ × ℕ)}
    (h : Routes s k keep gs) (m : mask=(B-1)*keep) (d : ps=gs.map code) :
    Prepared s k mask ps := ⟨keep,gs,h,m,d⟩

theorem move {s : Scheme} {mark : ℕ} (hs : Valid s) (r : Ready s mark)
    {k mask : ℕ} {ps : List (ℕ × ℕ)} (h : Prepared s k mask ps)
    (b : ℕ) {a : ℕ} (h₀ : Good s a) (ha : a &&& mask = a)
    (hb : actions ps b = a) (hm : b &&& s.coeffMask = b) : Good s b := by
  obtain ⟨keep,gs,h,rfl,rfl⟩ := h
  rw [actions_eq] at hb
  exact Packet.move hs r h b h₀ ha hb hm

#print axioms step_eq
#print axioms actions_eq
#print axioms move
end MultiplicationBudget.BReflection.TransferWide.Packet.AffineQuick
namespace MultiplicationBudget.BReflection.TransferWide.Packet.AffineBundle
set_option maxHeartbeats 700000
set_option maxRecDepth 28000

structure Window (d m : ℕ) : Prop where
  bound : Bound m 31
  full : ∀ j, j<d → digit m j=31

theorem window (d m : ℕ) (h : m+31*B^d=B*m+31) : Window d m := by
  refine ⟨bound_repeated 31 (by decide) d m h,?_⟩
  induction d generalizing m with
  | zero => intro j hj; omega
  | succ d ih =>
    rw [pow_succ,←mul_assoc,Nat.add_comm (B*m)] at h
    have lo : m%B=31 := by
      have he := congrArg (fun a => a%B) h
      change (m+31*B^d*B)%B=(31+B*m)%B at he
      rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 31<B)] at he
      exact he
    have up : m/B+31*B^d=B*(m/B)+31 := by
      have he := congrArg (fun a => a/B) h
      change (m+31*B^d*B)/B=(31+B*m)/B at he
      rw [Nat.add_mul_div_right _ _ (by decide : 0<B),Nat.add_mul_div_left _ _ (by decide : 0<B),
        Nat.div_eq_of_lt (by decide : 31<B),Nat.zero_add] at he
      have eq := Nat.mod_add_div m B
      rw [lo,Nat.add_comm] at eq
      exact he.trans eq.symm
    intro j hj
    cases j with
    | zero => rw [digit_zero,lo]
    | succ j => rw [digit_succ]; exact ih _ up j (by omega)

def extract (m shift x : ℕ) := (x >>> shift) &&& m

theorem slot {m d : ℕ} (hm : Window d m) {r : ℕ} (hr : r+5≤64)
    (x j : ℕ) (hj : j<d) :
    digit (extract m r x) j=digit x j / 2^r % 32 := by
  have hd : 2^r*32 ∣ B := by
    rw [show 32=2^5 by decide,←pow_add,show B=2^64 by decide]
    exact pow_dvd_pow _ hr
  have aux (z : ℕ) : z/2^r%32=z%B/2^r%32 := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ hd]
  rw [extract,digit_and,hm.full j hj,show 31=2^5-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  change (x >>> r)/B^j%B%32=x/B^j%B/2^r%32
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm (2^r),
    ←Nat.div_div_eq_div_mul,Nat.mod_mod_of_dvd _ (by decide : 32∣B)]
  exact aux _

def Follows (s : Scheme) (k src dst : ℕ) : Prop :=
  mkeyExpsLe s.n 15 k=true ∧ ∃ σ : Equiv.Perm (Fin s.dim),
    ∀ i : Fin s.dim, digit dst (σ i)=digit src i ∧
      (digit src i≠0 → s.key (σ i)=s.key i+k)

variable {s : Scheme} {k src dst : ℕ}

theorem follow {mask : ℕ} {ps : List (ℕ × ℕ)} (h : AffineQuick.Prepared s k mask ps)
    (hs : src &&& mask=src) (hd : AffineQuick.actions ps dst=src) : Follows s k src dst := by
  obtain ⟨keep,gs,⟨σ,hσ,hm,hk,hkeys⟩,rfl,rfl⟩ := h
  rw [AffineQuick.actions_eq] at hd
  refine ⟨hk,σ,?_⟩
  intro i
  have he := hσ dst i
  rw [hd] at he
  refine ⟨he.symm,fun nz => hkeys i ?_⟩
  by_contra bad
  apply nz
  rw [←hs,digit_mask hm,ite_eq_right bad]

theorem recover {mark m : ℕ} (r : Ready s mark) (hw : Window s.dim m)
    (h : Follows s k src dst) (shift : ℕ) (lim : shift+5≤64)
    (b : ℕ) {a : ℕ} (ha : Good s a)
    (e : extract m shift src=a) (f : extract m shift dst=b) : Good s b := by
  obtain ⟨hk,σ,hσ⟩ := h
  have hb : Bound b U := by
    intro i
    rw [←f,extract,digit_and]
    exact Nat.le_trans Nat.and_le_right ((hw.bound i).trans (by decide))
  refine ⟨hb,?_⟩
  intro A _ hp x ho
  have hv : dot (s.basis x) b s.dim=dot (s.basis x) a s.dim*evalMKey x s.n 0 k := by
    rw [dot_sum,dot_sum,Finset.sum_mul]
    rw [←Equiv.sum_comp σ (fun j => (digit b j:A)*s.basis x j)]
    refine Finset.sum_congr rfl ?_
    intro i _
    obtain ⟨dig,key⟩ := hσ i
    rw [←e,←f,slot hw lim _ _ (σ i).isLt,slot hw lim _ _ i.isLt,dig]
    by_cases hz : digit src i=0
    · simp only [hz,Nat.zero_div,Nat.zero_mod,Nat.cast_zero,zero_mul]
    · unfold Scheme.basis
      rw [key hz,evalMKey_add_of_le x (by decide : 16+15 ≤ 31) _ _ _ _
        (r.cells i i.isLt) hk,mul_assoc]
  rw [hv,ha.2 hp x ho,zero_mul]

#print axioms window
#print axioms slot
#print axioms follow
#print axioms recover
end MultiplicationBudget.BReflection.TransferWide.Packet.AffineBundle
