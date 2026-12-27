module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace MultiplicationBudget.BReflection.TransferWide

def strictPair (m c : ℕ) : ℕ × ℕ :=
  match m with
  | 0 =>
    match c with
    | 0 => (0, 0)
    | c' + 1 => (0, c' + 1)
  | m' + 1 =>
    match c with
    | 0 => (m' + 1, 0)
    | c' + 1 => (m' + 1, c' + 1)

lemma strictPair_eq (m c : ℕ) : strictPair m c = (m, c) := by
  cases m <;> cases c <;> rfl

def unpackSPoly : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, raw =>
    match raw with
    | 0 => []
    | r' + 1 =>
      strictPair (((r' + 1) / 16384) % 73786976294838206464) ((r' + 1) % 16384) ::
        unpackSPoly fuel ((r' + 1) / 1208925819614629174706176)

def evalMKey {A : Type*} [CommRing A] (x : ℕ → A) : ℕ → ℕ → ℕ → A
  | 0, _, _ => 1
  | k + 1, idx, mk => (x idx) ^ (mk % 32) * evalMKey x k (idx + 1) (mk / 32)

def mkeyExpsLe : ℕ → ℕ → ℕ → Bool
  | 0, _, mk => Nat.beq mk 0
  | k + 1, d, mk => Nat.ble (mk % 32) d && mkeyExpsLe k d (mk / 32)

def allExpsLe (n d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (mk, _) :: rest => mkeyExpsLe n d mk && allExpsLe n d rest

lemma evalMKey_zero {A : Type*} [CommRing A] (x : ℕ → A) :
    ∀ (k idx : ℕ), evalMKey x k idx 0 = 1
  | 0, _ => rfl
  | k + 1, idx => by
    simp only [evalMKey, Nat.zero_mod, pow_zero, Nat.zero_div, one_mul]
    exact evalMKey_zero x k (idx + 1)

lemma evalMKey_add_of_le {A : Type*} [CommRing A] (x : ℕ → A) {d1 d2 : ℕ} (hd : d1 + d2 ≤ 31) :
    ∀ (k idx mk1 mk2 : ℕ), mkeyExpsLe k d1 mk1 = true → mkeyExpsLe k d2 mk2 = true →
      evalMKey x k idx (mk1 + mk2) = evalMKey x k idx mk1 * evalMKey x k idx mk2
  | 0, _, _, _, _, _ => by simp only [evalMKey, mul_one]
  | k + 1, idx, mk1, mk2, h1, h2 => by
    dsimp only [mkeyExpsLe] at h1 h2
    rw [Bool.and_eq_true, Nat.ble_eq] at h1 h2
    have hmod : (mk1 + mk2) % 32 = mk1 % 32 + mk2 % 32 := by omega
    have hdiv : (mk1 + mk2) / 32 = mk1 / 32 + mk2 / 32 := by omega
    simp only [evalMKey, hmod, hdiv, pow_add,
      evalMKey_add_of_le x hd k (idx + 1) _ _ h1.2 h2.2]
    ring

def evalSPoly {A : Type*} [CommRing A] (n : ℕ) (x : ℕ → A) : List (ℕ × ℕ) → A
  | [] => 0
  | (mk, c) :: rest => (c : A) * evalMKey x n 0 mk + evalSPoly n x rest

lemma evalSPoly_append {A : Type*} [CommRing A] (n : ℕ) (x : ℕ → A) :
    ∀ (xs ys : List (ℕ × ℕ)),
      evalSPoly n x (xs ++ ys) = evalSPoly n x xs + evalSPoly n x ys
  | [], ys => by simp [evalSPoly]
  | (m, c) :: xs, ys => by
    simp only [List.cons_append, evalSPoly, evalSPoly_append n x xs ys]
    ring

lemma nat_mod_cast_eq {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0) (m : ℕ) :
    ((m % p : ℕ) : A) = (m : A) := by
  have hdiv := (Nat.div_add_mod m p).symm
  have hcast : (m : A) = (p : A) * ((m / p : ℕ) : A) + ((m % p : ℕ) : A) := by
    have h1 := congrArg (Nat.cast : ℕ → A) hdiv
    push_cast at h1
    exact h1
  rw [hp, zero_mul, zero_add] at hcast
  exact hcast.symm

def spolyMergeModAux (p : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, (m1, c1) :: xs, (m2, c2) :: ys =>
    if Nat.blt m1 m2 then
      (m1, c1) :: spolyMergeModAux p fuel xs ((m2, c2) :: ys)
    else if Nat.blt m2 m1 then
      (m2, c2) :: spolyMergeModAux p fuel ((m1, c1) :: xs) ys
    else
      match (c1 + c2) % p with
      | 0 => spolyMergeModAux p fuel xs ys
      | s + 1 => (m1, s + 1) :: spolyMergeModAux p fuel xs ys

lemma evalSPoly_mergeModAux {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n : ℕ) (x : ℕ → A) :
    ∀ (fuel : ℕ) (xs ys : List (ℕ × ℕ)),
      evalSPoly n x (spolyMergeModAux p fuel xs ys) = evalSPoly n x xs + evalSPoly n x ys
  | 0, xs, ys => evalSPoly_append n x xs ys
  | _ + 1, [], ys => by simp [spolyMergeModAux, evalSPoly]
  | _ + 1, (m1, c1) :: xs, [] => by simp [spolyMergeModAux, evalSPoly]
  | fuel + 1, (m1, c1) :: xs, (m2, c2) :: ys => by
    dsimp only [spolyMergeModAux]
    by_cases h1 : Nat.blt m1 m2 = true
    · simp only [h1, ↓reduceIte, evalSPoly,
        evalSPoly_mergeModAux hp n x fuel xs ((m2, c2) :: ys)]
      ring
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : Nat.blt m2 m1 = true
      · simp only [h2, ↓reduceIte, evalSPoly,
          evalSPoly_mergeModAux hp n x fuel ((m1, c1) :: xs) ys]
        ring
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hm : m1 = m2 := by
          rw [Nat.blt_eq, not_lt] at h1 h2
          omega
        subst hm
        have hcs : (((c1 + c2) % p : ℕ) : A) = (c1 : A) + (c2 : A) := by
          rw [nat_mod_cast_eq hp (c1 + c2), Nat.cast_add]
        cases hs : (c1 + c2) % p with
        | zero =>
          simp only [evalSPoly_mergeModAux hp n x fuel xs ys, evalSPoly]
          have h0 : (c1 : A) + (c2 : A) = 0 := by
            rw [← hcs, hs, Nat.cast_zero]
          calc evalSPoly n x xs + evalSPoly n x ys
              = ((c1 : A) + (c2 : A)) * evalMKey x n 0 m1 +
                  (evalSPoly n x xs + evalSPoly n x ys) := by rw [h0, zero_mul, zero_add]
            _ = _ := by ring
        | succ s =>
          rw [hs] at hcs
          simp only [evalSPoly, evalSPoly_mergeModAux hp n x fuel xs ys, hcs]
          ring

def mergePairsMod (p mFuel : ℕ) : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => spolyMergeModAux p mFuel x y :: mergePairsMod p mFuel rest

lemma evalSPoly_mergePairsMod {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n mFuel : ℕ) (x : ℕ → A) :
    ∀ (ls : List (List (ℕ × ℕ))),
      ((mergePairsMod p mFuel ls).map (evalSPoly n x)).sum = (ls.map (evalSPoly n x)).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [mergePairsMod, List.map_cons, List.sum_cons,
      evalSPoly_mergeModAux hp n x mFuel a b, evalSPoly_mergePairsMod hp n mFuel x rest]
    ring

def mergeAllMod (p mFuel : ℕ) : ℕ → List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | _, [] => []
  | _, [x] => x
  | 0, x :: y :: rest => (x :: y :: rest).foldl (spolyMergeModAux p mFuel) []
  | fuel + 1, x :: y :: rest => mergeAllMod p mFuel fuel (mergePairsMod p mFuel (x :: y :: rest))

lemma evalSPoly_foldl_merge {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n mFuel : ℕ) (x : ℕ → A) :
    ∀ (ls : List (List (ℕ × ℕ))) (acc : List (ℕ × ℕ)),
      evalSPoly n x (ls.foldl (spolyMergeModAux p mFuel) acc) =
        evalSPoly n x acc + (ls.map (evalSPoly n x)).sum
  | [], acc => by simp
  | a :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      evalSPoly_foldl_merge hp n mFuel x rest (spolyMergeModAux p mFuel acc a),
      evalSPoly_mergeModAux hp n x mFuel acc a]
    ring

lemma evalSPoly_mergeAllMod {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n mFuel : ℕ) (x : ℕ → A) :
    ∀ (fuel : ℕ) (ls : List (List (ℕ × ℕ))),
      evalSPoly n x (mergeAllMod p mFuel fuel ls) = (ls.map (evalSPoly n x)).sum
  | _, [] => by simp [mergeAllMod, evalSPoly]
  | _, [a] => by simp [mergeAllMod]
  | 0, a :: b :: rest => by
    simp only [mergeAllMod, evalSPoly_foldl_merge hp n mFuel x (a :: b :: rest) [],
      evalSPoly, zero_add]
  | fuel + 1, a :: b :: rest => by
    rw [mergeAllMod, evalSPoly_mergeAllMod hp n mFuel x fuel,
      evalSPoly_mergePairsMod hp n mFuel x]

def mulTermFast (p mc cc : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (mp, cp) :: rest =>
    match (cc * cp) % p with
    | 0 => mulTermFast p mc cc rest
    | prod + 1 => strictPair (mc + mp) (prod + 1) :: mulTermFast p mc cc rest

lemma evalSPoly_mulTermFast {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n : ℕ) (x : ℕ → A) {d1 d2 : ℕ} (hd : d1 + d2 ≤ 31)
    {mc : ℕ} (hmc : mkeyExpsLe n d1 mc = true) (cc : ℕ) :
    ∀ (P : List (ℕ × ℕ)), allExpsLe n d2 P = true →
      evalSPoly n x (mulTermFast p mc cc P) = ((cc : A) * evalMKey x n 0 mc) * evalSPoly n x P
  | [], _ => by simp [mulTermFast, evalSPoly]
  | (mp, cp) :: rest, hP => by
    dsimp only [allExpsLe] at hP
    rw [Bool.and_eq_true] at hP
    dsimp only [mulTermFast]
    have ih := evalSPoly_mulTermFast hp n x hd hmc cc rest hP.2
    have hmk := evalMKey_add_of_le x hd n 0 mc mp hmc hP.1
    have hprod : (((cc * cp) % p : ℕ) : A) = (cc : A) * (cp : A) := by
      rw [nat_mod_cast_eq hp (cc * cp), Nat.cast_mul]
    cases hz : (cc * cp) % p with
    | zero =>
      simp only [ih, evalSPoly]
      have h0 : (cc : A) * (cp : A) = 0 := by
        rw [← hprod, hz, Nat.cast_zero]
      calc (cc : A) * evalMKey x n 0 mc * evalSPoly n x rest
          = ((cc : A) * (cp : A)) * (evalMKey x n 0 mc * evalMKey x n 0 mp) +
              (cc : A) * evalMKey x n 0 mc * evalSPoly n x rest := by
            rw [h0, zero_mul, zero_add]
        _ = _ := by ring
    | succ prod =>
      rw [hz] at hprod
      simp only [strictPair_eq, evalSPoly, ih, hmk, hprod]
      ring

def spolyMulRowsFast (p : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (mc, cc) :: cfs => mulTermFast p mc cc P :: spolyMulRowsFast p P cfs

lemma evalSPoly_mulRowsFast {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n : ℕ) (x : ℕ → A) {d1 d2 : ℕ} (hd : d1 + d2 ≤ 31)
    {P : List (ℕ × ℕ)} (hP : allExpsLe n d2 P = true) :
    ∀ (cf : List (ℕ × ℕ)), allExpsLe n d1 cf = true →
      ((spolyMulRowsFast p P cf).map (evalSPoly n x)).sum = evalSPoly n x cf * evalSPoly n x P
  | [], _ => by simp [spolyMulRowsFast, evalSPoly]
  | (mc, cc) :: cfs, hcf => by
    dsimp only [allExpsLe] at hcf
    rw [Bool.and_eq_true] at hcf
    simp only [spolyMulRowsFast, List.map_cons, List.sum_cons,
      evalSPoly_mulTermFast hp n x hd hcf.1 cc P hP,
      evalSPoly_mulRowsFast hp n x hd hP cfs hcf.2, evalSPoly]
    ring

def spolyMulBoundedMod (p n mFuel : ℕ) (cf P : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  if allExpsLe n 15 cf && allExpsLe n 16 P then
    some (mergeAllMod p mFuel 10 (spolyMulRowsFast p P cf))
  else none

lemma evalSPoly_mulBoundedMod {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n mFuel : ℕ) (x : ℕ → A) (cf P out : List (ℕ × ℕ))
    (h : spolyMulBoundedMod p n mFuel cf P = some out) :
    evalSPoly n x out = evalSPoly n x cf * evalSPoly n x P := by
  dsimp only [spolyMulBoundedMod] at h
  by_cases hg : (allExpsLe n 15 cf && allExpsLe n 16 P) = true
  · simp only [hg, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [Bool.and_eq_true] at hg
    rw [evalSPoly_mergeAllMod hp n mFuel x 10,
      evalSPoly_mulRowsFast hp n x (by decide : 15 + 16 ≤ 31) hg.2 cf hg.1]
  · simp [hg] at h

def spolyCombRows (p n uFuel mFuel : ℕ) (nodes : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) → Option (List (List (ℕ × ℕ)))
  | [] => some []
  | (idx, cfRaw) :: rest =>
    match nodes[idx]? with
    | none => none
    | some P =>
      match spolyMulBoundedMod p n mFuel (unpackSPoly uFuel cfRaw) P with
      | none => none
      | some prod =>
        match spolyCombRows p n uFuel mFuel nodes rest with
        | none => none
        | some tail => some (prod :: tail)

def spolyCombMod (p n uFuel mFuel : ℕ) (nodes : List (List (ℕ × ℕ)))
    (comb : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  match spolyCombRows p n uFuel mFuel nodes comb with
  | none => none
  | some rows => some (mergeAllMod p mFuel 10 rows)

lemma evalSPoly_combRows_zero {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel mFuel : ℕ) (x : ℕ → A) (nodes : List (List (ℕ × ℕ)))
    (hnodes : ∀ P ∈ nodes, evalSPoly n x P = 0) :
    ∀ (comb : List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))),
      spolyCombRows p n uFuel mFuel nodes comb = some rows →
      (rows.map (evalSPoly n x)).sum = 0
  | [], rows, h => by
    simp only [spolyCombRows, Option.some.injEq] at h
    subst h; rfl
  | (idx, cfRaw) :: rest, rows, h => by
    dsimp only [spolyCombRows] at h
    cases hn : nodes[idx]? with
    | none => simp [hn] at h
    | some P =>
      simp only [hn] at h
      cases hm : spolyMulBoundedMod p n mFuel (unpackSPoly uFuel cfRaw) P with
      | none => simp [hm] at h
      | some prod =>
        simp only [hm] at h
        cases hr : spolyCombRows p n uFuel mFuel nodes rest with
        | none => simp [hr] at h
        | some tail =>
          simp only [hr, Option.some.injEq] at h
          subst h
          simp only [List.map_cons, List.sum_cons,
            evalSPoly_mulBoundedMod hp n mFuel x _ P prod hm,
            hnodes P (List.mem_of_getElem? hn), mul_zero, zero_add]
          exact evalSPoly_combRows_zero hp n uFuel mFuel x nodes hnodes rest tail hr

lemma evalSPoly_combMod_zero {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel mFuel : ℕ) (x : ℕ → A) (nodes : List (List (ℕ × ℕ)))
    (hnodes : ∀ P ∈ nodes, evalSPoly n x P = 0)
    (comb : List (ℕ × ℕ)) (out : List (ℕ × ℕ))
    (h : spolyCombMod p n uFuel mFuel nodes comb = some out) :
    evalSPoly n x out = 0 := by
  dsimp only [spolyCombMod] at h
  cases hr : spolyCombRows p n uFuel mFuel nodes comb with
  | none => simp [hr] at h
  | some rows =>
    simp only [hr, Option.some.injEq] at h
    subst h
    rw [evalSPoly_mergeAllMod hp n mFuel x 10 rows,
      evalSPoly_combRows_zero hp n uFuel mFuel x nodes hnodes comb rows hr]

def stepDAGNode (nodes : List (List (ℕ × ℕ)))
    (newPoly : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) → Option (List (List (ℕ × ℕ)))
  | none => none
  | some out =>
    if out == newPoly then some (nodes ++ [newPoly])
    else none

def runDAGSteps (p n uFuel mFuel : ℕ) (nodes : List (List (ℕ × ℕ))) :
    List (ℕ × List (ℕ × ℕ)) → Option (List (List (ℕ × ℕ)))
  | [] => some nodes
  | (newRaw, comb) :: rest =>
    match stepDAGNode nodes (unpackSPoly uFuel newRaw)
        (spolyCombMod p n uFuel mFuel nodes comb) with
    | none => none
    | some nodes' => runDAGSteps p n uFuel mFuel nodes' rest

lemma runDAGSteps_zero {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel mFuel : ℕ) (x : ℕ → A) :
    ∀ (steps : List (ℕ × List (ℕ × ℕ))) (nodes finalNodes : List (List (ℕ × ℕ))),
      (∀ P ∈ nodes, evalSPoly n x P = 0) →
      runDAGSteps p n uFuel mFuel nodes steps = some finalNodes →
      (∀ P ∈ finalNodes, evalSPoly n x P = 0)
  | [], nodes, finalNodes, hnodes, hrun => by
    simp only [runDAGSteps, Option.some.injEq] at hrun
    subst hrun; exact hnodes
  | (newRaw, comb) :: rest, nodes, finalNodes, hnodes, hrun => by
    dsimp only [runDAGSteps, stepDAGNode] at hrun
    cases hc : spolyCombMod p n uFuel mFuel nodes comb with
    | none => simp [hc] at hrun
    | some out =>
      simp only [hc] at hrun
      by_cases heq : (out == unpackSPoly uFuel newRaw) = true
      · simp only [heq, ↓reduceIte] at hrun
        have hout_eq : out = unpackSPoly uFuel newRaw := eq_of_beq heq
        have hnew0 : evalSPoly n x (unpackSPoly uFuel newRaw) = 0 := by
          rw [← hout_eq]
          exact evalSPoly_combMod_zero hp n uFuel mFuel x nodes hnodes comb out hc
        apply runDAGSteps_zero hp n uFuel mFuel x rest
          (nodes ++ [unpackSPoly uFuel newRaw]) finalNodes _ hrun
        intro Q hQ
        rw [List.mem_append, List.mem_singleton] at hQ
        rcases hQ with hQ | rfl
        · exact hnodes Q hQ
        · exact hnew0
      · simp [heq] at hrun

def checkFinalTargets (p n uFuel mFuel : ℕ) (finalNodes : List (List (ℕ × ℕ))) :
    List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool
  | [] => true
  | (tgt, comb) :: rest =>
    match spolyCombMod p n uFuel mFuel finalNodes comb with
    | none => false
    | some out => (out == tgt) && checkFinalTargets p n uFuel mFuel finalNodes rest

def checkSystemDAG (p n uFuel : ℕ) (origRaws : List ℕ)
    (steps : List (ℕ × List (ℕ × ℕ)))
    (targets : List (List (ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  match runDAGSteps p n uFuel (uFuel * 4) (origRaws.map (unpackSPoly uFuel)) steps with
  | none => false
  | some finalNodes => checkFinalTargets p n uFuel (uFuel * 4) finalNodes targets

theorem systemDAG_targets_zero {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel : ℕ) (origRaws : List ℕ)
    (steps : List (ℕ × List (ℕ × ℕ)))
    (targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hcert : checkSystemDAG p n uFuel origRaws steps targets = true)
    (x : ℕ → A)
    (horig : ∀ raw ∈ origRaws, evalSPoly n x (unpackSPoly uFuel raw) = 0) :
    ∀ tc ∈ targets, evalSPoly n x tc.1 = 0 := by
  dsimp only [checkSystemDAG] at hcert
  cases hrun : runDAGSteps p n uFuel (uFuel * 4)
      (origRaws.map (unpackSPoly uFuel)) steps with
  | none => simp [hrun] at hcert
  | some finalNodes =>
    simp only [hrun] at hcert
    have hinit : ∀ P ∈ origRaws.map (unpackSPoly uFuel), evalSPoly n x P = 0 := by
      intro P hP
      rw [List.mem_map] at hP
      obtain ⟨raw, hraw, rfl⟩ := hP
      exact horig raw hraw
    have hfin := runDAGSteps_zero hp n uFuel (uFuel * 4) x steps _ finalNodes hinit hrun
    induction targets with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      rcases hd with ⟨tgt, comb⟩
      dsimp only [checkFinalTargets] at hcert
      cases hc : spolyCombMod p n uFuel (uFuel * 4) finalNodes comb with
      | none => simp [hc] at hcert
      | some out =>
        simp only [hc, Bool.and_eq_true] at hcert
        intro tc htc
        rw [List.mem_cons] at htc
        rcases htc with rfl | htl
        · rw [← eq_of_beq hcert.1]
          exact evalSPoly_combMod_zero hp n uFuel (uFuel * 4) x finalNodes hfin comb out hc
        · exact ih hcert.2 tc htl

theorem systemDAG_unit_eq_zero {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel : ℕ) (origRaws : List ℕ)
    (steps : List (ℕ × List (ℕ × ℕ)))
    (finalComb : List (ℕ × ℕ))
    (hcert : checkSystemDAG p n uFuel origRaws steps [([(0, 1)], finalComb)] = true)
    (x : ℕ → A)
    (horig : ∀ raw ∈ origRaws, evalSPoly n x (unpackSPoly uFuel raw) = 0) :
    (1 : A) = 0 := by
  have h0 := systemDAG_targets_zero hp n uFuel origRaws steps [([(0, 1)], finalComb)] hcert x horig
    ([(0, 1)], finalComb) (List.mem_singleton.mpr rfl)
  simpa [evalSPoly, evalMKey_zero] using h0

theorem systemDAG_unit_unsat {A : Type*} [CommRing A] [Nontrivial A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel : ℕ) (origRaws : List ℕ)
    (steps : List (ℕ × List (ℕ × ℕ)))
    (finalComb : List (ℕ × ℕ))
    (hcert : checkSystemDAG p n uFuel origRaws steps [([(0, 1)], finalComb)] = true)
    (x : ℕ → A)
    (horig : ∀ raw ∈ origRaws, evalSPoly n x (unpackSPoly uFuel raw) = 0) :
    False :=
  one_ne_zero (systemDAG_unit_eq_zero hp n uFuel origRaws steps finalComb hcert x horig)

noncomputable def mkeyToMvPolyAux (p n : ℕ) :
    ℕ → ℕ → ℕ → MvPolynomial (Fin n) (ZMod p)
  | 0, _, _ => 1
  | k + 1, idx, mk =>
    (if h : idx < n then (MvPolynomial.X ⟨idx, h⟩) ^ (mk % 32) else 1) *
      mkeyToMvPolyAux p n k (idx + 1) (mk / 32)

noncomputable def mkeyToMvPoly (p n mk : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  mkeyToMvPolyAux p n n 0 mk

noncomputable def spolyToMvPoly (p n : ℕ) : List (ℕ × ℕ) → MvPolynomial (Fin n) (ZMod p)
  | [] => 0
  | (mk, c) :: rest => (c : MvPolynomial (Fin n) (ZMod p)) * mkeyToMvPoly p n mk +
      spolyToMvPoly p n rest

lemma aeval_mkeyToMvPolyAux {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (n : ℕ) (x : ℕ → A) :
    ∀ (k idx : ℕ), idx + k ≤ n → ∀ (mk : ℕ),
      MvPolynomial.aeval (fun i : Fin n => x i.val) (mkeyToMvPolyAux p n k idx mk) =
        evalMKey x k idx mk
  | 0, _, _, _ => by simp [mkeyToMvPolyAux, evalMKey]
  | k + 1, idx, hle, mk => by
    have hlt : idx < n := by omega
    have hle' : (idx + 1) + k ≤ n := by omega
    simp only [mkeyToMvPolyAux, evalMKey, hlt, ↓reduceDIte, map_mul, map_pow,
      MvPolynomial.aeval_X, aeval_mkeyToMvPolyAux n x k (idx + 1) hle' (mk / 32)]

lemma aeval_mkeyToMvPoly {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (n : ℕ) (x : ℕ → A) (mk : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => x i.val) (mkeyToMvPoly p n mk) =
      evalMKey x n 0 mk :=
  aeval_mkeyToMvPolyAux n x n 0 (by omega) mk

lemma aeval_spolyToMvPoly {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (n : ℕ) (x : ℕ → A) :
    ∀ (sp : List (ℕ × ℕ)),
      MvPolynomial.aeval (fun i : Fin n => x i.val) (spolyToMvPoly p n sp) =
        evalSPoly n x sp
  | [] => by simp [spolyToMvPoly, evalSPoly]
  | (mk, c) :: rest => by
    simp only [spolyToMvPoly, evalSPoly, map_add, map_mul, map_natCast,
      aeval_mkeyToMvPoly n x mk, aeval_spolyToMvPoly n x rest]

theorem systemDAG_one_mem_ideal (p n uFuel : ℕ) [NeZero p]
    (origRaws : List ℕ)
    (steps : List (ℕ × List (ℕ × ℕ)))
    (finalComb : List (ℕ × ℕ))
    (hcert : checkSystemDAG p n uFuel origRaws steps [([(0, 1)], finalComb)] = true) :
    (1 : MvPolynomial (Fin n) (ZMod p)) ∈
      Ideal.span {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)} := by
  let S : Set (MvPolynomial (Fin n) (ZMod p)) :=
    {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)}
  let I : Ideal (MvPolynomial (Fin n) (ZMod p)) := Ideal.span S
  let Q := MvPolynomial (Fin n) (ZMod p) ⧸ I
  let xQ : ℕ → Q := fun i =>
    if hi : i < n then Ideal.Quotient.mk I (MvPolynomial.X ⟨i, hi⟩) else 0
  have hpQ : (p : Q) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) Q), ZMod.natCast_self, map_zero]
  have hxQ : (fun i : Fin n => xQ i.val) =
      fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i) := by
    funext i; simp [xQ, i.isLt]
  have haev : MvPolynomial.aeval (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ (ZMod p) I := by
    ext i; simp
  have horigQ : ∀ raw ∈ origRaws, evalSPoly n xQ (unpackSPoly uFuel raw) = 0 := by
    intro raw hraw
    rw [← aeval_spolyToMvPoly (p := p) n xQ, hxQ, haev]
    change Ideal.Quotient.mk I (spolyToMvPoly p n (unpackSPoly uFuel raw)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨raw, hraw, rfl⟩
  have h10 : (1 : Q) = 0 :=
    systemDAG_unit_eq_zero hpQ n uFuel origRaws steps finalComb hcert xQ horigQ
  exact Ideal.Quotient.eq_zero_iff_mem.mp h10

theorem systemDAG_vars_mem_ideal (p n uFuel : ℕ) [NeZero p]
    (origRaws : List ℕ)
    (steps : List (ℕ × List (ℕ × ℕ)))
    (targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hcert : checkSystemDAG p n uFuel origRaws steps targets = true) :
    ∀ tc ∈ targets,
      spolyToMvPoly p n tc.1 ∈
        Ideal.span {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)} := by
  let S : Set (MvPolynomial (Fin n) (ZMod p)) :=
    {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)}
  let I : Ideal (MvPolynomial (Fin n) (ZMod p)) := Ideal.span S
  let Q := MvPolynomial (Fin n) (ZMod p) ⧸ I
  let xQ : ℕ → Q := fun i =>
    if hi : i < n then Ideal.Quotient.mk I (MvPolynomial.X ⟨i, hi⟩) else 0
  have hpQ : (p : Q) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) Q), ZMod.natCast_self, map_zero]
  have hxQ : (fun i : Fin n => xQ i.val) =
      fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i) := by
    funext i; simp [xQ, i.isLt]
  have haev : MvPolynomial.aeval (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ (ZMod p) I := by
    ext i; simp
  have horigQ : ∀ raw ∈ origRaws, evalSPoly n xQ (unpackSPoly uFuel raw) = 0 := by
    intro raw hraw
    rw [← aeval_spolyToMvPoly (p := p) n xQ, hxQ, haev]
    change Ideal.Quotient.mk I (spolyToMvPoly p n (unpackSPoly uFuel raw)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨raw, hraw, rfl⟩
  have htgt := systemDAG_targets_zero hpQ n uFuel origRaws steps targets hcert xQ horigQ
  intro tc htc
  have h0 := htgt tc htc
  rw [← aeval_spolyToMvPoly (p := p) n xQ, hxQ, haev] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

end MultiplicationBudget.BReflection.TransferWide
