import Leading

/-!
Soundness of the local exchange and Boolean propagation rules in
bundle/conflicts.py. The proof works for arbitrary finite losing sides
and any order of inference. It does not assume the answer exists.
-/

namespace PairClosure
open Leading

variable {E V : Type}

def inside (s m : List E) := ∀ e ∈ s, e ∈ m

theorem splitOff (s m : List E) (nd : s.Nodup) (sub : inside s m) :
    ∃ t, m.Perm (s ++ t) := by
  classical
  induction s generalizing m with
  | nil => exact ⟨m, List.Perm.refl _⟩
  | cons a s ih =>
    obtain ⟨notMem, rest⟩ := List.nodup_cons.mp nd
    have ha : a ∈ m := sub a (by simp)
    have small : inside s (m.erase a) := by
      intro e he
      have ne : e ≠ a := by
        intro eq
        apply notMem
        exact eq ▸ he
      exact (List.mem_erase_of_ne ne).mpr (sub e (by simp [he]))
    obtain ⟨t, ht⟩ := ih _ rest small
    exact ⟨t, (List.perm_cons_erase ha).trans (ht.cons a)⟩

theorem joined (w : E → Nat) (s t : List E) :
    total w (s ++ t) = total w s + total w t := by
  simp only [total, List.map_append, List.sum_append]

/-- Equal total incidence permits a replacement even when the number of
edges in the price comparison is unbounded. -/
def loses (inc : V → E → Nat) (red price : E → Nat) (s : List E) :=
  s.Nodup ∧ ∃ d : List E, (∀ v, total (inc v) s = total (inc v) d) ∧
    total red s = total red d ∧ total price d < total price s

theorem cannotLose {inc : V → E → Nat} {red price : E → Nat} {r : Nat}
    {m s : List E} (opt : cheapest inc red price r m)
    (bad : loses inc red price s) : ¬ inside s m := by
  intro sub
  obtain ⟨nd, d, eqv, eqr, cheaper⟩ := bad
  obtain ⟨t, ht⟩ := splitOff s m nd sub
  have validNew : valid inc red r (d ++ t) := by
    constructor
    · rw [joined, ← eqr, ← joined, ← permTotal red ht]
      exact opt.1.1
    · intro v
      rw [joined, ← eqv v, ← joined, ← permTotal (inc v) ht]
      exact opt.1.2 v
  have best := opt.2 _ validNew
  rw [permTotal price ht, joined, joined] at best
  omega

theorem hitVertex (w : E → Nat) (m : List E) (positive : 0 < total w m) :
    ∃ e, w e ≠ 0 ∧ e ∈ m := by
  induction m with
  | nil => simp [total] at positive
  | cons a m ih =>
    by_cases h : w a = 0
    · have pos : 0 < total w m := by simpa [total, h] using positive
      obtain ⟨e, he, hm⟩ := ih pos
      exact ⟨e, he, List.mem_cons_of_mem _ hm⟩
    · exact ⟨a, h, by simp⟩

/-- A finite derivation under the two assumptions i and j.
The last two rules use a previous contradiction in either order,
under a completely different pair of assumptions. -/
inductive Forces (touch : V → E → Prop) (banned : List E → Prop) :
    E → E → E → Bool → Prop
  | left (i j) : Forces touch banned i j i true
  | right (i j) : Forces touch banned i j j true
  | last {i j e v} (rest : ∀ a, touch v a → a ≠ e →
      Forces touch banned i j a false) : Forces touch banned i j e true
  | block {i j e s} (bad : banned s) (rest : ∀ a ∈ s, a ≠ e →
      Forces touch banned i j a true) : Forces touch banned i j e false
  | learn {i j a b z}
      (y : Forces touch banned a b z true) (n : Forces touch banned a b z false)
      (ha : Forces touch banned i j a true) : Forces touch banned i j b false
  | reverse {i j a b z}
      (y : Forces touch banned a b z true) (n : Forces touch banned a b z false)
      (hb : Forces touch banned i j b true) : Forces touch banned i j a false

theorem sound {touch : V → E → Prop} {banned : List E → Prop} (m : List E)
    (coverage : ∀ v, ∃ e, touch v e ∧ e ∈ m)
    (avoid : ∀ s, banned s → ¬ inside s m)
    {i j e : E} {b : Bool} (pf : Forces touch banned i j e b) :
    i ∈ m → j ∈ m → (if b then e ∈ m else e ∉ m) := by
  induction pf with
  | left => exact fun hi _ => hi
  | right => exact fun _ hj => hj
  | @last i j e v _ ih =>
    intro hi hj
    obtain ⟨a, ha, hm⟩ := coverage v
    by_cases eq : a = e
    · exact eq ▸ hm
    · exact False.elim (ih a ha eq hi hj hm)
  | @block i j e s bad _ ih =>
    intro hi hj he
    apply avoid s bad
    intro a ha
    by_cases eq : a = e
    · exact eq.symm ▸ he
    · exact ih a ha eq hi hj
  | learn _ _ _ iy inn ia =>
    intro hi hj hb
    exact inn (ia hi hj) hb (iy (ia hi hj) hb)
  | reverse _ _ _ iy inn ib =>
    intro hi hj ha
    exact inn ha (ib hi hj) (iy ha (ib hi hj))

def collision (inc : V → E → Nat) (s : List E) :=
  s.Nodup ∧ ∃ v, 1 < total (inc v) s

theorem noCollision {inc : V → E → Nat} {red : E → Nat} {r : Nat}
    {m s : List E} (ok : valid inc red r m)
    (bad : collision inc s) : ¬ inside s m := by
  intro sub
  obtain ⟨nd, v, many⟩ := bad
  obtain ⟨t, ht⟩ := splitOff s m nd sub
  have one := ok.2 v
  rw [permTotal (inc v) ht, joined] at one
  omega

def exceeds (red : E → Nat) (r : Nat) (s : List E) :=
  s.Nodup ∧ r < total red s

theorem noExcess {inc : V → E → Nat} {red : E → Nat} {r : Nat}
    {m s : List E} (ok : valid inc red r m)
    (bad : exceeds red r s) : ¬ inside s m := by
  intro sub
  obtain ⟨nd, many⟩ := bad
  obtain ⟨t, ht⟩ := splitOff s m nd sub
  have one := ok.1
  rw [permTotal red ht, joined] at one
  omega

variable (inc : V → E → Nat) (red price : E → Nat) (r : Nat)

/-- Additional input clauses, such as a blue budget, must be valid
on every cheapest target matching. -/
def seeds (extra : List E → Prop) (s : List E) :=
  loses inc red price s ∨ collision inc s ∨ exceeds red r s ∨ extra s

def natural (extra : List E → Prop) :=
  Forces (fun v e => inc v e ≠ 0) (seeds inc red price r extra)

theorem deletePair {extra : List E → Prop} {i j e : E}
    (correct : ∀ m, cheapest inc red price r m → ∀ s, extra s → ¬ inside s m)
    (pos : natural inc red price r extra i j e true)
    (neg : natural inc red price r extra i j e false) :
    ∀ m, cheapest inc red price r m → ¬ (i ∈ m ∧ j ∈ m) := by
  intro m opt pair
  have cover : ∀ v, ∃ e, inc v e ≠ 0 ∧ e ∈ m := by
    intro v
    exact hitVertex (inc v) m (by rw [opt.1.2 v]; decide)
  have safe : ∀ s, seeds inc red price r extra s → ¬ inside s m := by
    intro s bad
    rcases bad with a | a | a | a
    · exact cannotLose opt a
    · exact noCollision opt.1 a
    · exact noExcess opt.1 a
    · exact correct m opt s a
  exact sound m cover safe neg pair.1 pair.2 (sound m cover safe pos pair.1 pair.2)

end PairClosure

#print axioms PairClosure.splitOff
#print axioms PairClosure.joined
#print axioms PairClosure.cannotLose
#print axioms PairClosure.hitVertex
#print axioms PairClosure.sound
#print axioms PairClosure.noCollision
#print axioms PairClosure.noExcess
#print axioms PairClosure.deletePair
