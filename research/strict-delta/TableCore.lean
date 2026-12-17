import Init

/-!
Checks for Sections 2.4, 3.2 and 3.3 of tu-feasibility.md.
Uses only Lean's Init. Theorems concern local implications, not a
formalization of the TU or directed wall theorems.
-/

namespace PortTransfer

/- In a three-port conformal decomposition one direction has a unique
   source or a unique sink. Up to permutation and sign, a step is
   (a,b,-a-b), with a,b natural and a+b at most one. -/
abbrev Pair := Nat × Nat

def first : List Pair → Nat
  | [] => 0
  | (a, _) :: xs => a + first xs

def second : List Pair → Nat
  | [] => 0
  | (_, b) :: xs => b + second xs

inductive Selection : List Pair → Nat → Nat → Prop where
  | empty : Selection [] 0 0
  | skip {xs i j} (p : Pair) : Selection xs i j → Selection (p :: xs) i j
  | take {xs i j} (a b : Nat) : Selection xs i j →
      Selection ((a, b) :: xs) (a+i) (b+j)

theorem every_intermediate (xs : List Pair)
    (step : ∀ p ∈ xs, p.1 + p.2 ≤ 1) (i j : Nat)
    (hi : i ≤ first xs) (hj : j ≤ second xs) :
    Selection xs i j := by
  induction xs generalizing i j with
  | nil =>
    simp [first, second] at hi hj
    subst i; subst j
    exact Selection.empty
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have small : a + b ≤ 1 := step (a, b) (by simp)
    have rest : ∀ p ∈ xs, p.1 + p.2 ≤ 1 := by
      intro p hp
      exact step p (by simp [hp])
    simp only [first, second] at hi hj
    by_cases h : i ≤ first xs ∧ j ≤ second xs
    · exact Selection.skip (a,b) (ih rest i j h.1 h.2)
    · have sub := ih rest (i-a) (j-b) (by omega) (by omega)
      have sel := Selection.take a b sub
      have ia : a + (i-a) = i := by omega
      have jb : b + (j-b) = j := by omega
      rw [ia, jb] at sel
      exact sel

variable {I L : Type} [Zero L] [Add L]
abbrev Disp (I : Type) := I → Int

def nilD : Disp I := fun _ => 0
def plus (x y : Disp I) : Disp I := fun i => x i + y i

def Between (x y z : Disp I) : Prop :=
  ∀ i, (x i ≤ z i ∧ z i ≤ y i) ∨ (y i ≤ z i ∧ z i ≤ x i)

/- F is expressed in deviations from the reference, including its label,
   after projection to a quotient group. 'legal' includes having zero
   total displacement. The exchange law gives the two labels. -/
structure Table (I L : Type) [Zero L] [Add L] where
  legal : Disp I → Prop
  F : Disp I → L → Prop
  legalZero : legal nilD
  baseline : F nilD 0
  unique : ∀ a, F nilD a → a = 0
  exchange : ∀ x y z w a b, F x a → F y b → legal z → Between x y z →
    (∀ i, z i + w i = x i + y i) → ∃ c d, F z c ∧ F w d ∧ c + d = a + b

variable (T : Table I L)

theorem merge_zero (left : ∀ a : L, 0 + a = a)
    (x y : Disp I) (a b : L) (hx : T.F x a) (hy : T.F y b)
    (hxy : Between x y nilD) : T.F (plus x y) (a + b) := by
  obtain ⟨c, d, hc, hd, he⟩ :=
    T.exchange x y nilD (plus x y) a b hx hy T.legalZero hxy
      (by intro i; simp [nilD, plus])
  rw [T.unique c hc, left] at he
  rw [← he]
  exact hd

abbrev Entry (I L : Type) := Disp I × L

def displacement : List (Entry I L) → Disp I
  | [] => nilD
  | x :: xs => plus x.1 (displacement xs)

def gain : List (Entry I L) → L
  | [] => 0
  | x :: xs => x.2 + gain xs

def load (s : Int) (i : I) : List (Entry I L) → Int
  | [] => 0
  | x :: xs => (if 0 < s * x.1 i then s * x.1 i else 0) + load s i xs

omit [Zero L] [Add L] in
theorem load_nonnegative (s : Int) (i : I) (xs : List (Entry I L)) :
    0 ≤ load s i xs := by
  induction xs with
  | nil => simp [load]
  | cons x xs ih => simp only [load]; split <;> omega

omit [Zero L] [Add L] in
theorem signed_load (i : I) (xs : List (Entry I L)) :
    displacement xs i = load 1 i xs - load (-1) i xs := by
  induction xs with
  | nil => simp [displacement, nilD, load]
  | cons x xs ih =>
    simp only [displacement, plus, load, Int.one_mul, Int.neg_mul, ih]
    split <;> split <;> omega

def Capacity (xs : List (Entry I L)) : Prop :=
  ∀ i, load 1 i xs ≤ 1 ∧ load (-1) i xs ≤ 1

/- A vertex-disjoint cycle collection uses each port at most once as
   an internal tail and once as an internal head. This is the only
   capacity hypothesis needed by the forward implication. -/
theorem simultaneous (left : ∀ a : L, 0 + a = a) (xs : List (Entry I L))
    (valid : ∀ p ∈ xs, T.F p.1 p.2) (cap : Capacity xs) :
    T.F (displacement xs) (gain xs) := by
  induction xs with
  | nil => exact T.baseline
  | cons p xs ih =>
    have tail_ok : ∀ x ∈ xs, T.F x.1 x.2 := by
      intro x hx
      exact valid x (by simp [hx])
    have tail_cap : Capacity xs := by
      intro i
      have hc := cap i
      simp only [load, Int.one_mul, Int.neg_mul] at hc
      split at hc <;> split at hc <;> omega
    have bet : Between p.1 (displacement xs) nilD := by
      intro i
      have hc := cap i
      have hp := load_nonnegative 1 i xs
      have hn := load_nonnegative (-1) i xs
      have hs := signed_load i xs
      simp only [nilD]
      simp only [load, Int.one_mul, Int.neg_mul] at hc
      split at hc <;> split at hc <;> omega
    exact merge_zero T left p.1 (displacement xs) p.2 (gain xs)
      (valid p (by simp)) (ih tail_ok tail_cap) bet

/- Reverse direction. The potential represents the projected value
   modulo the subgroup generated by surviving cycles. The input
   sequence consists of conformal steps, with no disjointness needed. -/
def total : List (Disp I) → Disp I
  | [] => nilD
  | x :: xs => plus x (total xs)

inductive Conformal (allowed : Disp I → Prop) : List (Disp I) → Prop where
  | empty : Conformal allowed []
  | step {x xs} : allowed x →
      (∀ i, (0 ≤ x i ∧ 0 ≤ total xs i) ∨ (x i ≤ 0 ∧ total xs i ≤ 0)) →
      Conformal allowed xs → Conformal allowed (x :: xs)

theorem potential_recovery (left : ∀ a : L, 0 + a = a)
    (allowed : Disp I → Prop) (legal : ∀ x, allowed x → T.legal x)
    (pot : Disp I → L) (p0 : pot nilD = 0)
    (add : ∀ x y, pot (plus x y) = pot x + pot y)
    (one : ∀ x a, allowed x → T.F x a → a = pot x)
    (xs : List (Disp I)) (hc : Conformal allowed xs)
    (a : L) (ha : T.F (total xs) a) : a = pot (total xs) := by
  induction hc generalizing a with
  | empty =>
    exact (T.unique a ha).trans p0.symm
  | @step x xs ok signs _ ih =>
    have bet : Between nilD (plus x (total xs)) x := by
      intro i
      have h := signs i
      simp only [nilD, plus]
      omega
    obtain ⟨c,d,hc,hd,h⟩ :=
      T.exchange nilD (plus x (total xs)) x (total xs) 0 a T.baseline ha
        (legal x ok) bet (by intro i; simp [nilD, plus])
    rw [left, one x c ok hc, ih d hd] at h
    simp only [total, add]
    exact h.symm

/- Reserving complete offsets. No choice about primality is needed. -/
def Stabilizes (S : L → Prop) (d : L) : Prop := ∀ a, S (a+d) ↔ S a

theorem can_correct (left : ∀ a : L, 0 + a = a) (S : L → Prop)
    (base : S 0) (d : L) (h : Stabilizes S d) : S d := by
  have u := (h 0).mpr base
  rw [left] at u
  exact u


/- At a cographic center distances are differences of potentials.
   The two differences at pointwise min/max are intermediate, and have
   the same sum. No assumption of affine label functions is required. -/
def smaller (a b : Int) := if a ≤ b then a else b
def larger (a b : Int) := if a ≤ b then b else a

theorem tension_pair (a b c d : Int) :
    let u := smaller a c - smaller b d
    let v := larger a c - larger b d
    ((a-b ≤ u ∧ u ≤ c-d) ∨ (c-d ≤ u ∧ u ≤ a-b)) ∧
    ((a-b ≤ v ∧ v ≤ c-d) ∨ (c-d ≤ v ∧ v ≤ a-b)) ∧
    u + v = (a-b)+(c-d) := by
  simp only [smaller, larger]
  split <;> split <;> omega

def cap (X Y : I → Prop) : I → Prop := fun i => X i ∧ Y i
def cup (X Y : I → Prop) : I → Prop := fun i => X i ∨ Y i

/- U is a feasible unit change and a is one of its label increments. -/
structure UnitSystem (I L : Type) [Zero L] [Add L] where
  A : (I → Prop) → L → Prop
  atEmpty : A (fun _ => False) 0
  exchange : ∀ X Y a b, A X a → A Y b →
    ∃ c d, A (cap X Y) c ∧ A (cup X Y) d ∧ c + d = a + b

variable (U : UnitSystem I L)

def Smallest (X : I → Prop) : Prop :=
  ∀ Y, (∀ i, Y i → X i) → (∃ i, X i ∧ ¬ Y i) → ∀ a, U.A Y a → a = 0

def unionSet : List ((I → Prop) × L) → I → Prop
  | [] => fun _ => False
  | x :: xs => cup x.1 (unionSet xs)

def labelSum : List ((I → Prop) × L) → L
  | [] => 0
  | x :: xs => x.2 + labelSum xs

inductive PrivateFamily : List ((I → Prop) × L) → Prop where
  | nil : PrivateFamily []
  | cons {X a xs} : U.A X a → Smallest U X →
      (∃ i, X i ∧ ¬ unionSet xs i) → PrivateFamily xs →
      PrivateFamily ((X,a) :: xs)

theorem sum_on_union (left : ∀ a : L, 0 + a = a)
    (xs : List ((I → Prop) × L)) (h : PrivateFamily U xs) :
    U.A (unionSet xs) (labelSum xs) := by
  induction h with
  | nil => exact U.atEmpty
  | @cons X a xs ok small privatePoint _ ih =>
    obtain ⟨c, d, hc, hd, he⟩ := U.exchange X (unionSet xs) a (labelSum xs) ok ih
    obtain ⟨i, hi, outside⟩ := privatePoint
    have hc0 := small (cap X (unionSet xs)) (fun _ h => h.1)
      ⟨i, hi, fun h => outside h.2⟩ c hc
    rw [hc0, left] at he
    rw [he] at hd
    exact hd

/- Marker-tree surgery on a three-edge cut.
   Coordinates of a triangle are equal modulo a common constant
   exactly if their cyclic differences agree. -/
theorem triangle_coordinates (a b c x y z : Int) :
    (a-b = x-y ∧ b-c = y-z ∧ c-a = z-x) ↔
    (∃ k : Int, a=x+k ∧ b=y+k ∧ c=z+k) := by
  constructor
  · intro h; exact ⟨a-x, by omega, by omega, by omega⟩
  · rintro ⟨k, h⟩; omega


end PortTransfer

#print axioms PortTransfer.every_intermediate
#print axioms PortTransfer.merge_zero
#print axioms PortTransfer.simultaneous
#print axioms PortTransfer.potential_recovery
#print axioms PortTransfer.can_correct
#print axioms PortTransfer.tension_pair
#print axioms PortTransfer.sum_on_union
#print axioms PortTransfer.triangle_coordinates
