import Init

/-!
Core correctness statements for the leading-price test in bundle/leading.py.
The combinatorial and algebraic lemmas use finite lists and do not call a
solver or evaluator. See the scope statement in bundle/leading.md.
-/
namespace Leading

section Switch
variable {E V : Type}

def total (w : E → Nat) (es : List E) : Nat := (es.map w).sum

theorem totalParts (w : E → Nat) (l m t : List E) (a b : E) :
    total w (l ++ a :: (m ++ b :: t)) =
      total w l + total w m + total w t + (w a + w b) := by
  simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

def valid (inc : V → E → Nat) (red : E → Nat) (r : Nat) (es : List E) : Prop :=
  total red es = r ∧ ∀ v, total (inc v) es = 1

/-- The type E consists of the physical edges, so different parallel copies
remain different even when their incidence data are the same. -/
def cheapest (inc : V → E → Nat) (red price : E → Nat) (r : Nat)
    (es : List E) : Prop :=
  valid inc red r es ∧ ∀ ys, valid inc red r ys → total price es ≤ total price ys

theorem switchBound (inc : V → E → Nat) (red price : E → Nat) (r : Nat)
    (l m t : List E) (a b u v : E)
    (opt : cheapest inc red price r (l ++ a :: (m ++ b :: t)))
    (same : ∀ z, inc z a + inc z b = inc z u + inc z v)
    (equal : red a + red b = red u + red v) :
    price a + price b ≤ price u + price v := by
  have good : valid inc red r (l ++ u :: (m ++ v :: t)) := by
    constructor
    · rw [totalParts, ← equal, ← totalParts]
      exact opt.1.1
    · intro z
      rw [totalParts, ← same z, ← totalParts]
      exact opt.1.2 z
  have le := opt.2 _ good
  rw [totalParts, totalParts] at le
  omega

/-- Four consecutive positive gaps, including the gap through the end. -/
def chord (n d : Int) : Int := d * (n-d)

theorem chordSavings (x y z t : Int) :
    let n := x+y+z+t
    let p := chord n (x+y) + chord n (y+z)
    p - (chord n x + chord n z) = 2*y*t ∧
    p - (chord n (x+y+z) + chord n y) = 2*x*z := by
  dsimp [chord]
  constructor <;> grind

theorem uncross (x y z t : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) :
    let n := x+y+z+t
    let p := chord n (x+y) + chord n (y+z)
    chord n x + chord n z < p ∧ chord n (x+y+z) + chord n y < p := by
  have s := chordSavings x y z t
  have h₁ := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) hy) ht
  have h₂ := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) hx) hz
  dsimp only at s ⊢
  omega

end Switch

section Digit
variable {A : Type}
def eval (p : A → Nat) (B : Int) (f : A → Int) : List A → Int
  | [] => 0
  | x::xs => f x * B^(p x) + eval p B f xs

theorem minEntry (p : A → Nat) (xs : List A) (ne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, p x ≤ p y := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    obtain ⟨x, hx, low⟩ := ih h
    by_cases hax : p a ≤ p x
    · refine ⟨a, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_refl _
      · exact Nat.le_trans hax (low _ hy')
    · refine ⟨x, List.mem_cons.mpr (Or.inr hx), ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact low _ hy'

/-- Terms above the cheapest price can have arbitrary signed coefficients. -/
theorem splitDigit (p : A → Nat) (B : Int) (f : A → Int) (s : Nat) (xs : List A)
    (lo : ∀ x ∈ xs, s ≤ p x) (ones : ∀ x ∈ xs, p x = s → f x = 1) :
    ∃ c : Nat, ∃ q : Int, c ≤ xs.length ∧
      (∀ x ∈ xs, p x = s → 0 < c) ∧
      eval p B f xs = B^s * ((c:Int) + B*q) := by
  induction xs with
  | nil => exact ⟨0, 0, by simp [eval]⟩
  | cons x l ih =>
    obtain ⟨c,q,hc,hp,he⟩ := ih
      (fun a ha => lo a (List.mem_cons.mpr (.inr ha)))
      (fun a ha => ones a (List.mem_cons.mpr (.inr ha)))
    by_cases same : p x = s
    · have pos := ones x (by simp) same
      refine ⟨c+1,q,by simp [hc],fun _ _ _ => Nat.zero_lt_succ _,?_⟩
      rw [eval,he,pos,same]
      simp only [Int.natCast_add,Int.natCast_one]
      grind
    · have hle := lo x (by simp)
      let j := p x - s - 1
      have high : p x = s + (j+1) := by dsimp [j]; omega
      refine ⟨c,q+f x*B^j,by simp; omega,?_,?_⟩
      · intro a ha ha'
        rcases List.mem_cons.mp ha with rfl | ha
        · contradiction
        · exact hp _ ha ha'
      · rw [eval,he,high,Int.pow_add,Int.pow_succ]
        grind

theorem lowestNonzero (p : A → Nat) (B : Int) (f : A → Int) (xs : List A)
    (big : (xs.length : Int) < B) (ne : xs ≠ [])
    (pos : ∀ x ∈ xs, (∀ y ∈ xs, p x ≤ p y) → f x = 1) :
    eval p B f xs ≠ 0 := by
  obtain ⟨x,hx,low⟩ := minEntry p xs ne
  have ones : ∀ z ∈ xs, p z = p x → f z = 1 := by
    intro z hz e
    apply pos z hz
    exact fun y hy => e.symm ▸ low y hy
  obtain ⟨c,q,hc,hp,he⟩ := splitDigit p B f (p x) xs (fun y hy => low y hy) ones
  have cp := hp x hx rfl
  have bp : 0 < B := by omega
  rw [he]
  apply Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos bp))
  by_cases h : 0 ≤ q
  · have := Int.mul_nonneg (Int.le_of_lt bp) h
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.le_of_lt bp)
    simp only [Int.mul_neg,Int.mul_one] at le
    omega

end Digit

section Characters
variable {A : Type}

structure Pair (A : Type) where
  row : A → Bool
  col : A → Bool

def phase (b : Bool) : Int := if b then -1 else 1
def twist (f : A → Int) (b : A → Bool) (x : A) := f x * phase (b x)
def both (p : Pair A) (x : A) := p.row x && p.col x
def together (p : Pair A) (x : A) := xor (p.row x) (p.col x)

def corrected : List (Pair A) → (A → Int) → (A → Int)
  | [], f => f
  | h :: t, f => corrected t (twist f (both h))

/-- The four recursive choices are the linear characters in the search.
This definition deliberately avoids a Fourier theorem as a hypothesis. -/
def allZero (p : A → Nat) (B : Int) (xs : List A) :
    List (Pair A) → (A → Int) → Prop
  | [], f => eval p B f xs = 0
  | h::t, f =>
      allZero p B xs t f ∧
      allZero p B xs t (twist f h.row) ∧
      allZero p B xs t (twist f h.col) ∧
      allZero p B xs t (twist f (together h))

theorem fourTerms (h : Pair A) (f : A → Int) (x : A) :
    2 * twist f (both h) x =
      f x + twist f h.row x + twist f h.col x - twist f (together h) x := by
  cases ha : h.row x <;> cases hb : h.col x <;>
    simp [twist, phase, both, together, ha, hb] <;> omega

theorem shiftTwist (b : A → Bool) (f : A → Int) (t : List (Pair A)) :
    corrected t (twist f b) = twist (corrected t f) b := by
  induction t generalizing f with
  | nil => rfl
  | cons h t ih =>
    have sw : twist (twist f b) (both h) = twist (twist f (both h)) b := by
      funext x
      simp only [twist]
      rw [Int.mul_assoc, Int.mul_comm (phase (b x)), ← Int.mul_assoc]
    rw [corrected, sw, ih, corrected]

theorem evaluateFour (h : Pair A) (f : A → Int) (p : A → Nat) (B : Int)
    (xs : List A) :
    2 * eval p B (twist f (both h)) xs =
      eval p B f xs + eval p B (twist f h.row) xs +
      eval p B (twist f h.col) xs - eval p B (twist f (together h)) xs := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih =>
    simp only [eval]
    rw [Int.mul_add, ← Int.mul_assoc, fourTerms, ih]
    grind

theorem allZeroImplies (p : A → Nat) (B : Int) (xs : List A)
    (t : List (Pair A)) (f : A → Int) (hz : allZero p B xs t f) :
    eval p B (corrected t f) xs = 0 := by
  induction t generalizing f with
  | nil => exact hz
  | cons h t ih =>
    rw [allZero] at hz
    obtain ⟨a,b,c,d⟩ := hz
    have ea := ih _ a
    have eb := ih _ b
    have ec := ih _ c
    have ed := ih _ d
    rw [shiftTwist] at eb ec ed
    rw [corrected,shiftTwist]
    have step := evaluateFour h (corrected t f) p B xs
    rw [ea,eb,ec,ed] at step
    omega

theorem emptyZero (p : A → Nat) (B : Int) (t : List (Pair A)) (f : A → Int) :
    allZero p B [] t f := by
  induction t generalizing f with
  | nil => rfl
  | cons h t ih => exact ⟨ih _,ih _,ih _,ih _⟩

/-- The sign must be corrected only on entries of minimum price. The
computed linear-character sums still range over all the entries. -/
theorem signedDecision (p : A → Nat) (B : Int) (xs : List A)
    (t : List (Pair A)) (f : A → Int) (big : (xs.length : Int) < B)
    (ones : ∀ x ∈ xs, (∀ y ∈ xs, p x ≤ p y) → corrected t f x = 1) :
    allZero p B xs t f ↔ xs = [] := by
  constructor
  · intro z
    apply Classical.byContradiction
    intro ne
    exact lowestNonzero p B _ xs big ne ones (allZeroImplies p B xs t f z)
  · intro emp
    subst xs
    exact emptyZero p B t f

end Characters

section Integration
variable {E V : Type}

/-- The finite list F represents all target matchings. A list may be
presented in any edge order, provided coverage is modulo permutation. -/
def enumerates (F : List (List E)) (inc : V → E → Nat) (red : E → Nat) (r : Nat) :=
  (∀ m ∈ F, valid inc red r m) ∧
  (∀ m, valid inc red r m → ∃ z ∈ F, m.Perm z)

theorem permTotal (p : E → Nat) {l r : List E} (h : l.Perm r) :
    total p l = total p r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  | swap a b t => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem matchDecision (inc : V → E → Nat) (red price : E → Nat) (r : Nat)
    (F : List (List E)) (spec : enumerates F inc red r)
    (B : Int) (big : (F.length : Int) < B)
    (t : List (Pair (List E))) (f : List E → Int)
    (ones : ∀ x ∈ F, cheapest inc red price r x → corrected t f x = 1) :
    allZero (total price) B F t f ↔ ¬ ∃ x, valid inc red r x := by
  have lift : ∀ x ∈ F, (∀ y ∈ F, total price x ≤ total price y) →
      corrected t f x = 1 := by
    intro x hx opt
    apply ones x hx
    refine ⟨spec.1 x hx,?_⟩
    intro y hy
    obtain ⟨z,hz,hperm⟩ := spec.2 y hy
    have eq : total price y = total price z := permTotal price hperm
    rw [eq]
    exact opt _ hz
  rw [signedDecision _ _ _ _ _ big lift]
  constructor
  · rintro emp ⟨m,hm⟩
    obtain ⟨z,hz,_⟩ := spec.2 m hm
    simp [emp] at hz
  · intro no
    cases F with
    | nil => rfl
    | cons a l => exact (no ⟨a,spec.1 a (by simp)⟩).elim

end Integration

end Leading

#print axioms Leading.switchBound
#print axioms Leading.chordSavings
#print axioms Leading.uncross
#print axioms Leading.minEntry
#print axioms Leading.splitDigit
#print axioms Leading.lowestNonzero
#print axioms Leading.fourTerms
#print axioms Leading.shiftTwist
#print axioms Leading.evaluateFour
#print axioms Leading.allZeroImplies
#print axioms Leading.emptyZero
#print axioms Leading.signedDecision
#print axioms Leading.permTotal
#print axioms Leading.matchDecision

namespace Leading

section NoCrossing
variable {E V : Type}

def hasPair (x y : E) (es : List E) : Prop :=
  ∃ l m t : List E, es = l ++ x :: (m ++ y :: t)

def sign (cr : E → E → Bool) : List E → Int
  | [] => 1
  | x :: es => phase ((es.filter (cr x)).length % 2 == 1) * sign cr es

theorem noncrossingSign (cr : E → E → Bool) (xs : List E)
    (h : ∀ x y, hasPair x y xs → cr x y = false) : sign cr xs = 1 := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    have clear : l.filter (cr a) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨hv, heq⟩ := List.mem_filter.mp hb
      obtain ⟨before,after,eq⟩ := List.append_of_mem hv
      have hp : hasPair a b (a :: l) := ⟨[],before,after,by simp [eq]⟩
      rw [h _ _ hp] at heq
      contradiction
    have tail : ∀ x y, hasPair x y l → cr x y = false := by
      rintro x y ⟨l₁,m,t,eq⟩
      exact h x y ⟨a::l₁,m,t,by simp [eq]⟩
    rw [sign, clear, ih tail]
    rfl

/-- Every crossed pair has a strictly cheaper replacement on the same four
vertices and with the same red sum. No sign normalisation on the remaining
(nonminimal) part of the target family is assumed. -/
theorem uncrossedDecision (inc : V → E → Nat) (red price : E → Nat) (r : Nat)
    (F : List (List E)) (spec : enumerates F inc red r)
    (B : Int) (big : (F.length : Int) < B) (cr : E → E → Bool)
    (repair : ∀ s ∈ F, ∀ x y, hasPair x y s → cr x y = true →
      ∃ a b, (∀ v, inc v x + inc v y = inc v a + inc v b) ∧
        red x + red y = red a + red b ∧ price a + price b < price x + price y) :
    eval (total price) B (sign cr) F = 0 ↔ ¬ ∃ x, valid inc red r x := by
  refine matchDecision inc red price r F spec B big [] (sign cr) ?_
  intro s hs opt
  change sign cr s = 1
  apply noncrossingSign
  intro x y hp
  cases eq : cr x y with
  | false => rfl
  | true =>
    obtain ⟨a,b,same,col,better⟩ := repair s hs _ _ hp eq
    obtain ⟨l,m,t,rfl⟩ := hp
    have bound := switchBound inc red price r l m t x y a b opt same col
    omega

end NoCrossing
end Leading

#print axioms Leading.noncrossingSign
#print axioms Leading.uncrossedDecision
