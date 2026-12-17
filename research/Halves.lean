import Init

/-!
The second subdivision in bundle/halves.md. A physical slot e : E has
two private vertices (e,0),(e,1), disjoint from the old vertices V.
They see, respectively, segments (first,middle) and (middle,last).
Thus the incidence conditions on them are two Boolean inequalities.
Old incidences are checked by a permutation of the full vertex list.
Parallel slots have distinct indices. The preprocessing and the
optional connectivity amplification are outside this file.
-/
namespace Halves

structure Edge (V : Type) where
  u : V
  v : V
  red : Bool

structure Choice (E : Type) where
  first : E → Bool
  middle : E → Bool
  last : E → Bool

variable {V E : Type}

def lift (x : E → Bool) : Choice E := ⟨x, fun i => !(x i), x⟩

def Private (b : Choice E) := ∀ i, b.first i ≠ b.middle i ∧ b.middle i ≠ b.last i

theorem decode (b : Choice E) (hb : Private b) : b = lift b.first := by
  rcases b with ⟨f,m,l⟩
  change (∀ i, f i ≠ m i ∧ m i ≠ l i) at hb
  have em : m = fun i => !(f i) := by
    funext i
    have := hb i
    cases a : f i <;> cases c : m i <;> simp_all
  have el : l=f := by
    funext i
    have := hb i
    cases a : f i <;> cases c : m i <;> cases d : l i <;> grind
  rw [el,em]
  rfl

def ends (g : E → Edge V) (b : Choice E) (es : List E) : List V :=
  es.flatMap fun i =>
    (if b.first i then [(g i).u] else []) ++
    (if b.last i then [(g i).v] else [])

def count (es : List E) (x : E → Bool) : Nat := (es.filter x).length

def red (es : List E) (g : E → Edge V) (x : E → Bool) : Nat :=
  count es fun i => x i && (g i).red

def Old (vs : List V) (es : List E) (g : E → Edge V) (x : E → Bool) :=
  (ends g (lift x) es).Perm vs

def Perfect (vs : List V) (es : List E) (g : E → Edge V) (b : Choice E) :=
  Private b ∧ (ends g b es).Perm vs

/-- All old vertices have bit false. Both private vertices in slot i
have bit !x(i). The middle edge is therefore always retained. -/
def Kept (x : E → Bool) (b : Choice E) :=
  ∀ i, (b.first i=true ∨ b.last i=true) → (!(x i))=false

theorem projection (vs : List V) (es : List E) (g : E → Edge V) (b : Choice E)
    (hb : Perfect vs es g b) : Old vs es g b.first := by
  unfold Old
  rw [← decode b hb.1]
  exact hb.2

theorem extension (vs : List V) (es : List E) (g : E → Edge V) (x : E → Bool)
    (h : Old vs es g x) : Perfect vs es g (lift x) ∧ Kept x (lift x) := by
  refine ⟨⟨?_,h⟩,?_⟩
  · intro i
    cases a : x i <;> simp [lift,a]
  · intro i
    cases a : x i <;> simp [lift,a]

theorem preservesTarget (vs : List V) (es : List E) (g : E → Edge V) (r : Nat) :
    (∃ x, Old vs es g x ∧ red es g x=r) ↔
    (∃ b, Perfect vs es g b ∧ red es g b.first=r) := by
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨lift x,(extension vs es g x h).1,e⟩
  · rintro ⟨b,h,e⟩
    exact ⟨b.first,projection vs es g b h,e⟩

theorem size (g : E → Edge V) (es : List E) (x : E → Bool) :
    (ends g (lift x) es).length = 2 * count es x := by
  induction es with
  | nil => rfl
  | cons a l ih =>
    unfold ends count at *
    cases hx : x a <;> simp [lift,hx] at * <;> omega

theorem complement (es : List E) (x : E → Bool) :
    count es x + count es (fun i => !(x i)) = es.length := by
  induction es with
  | nil => rfl
  | cons a l ih =>
    cases hx : x a <;> simp [count,hx] at * <;> omega

theorem subcount (es : List E) (x y : E → Bool)
    (imp : ∀ i, y i=true → x i=true) :
    count es y ≤ count es x ∧
    (count es y = count es x → ∀ i ∈ es, y i=x i) := by
  induction es with
  | nil => simp [count]
  | cons a l ih =>
    have ha := imp a
    cases hx : x a <;> cases hy : y a <;>
      simp [count,hx,hy] at * <;> grind

/-- Unique as an ordinary perfect matching, without imposing a red count. -/
theorem unique (vs : List V) (es : List E) (all : ∀ i, i ∈ es)
    (g : E → Edge V) (x : E → Bool) (h : Old vs es g x)
    (b : Choice E) (ok : Perfect vs es g b) (kept : Kept x b) :
    b = lift x := by
  have eq := h.length_eq.trans (projection vs es g b ok).length_eq.symm
  rw [size,size] at eq
  have sub : ∀ i, b.first i=true → x i=true := by
    intro i selected
    simpa using kept i (Or.inl selected)
  have same : b.first=x := by
    funext i
    exact (subcount es x b.first sub).2 (by omega) i (all i)
  exact (decode b ok.1).trans (congrArg lift same)

/-- Count the two sides including the original vertices. -/
theorem balanced (vs : List V) (es : List E) (g : E → Edge V) (x : E → Bool)
    (h : Old vs es g x) (density : 2*es.length=3*vs.length) :
    vs.length + 2 * count es x = 2 * count es (fun i => !(x i)) := by
  have hv := h.length_eq
  rw [size] at hv
  have := complement es x
  omega

theorem normalize (m h : Nat) (enough : h ≤ m) :
    let long := 3*(m-h)
    long ≤ 3*m ∧ 3*m+2*long=3*(h+long) ∧ h+long=3*m-2*h := by
  dsimp
  omega

end Halves

#print axioms Halves.decode
#print axioms Halves.projection
#print axioms Halves.extension
#print axioms Halves.preservesTarget
#print axioms Halves.size
#print axioms Halves.complement
#print axioms Halves.subcount
#print axioms Halves.unique
#print axioms Halves.balanced
#print axioms Halves.normalize
