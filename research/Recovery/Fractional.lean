import Recovery.Atomic

/-! Integer-scaled fractional matchings. Every sum runs over a fixed finite
ground set, including during contraction. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

theorem selectedAt (G : Graph V) (i : V) (f : V → Nat) :
    selected G (fun j=>j=i) f = f i := by
  unfold selected; rw [totalOne G.unique,yes (G.full _),Nat.one_mul]

theorem selectedOne (G : Graph V) (D : V → Prop) (i : V) (f : V → Nat) :
    selected G D (fun j=>one (j=i)*f j) = one (D i)*f i := by
  unfold selected
  simp only [Nat.mul_left_comm (one (D _)) (one (_=i))]
  rw [totalOne G.unique i (fun j=>one (D j)*f j), yes (G.full _),Nat.one_mul]

theorem selTerm (G : Graph V) {i : V} (hi : D i) (f : V → Nat) :
    f i ≤ selected G D f := by
  have h := totalTerm (fun j=>one (D j)*f j) (G.full i)
  simpa [hi,selected] using h

theorem selectedMono {A B : V → Prop} (G : Graph V) {f g : V → Nat}
    (sub : Inside A B) (le : ∀ i, A i → f i ≤ g i) :
    selected G A f ≤ selected G B g := by
  apply lessTotal
  intro i _
  by_cases ai : A i
  · simpa [ai,sub i ai] using le i ai
  · simp [ai]

theorem selectedSplit {A B : V → Prop} (part : ∀ i, D i ↔ A i ∨ B i)
    (dis : ∀ i, A i → ¬B i) (G : Graph V) (f : V → Nat) :
    selected G D f = selected G A f + selected G B f := by
  unfold selected
  rw [←addTotal]; apply changeTotal
  intro i _
  rw [part i]
  by_cases ai : A i
  · simp [ai,dis i ai]
  · simp [ai]

theorem selectSwap (G : Graph V) (A B : V → Prop) (x : V → V → Nat) :
    selected G A (fun i=>selected G B (x i)) =
    selected G B (fun j=>selected G A (fun i=>x i j)) := by
  unfold selected
  simp only [←mulTotal]
  rw [swapTotal G.vs G.vs (fun i j=>one (A i)*(one (B j)*x i j))]
  simp only [Nat.mul_left_comm]

theorem selMul (G : Graph V) (A : V → Prop) (k : Nat) (f : V → Nat) :
    selected G A (fun i=>k*f i) = k*selected G A f := by
  unfold selected
  rw [←mulTotal]
  simp only [Nat.mul_left_comm]

theorem selRight (G : Graph V) (A : V → Prop) (f : V → Nat) (k : Nat) :
    selected G A (fun i=>f i*k) = selected G A f*k := by
  simp only [Nat.mul_comm _ k,selMul]

theorem selAll (G : Graph V) (D : V → Prop) (f : V → Nat) (h : ∀ i, ¬D i → f i=0) :
    selected G D f = total G.vs f := by
  apply changeTotal
  intro i _
  by_cases d : D i
  · simp [d]
  · simp [d,h i d]

theorem selParts (G : Graph V) {Z : V → Prop} {C : V → V → Prop}
    (dis : apart Z C) (f : V → Nat) :
    selected G Z (fun z=>selected G (C z) f) = selected G (unionOf Z C) f := by
  unfold selected
  simp only [←mulTotal]
  rw [swapTotal G.vs G.vs (fun z i=>one (Z z)*(one (C z i)*f i))]
  apply changeTotal
  intro i _
  by_cases h : unionOf Z C i
  · rw [yes h,Nat.one_mul]
    obtain ⟨z,zz,ci⟩ := h
    refine Eq.trans ?_ (selectedAt G z (fun _=>f i))
    apply changeTotal
    intro j _
    by_cases e : j=z
    · subst j; simp [zz,ci]
    · by_cases t : Z j
      · have g : ¬C j i := fun c => e (dis j z i t zz c ci)
        simp [e,g]
      · simp [e,t]
  · rw [no h,Nat.zero_mul]
    have zz : (fun z => one (Z z)*(one (C z i)*f i)) = fun _ => 0 := by
      funext z
      by_cases t : Z z
      · have k : ¬C z i := fun g => h ⟨z,t,g⟩
        simp [k]
      · simp [t]
    rw [zz]; simp

def across (G : Graph V) (x : V → V → Nat) (S : V → Prop) :=
  selected G S (fun i => selected G (fun j => ¬S j) (x i))

structure Frame (G : Graph V) (D : V → Prop) (r : Nat) (x : V → V → Nat) : Prop where
  sym : ∀ i j, x i j = x j i
  diag : ∀ i, x i i = 0
  sub : ∀ i j, 0 < x i j → D i
  reg : ∀ i, D i → selected G D (x i) = r

structure Fractional (G : Graph V) (D : V → Prop) (r : Nat) (x : V → V → Nat)
    : Prop extends Frame G D r x where
  odd : ∀ S, Inside S D → OddNat (size G S) → r ≤ across G x S

def Covers (D : V → Prop) (x : V → V → Nat) (p : V → V) :=
  Inv p ∧ ∀ i, D i → 0 < x i (p i)

def bill (G : Graph V) (D : V → Prop) (p : V → V) (c : V → V → Nat) :=
  selected G D (fun i => c i (p i))

def dotOn (G : Graph V) (A B : V → Prop) (x c : V → V → Nat) :=
  selected G A (fun i => selected G B (fun j=>x i j*c i j))

def Lower (G : Graph V) (D : V → Prop) (r : Nat) (x : V → V → Nat) :=
  ∀ (c : V → V → Nat) k, (∀ p, Covers D x p → k ≤ bill G D p c) →
    r*k ≤ dotOn G D D x c

theorem Frame.both (fr : Frame G D r x) {i j : V} (h : 0 < x i j) : D i ∧ D j :=
  ⟨fr.sub i j h,fr.sub j i (by rwa [fr.sym])⟩

theorem Frame.absent (fr : Frame G D r x) {j : V} (dj : ¬D j) (i : V) :
    x i j = 0 := Nat.eq_zero_of_not_pos (fun h=>dj (fr.both h).2)

theorem Frame.other (fr : Frame G D r x) {i j : V} (h : 0 < x i j) : i ≠ j := by
  rintro rfl; rw [fr.diag] at h; omega

theorem Frame.cutValue (fr : Frame G D r x) (S : V → Prop) :
    across G x S = selected G S (fun i => selected G (rest D S) (x i)) := by
  apply selectedEq
  intro i _
  apply changeTotal
  intro j _
  by_cases d : D j
  · simp [rest,d]
  · simp [fr.absent d]

theorem Frame.stable (fr : Frame G D r x) (u : Covers D x p) : Stable D p := by
  have h (i : V) (di : D i) : D (p i) := (fr.both (u.2 i di)).2
  exact fun i => ⟨fun e=>by simpa only [u.1 i] using h (p i) e,h i⟩

theorem Frame.reverse (fr : Frame G D r x) (A B : V → Prop) :
    selected G A (fun i=>selected G B (x i)) =
    selected G B (fun i=>selected G A (x i)) := by
  rw [selectSwap]
  exact selectedEq G (fun j _ => selectedEq G (fun i _=>fr.sym _ _))

structure Divide (D A B : V → Prop) : Prop where
  eqv : ∀ i, D i ↔ A i ∨ B i
  sep : ∀ i, A i → ¬B i

theorem Divide.left (p : Divide D A B) : Inside A D := fun i h => (p.eqv i).mpr (.inl h)
theorem Divide.right (p : Divide D A B) : Inside B D := fun i h => (p.eqv i).mpr (.inr h)
theorem Divide.rev (p : Divide D A B) : Divide D B A :=
  ⟨by have := p.eqv; grind,fun i b a=>p.sep i a b⟩

theorem Divide.complement (p : Divide D A B) : rest D A=B := by
  have := p.eqv; have := p.sep
  funext i; apply propext; unfold rest; grind

theorem Divide.count (p : Divide D A B) (G : Graph V) :
    size G D = size G A + size G B := addSize p.eqv p.sep

theorem Divide.sum (p : Divide D A B) (G : Graph V) (f : V → Nat) :
    selected G D f = selected G A f + selected G B f := selectedSplit p.eqv p.sep G f

theorem Divide.cut (p : Divide D A B) (fr : Frame G D r x) :
    across G x A = selected G A (fun i => selected G B (x i)) := by
  rw [fr.cutValue,p.complement]

theorem Divide.equal (p : Divide D A B) (fr : Frame G D r x) :
    across G x A = across G x B := by
  rw [p.cut fr,p.rev.cut fr,fr.reverse]

theorem divideRest (sub : Inside A D) : Divide D A (rest D A) := by
  refine ⟨?_,fun _ h t=>t.2 h⟩
  intro i; specialize sub i; unfold rest; grind

end
end Recovery
