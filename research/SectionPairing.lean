import Init

/-!
Finite linear-algebra step of Lemma 9 of the fixed-prime reconstruction.
The geometric input is *explicit*: an old finite independent evaluation
matrix lifts entry by entry, and the full new pairing has the indicated
rank upper bound. No descent or specialization of varieties is assumed
to have been formalized by this file.
-/
namespace SectionPairing

variable {K L R A B : Type} [Zero K] [Add K] [Mul K]

/-- A linear combination of columns, evaluated at a row.
Only coefficient lists of the correct length occur in independence. -/
def value (f : L → R → K) (x : L) : List R → List K → K
  | r::rs, c::cs => c * f x r + value f x rs cs
  | _, _ => 0

def Independent (f : L → R → K) (S : L → Prop) (rs : List R) : Prop :=
  ∀ cs : List K, cs.length = rs.length →
    (∀ x, S x → value f x rs cs = 0) → ∀ c ∈ cs, c = 0

def RankAtMost (f : L → R → K) (n : Nat) : Prop :=
  ∀ rs : List R, Independent f (fun _ => True) rs → rs.length ≤ n

theorem copyEntries (f : L → R → K) (g : A → B → K)
    (u : A → L) (v : B → R) (a : A) (bs : List B)
    (matchAt : ∀ b ∈ bs, f (u a) (v b) = g a b) (cs : List K) :
    value f (u a) (bs.map v) cs = value g a bs cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> rfl
  | cons b bs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have eq := ih (fun z hz => matchAt z (List.mem_cons.mpr (.inr hz))) cs
      rw [List.map_cons, value, value, eq, matchAt b (by simp)]

/-- The lower bound needs lifts only of the chosen rows and columns.
A and B can be small index types for those records alone. -/
theorem liftMinor (f : L → R → K) (g : A → B → K) (S : L → Prop)
    (u : A → L) (v : B → R) (bs : List B)
    (rows : ∀ a, S (u a)) (matchAt : ∀ a, ∀ b ∈ bs, f (u a) (v b) = g a b)
    (old : Independent g (fun _ => True) bs) :
    Independent f S (bs.map v) := by
  intro cs len z
  apply old cs (by simpa using len)
  intro a _
  rw [← copyEntries f g u v a bs (matchAt a) cs]
  exact z _ (rows a)

theorem vanishing (f : L → R → K) (x : L) (rs : List R) (cs : List K)
    (mulZero : ∀ c : K, c*0 = 0) (addZero : ∀ c : K, c+0 = c)
    (kill : ∀ r ∈ rs, f x r = 0) : value f x rs cs = 0 := by
  induction rs generalizing cs with
  | nil => cases cs <;> rfl
  | cons r rs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have eq := ih cs (fun z hz => kill z (List.mem_cons.mpr (.inr hz)))
      rw [value, kill r (by simp), mulZero, eq, addZero]

/-- A row vanishing on the selected columns but not on a new column
would make the new column independent of the selected ones. -/
theorem extend (f : L → R → K) (S : L → Prop) (rs : List R)
    (ind : Independent f S rs) (x : L) (b : R)
    (kill : ∀ r ∈ rs, f x r = 0) (nz : f x b ≠ 0)
    (mulZero : ∀ c : K, c*0 = 0) (zeroMul : ∀ c : K, 0*c = 0)
    (addZero : ∀ c : K, c+0 = c) (zeroAdd : ∀ c : K, 0+c = c)
    (regular : ∀ c y : K, y ≠ 0 → c*y = 0 → c = 0) :
    Independent f (fun _ => True) (b::rs) := by
  intro cs len h
  cases cs with
  | nil => simp at len
  | cons c cs =>
    have atx := h x trivial
    rw [value,vanishing f x rs cs mulZero addZero kill,addZero] at atx
    have lead := regular c (f x b) nz atx
    have rest : ∀ y, S y → value f y rs cs = 0 := by
      intro y _
      have z := h y trivial
      rw [value,lead,zeroMul,zeroAdd] at z
      exact z
    have all := ind cs (by simpa using len) rest
    intro d hd
    rcases List.mem_cons.mp hd with rfl | ht
    · exact lead
    · exact all d ht

/-- The annihilator implication of Lemma 9, including rank zero. The
coefficient assumptions hold in any field, in every characteristic. -/
theorem sectionComparison (f : L → R → K) (g : A → B → K)
    (S : L → Prop) (T : R → Prop)
    (u : A → L) (v : B → R) (bs : List B)
    (rows : ∀ a, S (u a)) (cols : ∀ b ∈ bs, T (v b))
    (matchAt : ∀ a, ∀ b ∈ bs, f (u a) (v b) = g a b)
    (old : Independent g (fun _ => True) bs)
    (bound : RankAtMost f bs.length)
    (mulZero : ∀ c : K, c*0 = 0) (zeroMul : ∀ c : K, 0*c = 0)
    (addZero : ∀ c : K, c+0 = c) (zeroAdd : ∀ c : K, 0+c = c)
    (regular : ∀ c y : K, y ≠ 0 → c*y = 0 → c = 0) :
    Independent f S (bs.map v) ∧
      ∀ x, (∀ y, T y → f x y = 0) → ∀ y, f x y = 0 := by
  have lifted := liftMinor f g S u v bs rows matchAt old
  refine ⟨lifted,?_⟩
  intro x vanish y
  apply Classical.byContradiction
  intro bad
  have h : ∀ r ∈ bs.map v, f x r = 0 := by
    intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact vanish _ (cols b hb)
  have extra := extend f S (bs.map v) lifted x y h bad mulZero zeroMul addZero zeroAdd regular
  have := bound _ extra
  simp at this
  omega

end SectionPairing

#print axioms SectionPairing.copyEntries
#print axioms SectionPairing.liftMinor
#print axioms SectionPairing.vanishing
#print axioms SectionPairing.extend
#print axioms SectionPairing.sectionComparison
