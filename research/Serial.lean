import Adjacent

/-!
Local switching identities and the extra absence digit of the fixed-support
template. The graph composition and oracle statement remain paper proofs.
-/
namespace Serial

structure Switch where
  a : Int
  b : Int
  c : Int
  d : Int

def det (s : Switch) := s.a*s.d-s.b*s.c
def spent (s : Switch) : Nat :=
  if s.a=1 ∧ s.b=1 ∧ s.c=1 ∧ s.d=1 then 0 else 1

theorem untouched (s : Switch) (zero : spent s=0) : det s=0 := by
  unfold spent at zero
  split at zero
  next h =>
    obtain ⟨a,b,c,d⟩ := h
    simp [det,a,b,c,d]
  next => contradiction

/-- One unit increment in the top left reveals the local term. -/
theorem localChange : det ⟨2,1,1,1⟩ = 1 := by decide

theorem firstOrder (a b c d z : Int) :
    det ⟨1+z*a,1+z*b,1+z*c,1+z*d⟩ =
      z*(a+d-b-c)+z^2*(a*d-b*c) := by
  unfold det
  grind

/-- A product of disjoint switches can survive only if every one has
been touched. The budget counts touched switches, not the number of
modified entries, which can be larger. -/
theorem allTouched (xs : List Switch) (nz : (xs.map det).prod ≠ 0) :
    xs.length ≤ (xs.map spent).sum := by
  induction xs with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons,List.prod_cons] at nz
    have a : spent s ≠ 0 := by
      intro h
      exact nz (by rw [untouched s h,Int.zero_mul])
    have b := ih (by
      intro h
      exact nz (by rw [h,Int.mul_zero]))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

theorem silent (xs : List Switch) (few : (xs.map spent).sum < xs.length) :
    (xs.map det).prod = 0 := by
  by_cases nz : (xs.map det).prod=0
  · exact nz
  · have := allTouched xs nz
    omega

theorem twoDigits (h k l a b x y k' l' a' b' x' y' : Nat)
    (pos : 0 < h) (a0 : a≤h) (b0 : b≤h) (x0 : x≤h) (y0 : y≤h)
    (a1 : a'≤h) (b1 : b'≤h) (x1 : x'≤h) (y1 : y'≤h)
    (eq : 6*h*(6*h*(2*k+3*(h-l))+(2*a+3*b))+(2*x+3*y) =
          6*h*(6*h*(2*k'+3*(h-l'))+(2*a'+3*b'))+(2*x'+3*y')) :
    2*k+3*(h-l)=2*k'+3*(h-l') ∧ 2*a+3*b=2*a'+3*b' ∧ 2*x+3*y=2*x'+3*y' := by
  obtain ⟨p,q⟩ := FullRank.radix (6*h) _ _ _ _ (by omega) (by omega) eq
  obtain ⟨p1,p2⟩ := FullRank.radix (6*h) _ _ _ _ (by omega) (by omega) p
  exact ⟨p1,p2,q⟩

theorem activeFirst (h k l j a b x y c d r : Nat)
    (p : k≤h) (q : l≤h) (s : j≤1) (t : j≤h)
    (v : c≤j) (z : y≤l) (w : d≤j)
    (top : 2*k+3*(h-l)=2*h+3*(h-j))
    (missing : 2*a+3*b=3*c) (red : 2*x+3*y=2*r+3*d) :
    k=h ∧ l=j ∧ a=0 ∧ b=c ∧ x=r ∧ y=d := by omega

theorem activeSecond (h k l j a b x y c d r : Nat)
    (q : l≤h) (s : j≤1)
    (v : c≤j) (z : x≤k) (w : d≤j)
    (top : 2*k+3*(h-l)=2*j)
    (missing : 2*a+3*b=2*c) (red : 2*x+3*y=2*d+3*r) :
    l=h ∧ k=j ∧ b=0 ∧ a=c ∧ y=r ∧ x=d := by omega

end Serial

#print axioms Serial.untouched
#print axioms Serial.localChange
#print axioms Serial.firstOrder
#print axioms Serial.allTouched
#print axioms Serial.silent
#print axioms Serial.twoDigits
#print axioms Serial.activeFirst
#print axioms Serial.activeSecond
