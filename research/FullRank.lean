import Init

/-!
Digit decoding in the two-copy reduction in bundle/fullrank.md.
k and l count chosen real pairs, x and y count their red edges.
The assumptions limiting all counts and the free copy are explicit.
-/
namespace FullRank

def charge (h k l x y : Nat) := 6*h*(2*k+3*(h-l)) + 2*x+3*y

theorem radix (b a x a' x' : Nat) (hx : x<b) (hx' : x'<b)
    (eq : b*a+x=b*a'+x') : a=a' ∧ x=x' := by
  have no (i j r s : Nat) (small : r < b) (less : i < j) :
      b*i+r < b*j+s := by
    have g := Nat.mul_le_mul_left b (show i+1 ≤ j by omega)
    rw [Nat.mul_add,Nat.mul_one] at g
    omega
  by_cases lt : a<a'
  · have := no a a' x x' hx lt
    omega
  by_cases gt : a'<a
  · have := no a' a x' x hx' gt
    omega
  have : a=a' := by omega
  subst a'
  omega

theorem codeParts (h k l x y k' l' x' y' : Nat) (nh : 0<h)
    (hx : x≤h) (hy : y≤h) (hx' : x'≤h) (hy' : y'≤h)
    (eq : charge h k l x y=charge h k' l' x' y') :
    2*k+3*(h-l)=2*k'+3*(h-l') ∧ 2*x+3*y=2*x'+3*y' := by
  unfold charge at eq
  exact radix (6*h) _ _ _ _ (by omega) (by omega) (by omega)

theorem first (h k l x y r j c : Nat) (nh : 0<h) (hk : k≤h)
    (hl : l≤h) (hx : x≤k) (hy : y≤l) (hr : r≤h) (hj : j≤1) (hc : c≤j)
    (eq : charge h k l x y=charge h h j r c) :
    k=h ∧ l=j ∧ x=r ∧ y=c := by
  have q := codeParts h k l x y h j r c nh (by omega) (by omega) hr (by omega) eq
  omega

theorem second (h k l x y r j c : Nat) (nh : 0<h) (hk : k≤h)
    (hl : l≤h) (hx : x≤k) (hy : y≤l) (hr : r≤h) (hj : j≤1) (hc : c≤j)
    (eq : charge h k l x y=charge h j h c r) :
    l=h ∧ k=j ∧ y=r ∧ x=c := by
  have q := codeParts h k l x y j h c r nh (by omega) (by omega) (by omega) hr eq
  omega

theorem room (h k l x y : Nat) (nh : 2≤h) (hk : k≤h)
    (hx : x≤h) (hy : y≤h) : charge h k l x y+3 ≤ (6*h)*(6*h) := by
  have b := Nat.mul_le_mul_left (6*h) (show 2*k+3*(h-l)≤5*h by omega)
  have d := Nat.mul_le_mul_left (6*h) (show 2 ≤ h by omega)
  have e : (6*h)*(6*h)=(6*h)*(5*h)+(6*h)*h := by grind
  unfold charge
  omega

end FullRank

#print axioms FullRank.radix
#print axioms FullRank.codeParts
#print axioms FullRank.first
#print axioms FullRank.second
#print axioms FullRank.room
