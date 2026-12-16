import FullRank

/-!
The two adjacent surviving counts. A copied instance includes one mandatory
blue anchor. Its presence in the two real partial matchings gives two bits.
These bits are recovered from the residue of the cost modulo three.
-/
namespace Adjacent
open FullRank

def amount (C qA qB a b : Nat) := 3*C+qA*(1-a)+qB*b

theorem bits (C C' x y a b i j : Nat)
    (hx : x%3=2) (hy : y%3=2)
    (ha : a≤1) (hb : b≤1) (hi : i≤1) (hj : j≤1) (one : i+j=1)
    (eq : amount C x y a b=amount C' x y i j) :
    a=i ∧ b=j ∧ C=C' := by
  have qa : a=0 ∨ a=1 := by omega
  have qb : b=0 ∨ b=1 := by omega
  have qi : i=0 ∨ i=1 := by omega
  have qj : j=0 ∨ j=1 := by omega
  rcases qa with rfl | rfl <;> rcases qb with rfl | rfl <;>
    rcases qi with rfl | rfl <;> rcases qj with rfl | rfl <;>
    simp [amount] at * <;> omega

def left (h r : Nat) := 3*(2*h*(6*h)+2*r)-1
def right (h r : Nat) := 3*(3*h*(6*h)-3*r)-1
def dormant (h r : Nat) := 3*charge h 0 0 0 0 + left h r
def target (h r : Nat) := dormant h r + 6*(6*h) + 10

theorem bigBase (h : Nat) (nh : 2≤h) : 6*h ≤ h*(6*h) := by
  have t := Nat.mul_le_mul_right (6*h) (show 1≤h by omega)
  omega

theorem residues (h r : Nat) (nh : 2≤h) (hr : r≤h) :
    left h r %3=2 ∧ right h r %3=2 := by
  have t := bigBase h nh
  unfold left right
  rw [Nat.mul_assoc 2 h, Nat.mul_assoc 3 h]
  omega

theorem offsets (h r : Nat) (nh : 2≤h) (hr : r≤h) :
    amount (charge h h 0 r 0) (left h r) (right h r) 1 0 = dormant h r+1 ∧
    amount (charge h 0 h 0 r) (left h r) (right h r) 0 1 + 1 = dormant h r := by
  have t := bigBase h nh
  have w : 6*h*(2*h+3*h)=5*(h*(6*h)) := by grind
  have v : 6*h*(3*h)=3*(h*(6*h)) := by grind
  simp only [amount,charge,left,right,dormant,Nat.sub_self,Nat.sub_zero,
    Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero, w,v]
  rw [Nat.mul_assoc 2 h, Nat.mul_assoc 3 h]
  omega

theorem selectA (h r k l x y j c a b : Nat) (nh : 2≤h) (hr : r≤h)
    (hk : k≤h) (hl : l≤h) (hx : x≤k) (hy : y≤l) (hj : j≤1)
    (hc : c≤j) (ha : a≤1) (hb : b≤1)
    (eq : amount (charge h k l x y) (left h r) (right h r) a b =
        amount (charge h h j r c) (left h r) (right h r) 1 0) :
    a=1 ∧ b=0 ∧ k=h ∧ l=j ∧ x=r ∧ y=c := by
  obtain ⟨p,q⟩ := residues h r nh hr
  obtain ⟨u,v,w⟩ := bits _ _ _ _ _ _ _ _ p q ha hb (by decide) (by decide) (by decide) eq
  exact ⟨u,v,first _ _ _ _ _ _ _ _ (by omega) hk hl hx hy hr hj hc w⟩

theorem selectB (h r k l x y j c a b : Nat) (nh : 2≤h) (hr : r≤h)
    (hk : k≤h) (hl : l≤h) (hx : x≤k) (hy : y≤l) (hj : j≤1)
    (hc : c≤j) (ha : a≤1) (hb : b≤1)
    (eq : amount (charge h k l x y) (left h r) (right h r) a b =
        amount (charge h j h c r) (left h r) (right h r) 0 1) :
    a=0 ∧ b=1 ∧ l=h ∧ k=j ∧ y=r ∧ x=c := by
  obtain ⟨p,q⟩ := residues h r nh hr
  obtain ⟨u,v,w⟩ := bits _ _ _ _ _ _ _ _ p q ha hb (by decide) (by decide) (by decide) eq
  exact ⟨u,v,second _ _ _ _ _ _ _ _ (by omega) hk hl hx hy hr hj hc w⟩

end Adjacent

#print axioms Adjacent.bits
#print axioms Adjacent.bigBase
#print axioms Adjacent.residues
#print axioms Adjacent.offsets
#print axioms Adjacent.selectA
#print axioms Adjacent.selectB
