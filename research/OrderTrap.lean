import Init

/-!
Arithmetic behind the eight-column cancellation in bundle/order-trap.md.
Labels are edge indices, not field elements. No modular reduction is used.
-/
namespace OrderTrap

def low (x h a : Int) := (2*a+1)*x+a*h
def high (x h a : Int) := (2*a+1)*x+(a+1)*h
def p₂ (x a : Int) := (2*a+1)*x^2
def p₃ (x c a : Int) := (2*a+1)^2*x^3 - a*(a+1)*c

theorem jump₁ (x h a : Int) :
    high x h a - low x h a = (x+h)-x := by
  unfold high low
  grind

theorem jump₂ (x h a : Int) :
    (high x h a)^2 - (low x h a)^2 = p₂ (x+h) a - p₂ x a := by
  unfold high low p₂
  grind

theorem jump₃ (x h c a : Int) :
    (high x h a)^3 - (low x h a)^3 = p₃ (x+h) (c+h^3) a - p₃ x c a := by
  unfold high low p₃
  grind

/-- The row is fixed on one face. The geometric potential consists of
terms independent of that digit plus its multiple by the row label. -/
theorem geometric (x h s row t digit : Int) :
    row*(s+x+h)-row*(s+x) =
      (t+row*(digit+h))-(t+row*digit) := by grind

def mix (p q r s u v w z : Int) := p*u+q*v+r*w+s*z

theorem equalPowers (x h c a row d t digit p q r s : Int) :
    mix p q r s (row*(d+x+h)) (high x h a) ((high x h a)^2) ((high x h a)^3) -
      mix p q r s (t+row*(digit+h)) (x+h) (p₂ (x+h) a) (p₃ (x+h) (c+h^3) a) =
    mix p q r s (row*(d+x)) (low x h a) ((low x h a)^2) ((low x h a)^3) -
      mix p q r s (t+row*digit) x (p₂ x a) (p₃ x c a) := by
  have e₁ := jump₁ x h a
  have e₂ := jump₂ x h a
  have e₃ := jump₃ x h c a
  have e₀ := geometric x h d row t digit
  unfold mix
  grind

/-- Pair equal terms across the four groups in one row.
Constants cancel inside each group, with opposite signs on its two columns.
Variable parts cancel on the two pairs of parallel sides. -/
def pair (a u v : Int) := (a+u)-(a+v)

theorem face (a b c d u v w z : Int) :
    pair a u w - pair b u z - pair c v w + pair d v z = 0 := by
  unfold pair
  omega

/-- Residues of the two labels of a bit flip identify both bit and side
for the eighteen-bit example. The high label has residue -18 times 2^i. -/
def residues :=
  (List.range 18).flatMap fun i =>
    [(18 * 2^i : Nat) % 37, (19 * 2^i : Nat) % 37]

theorem allDistinct : residues.Nodup := by decide +kernel

end OrderTrap

#print axioms OrderTrap.jump₁
#print axioms OrderTrap.jump₂
#print axioms OrderTrap.jump₃
#print axioms OrderTrap.geometric
#print axioms OrderTrap.equalPowers
#print axioms OrderTrap.face
#print axioms OrderTrap.allDistinct
