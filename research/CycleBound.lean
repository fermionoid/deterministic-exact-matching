import CycleArc

/-!
Parameter choice for the arc LP rounding theorem. The cube inequality
avoids introducing a real-number implementation of the cube root.
-/
namespace CycleCore

def cube (a : Int) := a*a*a

theorem cubeMono {x y : Int} (h : 0 ≤ x) (le : x ≤ y) : cube x ≤ cube y := by
  have k : 0≤y := by omega
  have a := Int.mul_le_mul_of_nonneg_right le h
  have b := Int.mul_le_mul_of_nonneg_left le k
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.le_trans a b) h)
    (Int.mul_le_mul_of_nonneg_left le (Int.mul_nonneg k k))

private theorem leastIndex (P : Nat → Prop) (a : Nat) (h : P a) :
    ∃ j, P j ∧ (j=0 ∨ ¬P (j-1)) := by
  induction a with
  | zero => exact ⟨0,h,.inl rfl⟩
  | succ i ih =>
    by_cases ok : P i
    · exact ih ok
    · exact ⟨i+1,h,.inr ok⟩

theorem cubeIndex (X A : Int) (pos : 0 < X) (small : X≤A) :
    ∃ r : Nat, 0 < r ∧ A ≤ cube r * X ∧ cube r * X ≤ 8*A := by
  have high : A ≤ cube (A.toNat:Int)*X := by
    rw [Int.toNat_of_nonneg (by omega)]
    have a : A≤A*A := by
      have t := Int.mul_le_mul_of_nonneg_left (show 1≤A by omega) (show 0≤A by omega)
      simpa using t
    have b : A≤cube A := Int.le_trans a
      (Int.mul_le_mul_of_nonneg_right a (by omega))
    have c := Int.mul_le_mul_of_nonneg_left (show 1≤X by omega) (show 0≤cube A by omega)
    rw [Int.mul_one] at c
    omega
  obtain ⟨r,lo,prev⟩ := leastIndex (fun i => A≤cube i*X) A.toNat high
  have nz : 0 < r := by
    apply Classical.byContradiction
    intro bad
    have eq : r=0 := by omega
    simp [cube,eq] at lo
    omega
  refine ⟨r,nz,lo,?_⟩
  by_cases first : r=1
  · simp [first,cube]
    omega
  have last : cube ((r-1:Nat):Int)*X < A :=
    Int.not_le.mp (prev.resolve_left (by omega))
  let t := ((r-1:Nat):Int)
  have c := cubeMono (show 0≤(r:Int) by omega) (show (r:Int)≤2*t by unfold t; omega)
  have d := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt pos)
  have eq : cube (2*t)*X = 8*(cube t*X) := by unfold cube; grind
  rw [eq] at d
  change cube t*X < A at last
  omega

private theorem charges (X A r Q m : Int) (hp : 0 < X) (hr : 0 < r)
    (hq : 0 < Q) (hm : 0 ≤ m)
    (low : A ≤ cube r * X) (high : cube r * X ≤ 8*A)
    (paid : r*r*(Q*m) ≤ r*r*((4*r+1)*X)+2*A) :
    cube (Q*m) ≤ 2744*A*(X*X) := by
  have r1 : X ≤ r*X := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤r by omega) (Int.le_of_lt hp)
    simpa using this
  have p : 0 < r*r := Int.mul_pos hr hr
  have a := Int.mul_le_mul_of_nonneg_left r1 (Int.le_of_lt p)
  have eq1 : r*r*((4*r+1)*X) = 4*(cube r*X)+ r*r*X := by unfold cube; grind
  have eq2 : r*r*(7*r*X)=7*(cube r*X) := by unfold cube; grind
  have eq3 : r*r*(r*X)=cube r*X := by unfold cube; grind
  have le : Q*m ≤ 7*r*X := by
    apply Int.le_of_mul_le_mul_left _ p
    omega
  have b := cubeMono (Int.mul_nonneg (Int.le_of_lt hq) hm) le
  have eq4 : cube (7*r*X) = 343*(cube r*X)*(X*X) := by unfold cube; grind
  have c := Int.mul_le_mul_of_nonneg_right high (Int.mul_nonneg
    (Int.le_of_lt hp) (Int.le_of_lt hp))
  have eq5 : 2744*A*(X*X)=343*(8*A*(X*X)) := by grind
  have eq6 : 343*(cube r*X)*(X*X)=343*(cube r*X*(X*X)) := by grind
  omega

namespace Net
variable {V A : Type} (G : Net V A)

theorem positions (vs : List V) (es : List A) (mu : Int)
    (h : G.Multiplicity es mu) (inc : G.Inside vs es) :
    (es.length:Int) ≤ mu*((vs.length:Int)*vs.length) := by
  have rect := G.rectangle vs es mu h inc (fun _ => True) (fun _ => True)
  have allTrue {X : Type} (xs : List X) : List.filter (fun _ => true) xs = xs := by
    induction xs with
    | nil => rfl
    | cons e t ih => simp [ih]
  simp [keepLength,keep,Int.mul_assoc,allTrue] at rect
  exact rect

/-- Let X be the total fractional mass with common denominator Q,
with coordinates in [0,1] and positive sum. If N is the vertex count,
the number t of deletions satisfies t^3 ≤ 14^3 mu N^2 X^2.
The last assertion is an explicit certificate on all negative walks. -/
theorem arcCube (vs : List V) (es : List A) (Q : Nat) (mu : Int)
    (hq : 0<Q) (hm : 0≤mu)
    (inc : G.Inside vs es) (all : ∀ e, e ∈ es) (mult : G.Multiplicity es mu)
    (ce : ∀ e, G.cost e≤1) (nn : ∀ e, 0≤G.pen e)
    (unit : ∀ e, G.pen e ≤ Q) (pos : 0 < total G.pen es)
    (cov : G.Cover Q) :
    ∃ lab : V → Int,
      cube (total (G.deleted lab) es)*((Q:Int)*Q) ≤
        2744*mu*((vs.length:Int)*vs.length)*(total G.pen es*total G.pen es) ∧
      ∀ u xs, G.Walk u xs u → total G.cost xs < 0 →
        ∃ e ∈ xs, e ∈ es ∧ G.deleted lab e=1 := by
  let B := mu*((vs.length:Int)*vs.length)
  let X := total G.pen es
  have bx : X ≤ B*Q := Int.le_trans (budget _ Q unit es)
    (Int.mul_le_mul_of_nonneg_right (G.positions vs es mu mult inc) (by omega))
  obtain ⟨r,hr,lo,hi⟩ := cubeIndex X (B*Q) pos bx
  obtain ⟨lab,paid,hit⟩ := G.arcRounding vs es r Q mu hr hq hm inc all mult ce nn cov
  let t := total (G.deleted lab) es
  have nt : 0 ≤ t := positive _ (by intro e; unfold deleted; split <;> omega) es
  have repr : 2*mu*(Q:Int)*((vs.length:Int)*vs.length)=2*(B*Q) := by unfold B; grind
  rw [repr] at paid
  have z := charges X (B*Q) r Q t pos (by omega) (by omega) nt lo hi paid
  refine ⟨lab,?_,hit⟩
  apply Int.le_of_mul_le_mul_left _ (show 0 < (Q:Int) by omega)
  have a : cube ((Q:Int)*t) = (Q:Int)*(cube t*((Q:Int)*Q)) := by unfold cube; grind
  have b : 2744*(B*Q)*(X*X) =
      (Q:Int)*(2744*mu*((vs.length:Int)*vs.length)*(X*X)) := by unfold B; grind
  rw [a,b] at z
  exact z

end Net
end CycleCore

#print axioms CycleCore.cubeMono
#print axioms CycleCore.cubeIndex
#print axioms CycleCore.Net.positions
#print axioms CycleCore.Net.arcCube
