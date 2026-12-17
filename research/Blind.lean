import Init

/-!
Arithmetic of the vertex-prime test in bundle/blind.md.
The multiplicative divisibility property of a prime is an explicit premise.
No assertion that a particular input has the required expansion is assumed
by the arithmetic itself.
-/
namespace Blind

def PrimeRule (p : Int) :=
  1 < p ∧ ∀ a b : Int, p ∣ a*b → p ∣ a ∨ p ∣ b

theorem rankOne (a b c d : Int) : (a*c)*(b*d)-(a*d)*(b*c)=0 := by
  grind

/-- The determinant of the active square is linear in the common offset. -/
theorem square (a b c d z : Int) :
    (a*c+z)*(b*d+z)-(a*d+z)*(b*c+z)=z*((a-b)*(c-d)) := by
  grind

theorem otherLabel {l p a : Int} (lo : 1≤l)
    (hp : l≤p ∧ p<2*l) (ha : l≤a ∧ a<2*l) (ne : a≠p) : ¬ p ∣ a := by
  intro h
  have step := Int.dvd_sub h (Int.dvd_refl p)
  have lt : (a-p).natAbs < p.natAbs := by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs step lt
  omega

theorem gap {l p a b : Int} (hp : l≤p ∧ p<2*l)
    (ha : l≤a ∧ a<2*l) (hb : l≤b ∧ b<2*l) (ne : a≠b) : ¬ p ∣ a-b := by
  intro h
  have lt : (a-b).natAbs < p.natAbs := by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h lt
  omega

theorem avoidProd {p : Int} (pr : PrimeRule p) (s : List Int)
    (ok : ∀ a ∈ s, ¬ p ∣ a) : ¬ p ∣ s.prod := by
  induction s with
  | nil =>
    simp only [List.prod_nil]
    intro h
    have hp := pr.1
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    omega
  | cons a t ih =>
    intro h
    rw [List.prod_cons] at h
    rcases pr.2 _ _ h with l|r
    · exact ok a (by simp) l
    · exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) r

theorem hitProd {p : Int} (s : List Int)
    (hit : ∃ a ∈ s, p ∣ a) : p ∣ s.prod := by
  obtain ⟨a,ha,h⟩ := hit
  obtain ⟨l,t,rfl⟩ := List.append_of_mem ha
  rw [List.prod_append,List.prod_cons]
  exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left h)

theorem hitSum {p : Int} (s : List (List Int))
    (hits : ∀ t ∈ s, ∃ a ∈ t, p ∣ a) : p ∣ (s.map List.prod).sum := by
  induction s with
  | nil => simp
  | cons t rest ih =>
    rw [List.map_cons,List.sum_cons]
    exact Int.dvd_add (hitProd t (hits t (by simp)))
      (ih (fun x h => hits x (List.mem_cons_of_mem _ h)))

/-- One term avoids the chosen prime. Every other contribution contains
a multiple. Terms above this degree are arbitrary integers. -/
theorem detect {p z : Int} (pr : PrimeRule p) (nz : z ≠ 0) (hz : p ∣ z)
    (d : Nat) (first : List Int) (others : List (List Int)) (tail : Int)
    (ok : ∀ a ∈ first, ¬ p ∣ a)
    (hits : ∀ t ∈ others, ∃ a ∈ t, p ∣ a) :
    z^d * (first.prod+(others.map List.prod).sum+z*tail) ≠ 0 := by
  apply Int.mul_ne_zero (Int.pow_ne_zero nz)
  intro h
  have rest := Int.dvd_add (hitSum others hits) (Int.dvd_mul_of_dvd_left (c:=tail) hz)
  have neg : p ∣ -first.prod := by
    rw [show -first.prod=(others.map List.prod).sum+z*tail by omega]
    exact rest
  exact avoidProd pr first ok (by simpa using neg)

/-- A length-three replacement with one scalar per vertex. -/
theorem through (w : Int) :
    (1+1*(w-1))*(1+0*1)=w ∧ 1+(w-1)*0=1 := by
  constructor <;> grind

end Blind

#print axioms Blind.rankOne
#print axioms Blind.square
#print axioms Blind.otherLabel
#print axioms Blind.gap
#print axioms Blind.avoidProd
#print axioms Blind.hitProd
#print axioms Blind.hitSum
#print axioms Blind.detect
#print axioms Blind.through
