import Recovery.Multiplicity

/-! Subtract the largest feasible multiple of one perfect matching. A
common integer scale ensures a new zero or a tight nontrivial cut. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

variable {s t : Nat}

theorem commonScale (n : Nat) :
    ∃ s, 0 < s ∧ ∀ a, 0 < a → a ≤ n → a ∣ s := by
  induction n with
  | zero => exact ⟨1,by decide,by intro a l u; omega⟩
  | succ n ih =>
    obtain ⟨s,pos,h⟩ := ih
    refine ⟨s*(n+1),Nat.mul_pos pos (by omega),?_⟩
    intro a l u
    by_cases e : a=n+1
    · rw [e]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (h a l (by omega)) (Nat.dvd_mul_right _ _)

theorem largestBelow (P : Nat → Prop) (b : Nat) (zero : P 0) :
    ∃ n, n ≤ b ∧ P n ∧ (n=b ∨ ¬P (n+1)) := by
  obtain ⟨d,⟨n,le,ok,h⟩,mn⟩ := leastNat
    (fun d=>∃ n, n ≤ b ∧ P n ∧ n+d=b) (n:=b) ⟨0,by omega,zero,by omega⟩
  refine ⟨n,le,ok,?_⟩
  by_cases eq : n=b
  · exact .inl eq
  right
  intro inc
  have := mn (d-1) ⟨n+1,by omega,inc,by omega⟩
  omega

theorem lastInteger {a v : Nat} (ok : s*r+t*a ≤ s*v+t)
    (fail : s*v+(t+1) < s*r+(t+1)*a)
    (dvd : ∀ j, 0 < j → j ≤ a → j ∣ s) :
    1 < a ∧ s*r+t*a=s*v+t := by
  rw [Nat.succ_mul] at fail
  have big : 1 < a := by omega
  refine ⟨big,?_⟩
  obtain ⟨z,h⟩ := dvd (a-1) (by omega) (by omega)
  have e : a=(a-1)+1 := by omega
  have ta : t*a = (a-1)*t+t := by
    conv => lhs; rw [e,Nat.mul_add,Nat.mul_comm t (a-1),Nat.mul_one]
  have sv : s*v=(a-1)*(z*v) := by rw [h,Nat.mul_assoc]
  have sr : s*r=(a-1)*(z*r) := by rw [h,Nat.mul_assoc]
  have bound : (a-1)*(z*v) < (a-1)*(z*r+t+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
    omega
  have eq := (Nat.mul_lt_mul_left (show 0<a-1 by omega)).mp bound
  have lo := Nat.mul_le_mul_left (a-1) (show z*v ≤ z*r+t by omega)
  rw [Nat.mul_add] at lo
  omega

def Tight (G : Graph V) (D : V → Prop) (k : Nat) (y : V → V → Nat) :=
  ∃ S, Inside S D ∧ OddNat (size G S) ∧ 1 < size G S ∧
    1 < size G (rest D S) ∧ across G y S=k

def Drops (x y : V → V → Nat) := ∃ i j, 0 < x i j ∧ y i j=0

structure FitsScale (G : Graph V) (D : V → Prop) (x : V → V → Nat)
    (p : V → V) (r s t : Nat) : Prop where
  room : ∀ i, D i → t ≤ s*x i (p i)
  cuts : ∀ S, Inside S D → OddNat (size G S) →
    s*r+t*across G (mark D p) S ≤ s*across G x S+t

theorem supportUnit (fr : Frame G D r x) (hp : Covers D x p) :
    Frame G D 1 (mark D p) :=
  markFrame G (fr.stable hp) hp.1 (fun i di=>Ne.symm (fr.other (hp.2 i di)))

theorem residual (fr : Frame G D r x) (hp : Covers D x p)
    (ok : FitsScale G D x p r s t) (eq : s*r=k+t) :
    ∃ y, Difference s t x y (mark D p) ∧ Fractional G D k y := by
  let y := fun i j => s*x i j-t*mark D p i j
  have h : Difference s t x y (mark D p) := by
    intro i j
    have u : t*mark D p i j ≤ s*x i j := by
      by_cases em : D i ∧ j=p i
      · rw [em.2,markYes em.1 p,Nat.mul_one]
        exact ok.room i em.1
      · simp [mark,em]
    exact (Nat.sub_add_cancel u).symm
  refine ⟨y,h,h.frame fr (supportUnit fr hp) eq,?_⟩
  intro S sub odd
  have := ok.cuts S sub odd
  have := h.cut G S
  omega

theorem lastStep (fr : Frame G D r x) (hp : Covers D x p)
    (ok : FitsScale G D x p r s t) (eq : s*r=k+t)
    (diff : Difference s t x y (mark D p))
    (dvd : ∀ a, 0 < a → a ≤ G.vs.length → a ∣ s)
    (last : ¬FitsScale G D x p r s (t+1)) :
    Drops x y ∨ Tight G D k y := by
  by_cases drop : Drops x y
  · exact .inl drop
  right
  apply Classical.byContradiction
  intro none
  apply last
  constructor
  · intro i di
    have d := diff i (p i)
    rw [markYes di p,Nat.mul_one] at d
    have : y i (p i) ≠ 0 := fun e=>drop ⟨i,p i,hp.2 i di,e⟩
    omega
  · intro S sub odd
    apply Nat.le_of_not_gt
    intro bad
    have lim := Nat.le_trans (markCutMax G sub p) (boundSize G S)
    obtain ⟨large,tie⟩ := lastInteger (ok.cuts S sub odd) bad
      (fun a pos le=>dvd a pos (Nat.le_trans le lim))
    have here : 1 < size G S := Nat.lt_of_lt_of_le large (markCutMax G sub p)
    rw [(divideRest sub).equal (supportUnit fr hp)] at large
    have there : 1 < size G (rest D S) := Nat.lt_of_lt_of_le large
      (markCutMax G (divideRest sub).right p)
    have := diff.cut G S
    exact none ⟨S,sub,odd,here,there,by omega⟩

theorem peel (fr : Fractional G D r x) (pos : 0 < r) :
    ∃ s t k p y, 0 < s ∧ s*r=k+t ∧ Covers D x p ∧
      Difference s t x y (mark D p) ∧ Fractional G D k y ∧
      (k=0 ∨ Drops x y ∨ Tight G D k y) := by
  obtain ⟨p,hp⟩ := fr.support pos
  obtain ⟨s,sp,dvd⟩ := commonScale G.vs.length
  have zero : FitsScale G D x p r s 0 := by
    refine ⟨fun _ _=>Nat.zero_le _,?_⟩
    intro S sub odd
    simpa using Nat.mul_le_mul_left s (fr.odd S sub odd)
  obtain ⟨t,le,ok,last⟩ :=
    largestBelow (FitsScale G D x p r s) (s*r) zero
  let k := s*r-t
  have eq : s*r=k+t := (Nat.sub_add_cancel le).symm
  obtain ⟨y,diff,out⟩ := residual fr.toFrame hp ok eq
  refine ⟨s,t,k,p,y,sp,eq,hp,diff,out,?_⟩
  rcases last with e|l
  · exact .inl (by omega)
  exact .inr (lastStep fr.toFrame hp ok eq diff dvd l)

end
end Recovery
