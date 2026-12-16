import Separator.Theorem

/-! Allocate the radii by two indices. Stage j has a previous clique with
at most m / 2^j vertices outside. Scale g measures the size of a ball
truncated at that complement. A scale is visited in at most g+1 stages. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {A U : V → Prop} {d : V → Nat}
  {a m W L j g u : Nat}

def scaleLimit (a L g : Nat) := 80*a*(L+1)/(g+1)

def allowance (a L j : Nat) :=
  total (List.range (L+1)) (fun g=>one (j≤g)*scaleLimit a L g)

def endTime (a L j : Nat) := 2*allowance a L j+20

def loss (a L j : Nat) := 2*(endTime a L j+1)

def tailTime (a L j : Nat) :=
  total (List.range (L+1)) (fun i=>one (j≤i)*loss a L i)

def radius (a L : Nat) := 512*a*(L+1)*(L+1)

theorem dropStage (a : Nat) (now : j ≤ L) :
    tailTime a L j = loss a L j + tailTime a L (j+1) := by
  have e := totalOne (List.nodup_range (n:=L+1)) j (loss a L)
  rw [yes (List.mem_range.mpr (by omega : j<L+1)),Nat.one_mul] at e
  unfold tailTime
  rw [←e,←addTotal]
  apply changeTotal
  intro i _
  unfold one
  split <;> split <;> split <;> simp <;> omega

theorem headCharge (L g : Nat) :
    total (List.range (L+1)) (fun j=>one (j ≤ g)) ≤ g+1 := by
  have e := massWindow (List.range (L+1)) List.nodup_range 0 (g+1)
  apply Nat.le_trans _ e
  exact lessTotal (by intro i _; simp [Nat.lt_succ_iff])

theorem allowanceTotal (a L : Nat) :
    total (List.range (L+1)) (allowance a L) ≤ (L+1)*(80*a*(L+1)) := by
  unfold allowance
  rw [swapTotal (List.range (L+1)) (List.range (L+1))
        (fun j g=>one (j≤g)*scaleLimit a L g)]
  have val := constTotal (List.range (L+1)) (80*a*(L+1))
  rw [List.length_range] at val
  refine Nat.le_trans ?_ (Nat.le_of_eq val)
  apply lessTotal
  intro g _
  rw [totalMul,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (headCharge L g))
    (Nat.div_mul_le_self _ _)

theorem capStages (abig : 1 ≤ a) (L : Nat) :
    tailTime a L 0 + 1 ≤ radius a L := by
  have price (i : Nat) : loss a L i = 4*allowance a L i+42 := by unfold loss endTime; omega
  unfold tailTime
  simp only [Nat.zero_le,one,ite_true,Nat.one_mul,price,addTotal,mulTotal,
    constTotal,List.length_range]
  have h := Nat.mul_le_mul_left 4 (allowanceTotal a L)
  have pos : L+1 ≤ a*(L+1)*(L+1) :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_right (L+1) abig)
      (Nat.le_mul_of_pos_right _ (by omega))
  unfold radius
  grind

def bin (m g u : Nat) := 2^g*u ≤ m ∧ m < 2^(g+1)*u

theorem findBin (small : 2^j*u ≤ m) (pos : 0 < u) (big : m ≤ 2^L) :
    ∃ g, j ≤ g ∧ g ≤ L ∧ bin m g u := by
  obtain ⟨r,first,least⟩ := leastNat (fun r=>m < 2^r*u)
    (n:=L+1) (by
      change m < 2^(L+1)*u
      rw [Nat.pow_succ]
      have := Nat.le_mul_of_pos_right (2^(L+1)) pos
      rw [Nat.pow_succ] at this
      have := Nat.two_pow_pos L; omega)
  have after : j < r := by
    apply Nat.lt_of_not_ge
    intro rj
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) rj)
    omega
  have le : r ≤ L+1 := least _ (by
    have := Nat.le_mul_of_pos_right (2^(L+1)) pos
    rw [Nat.pow_succ]
    rw [Nat.pow_succ] at this
    have := Nat.two_pow_pos L; omega)
  cases r with
  | zero => omega
  | succ g =>
    refine ⟨g,by omega,by omega,?_,first⟩
    exact Nat.le_of_not_lt (fun t=>by have := least g t; omega)

theorem tally {l : List Nat} {U : Nat → Nat} (pos : ∀ i, i∈l → 0 < U i)
    (bound : ∀ i, i∈l → 2^j * U i ≤ m) (n : m ≤ 2^L)
    (each : ∀ g, j ≤ g → g ≤ L →
      mass l (fun i=>bin m g (U i)) ≤ scaleLimit a L g) :
    l.length ≤ allowance a L j := by
  have card : total l (fun _=>1)=l.length := by simp
  rw [←card]
  let f := fun g i=>one (j≤g)*one (bin m g (U i))
  have ex : total l (fun _=>1) ≤ total l (fun i=>total (List.range (L+1))
      (fun g=>f g i)) := by
    apply lessTotal
    intro i hi
    obtain ⟨g,jg,gl,ok⟩ := findBin (bound i hi) (pos i hi) n
    have h := totalTerm (fun g=>f g i) (l:=List.range (L+1))
      (List.mem_range.mpr (by omega : g<L+1))
    simpa [f,jg,ok] using h
  rw [swapTotal l (List.range (L+1)) (fun i g=>f g i)] at ex
  apply Nat.le_trans ex
  apply lessTotal
  intro g hg
  unfold f
  rw [mulTotal]
  by_cases jg : j≤g
  · exact Nat.mul_le_mul_left _ (each g jg (Nat.le_of_lt_succ (List.mem_range.mp hg)))
  · simp [jg]

end
end Separator
