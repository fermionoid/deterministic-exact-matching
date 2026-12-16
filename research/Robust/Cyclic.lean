import Robust.Repeat

/-! The stabilizer of attainable residues is an integer subgroup.
Each nonsymmetric shift adds at least one new residue. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {d : Nat} {Q Z : Int → Prop} {x₀ u v : Int}

def Periodic (Q : Int → Prop) (d : Nat) :=
  ∀ x y : Int, x%(d:Int)=y%(d:Int) → (Q x ↔ Q y)

def Shift (Q : Int → Prop) (u : Int) := ∀ x,Q x → Q (x+u)

theorem timesShift (g : Shift Q u) (k : Nat) : Shift Q ((k:Int)*u) := by
  intro x hx
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := g _ ih
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc]
    exact h

theorem minusShift (dpos : 0<d) (per : Periodic Q d) (g : Shift Q u) :
    Shift Q (-u) := by
  intro x hx
  have work := timesShift g (d-1) _ hx
  have eq : x+((d-1:Nat):Int)*u = u*(d:Int)+(x+ -u) := by
    rw [show ((d-1:Nat):Int)=(d:Int)-1 by omega,Int.sub_mul,Int.one_mul,
        Int.mul_comm (d:Int)]
    omega
  rw [eq] at work
  apply (per _ _ _).mp work
  rw [Int.add_comm,Int.add_mul_emod_self_right]

theorem shiftGroup (dpos : 0<d) (per : Periodic Q d) : Universal (Shift Q) := by
  refine ⟨by intro i hi;simpa using hi,?_⟩
  intro u v hv hw i hi
  have := minusShift dpos per hw _ (hv i hi)
  rwa [show i+(u-v)=i+u+ -v by omega]

def width (d : Nat) (Q : Int → Prop) :=
  mass (List.range d) (fun i=>Q (i:Int))

theorem widthCeiling (d : Nat) (Q : Int → Prop) : width d Q ≤ d := by
  have h : total (List.range d) (fun i=>one (Q (i:Int))) ≤ total (List.range d) (fun _=>1) :=
    lessTotal (fun _ _=>bit _)
  rw [constTotal,List.length_range,Nat.mul_one] at h; exact h

theorem widthFloor (dpos : 0<d) (zero : Q 0) : 1≤width d Q := by
  have h := totalTerm (fun i : Nat=>one (Q (i:Int))) (List.mem_range.mpr dpos)
  simp only [Int.natCast_zero,yes zero] at h
  exact h

theorem addWidth (dpos : 0<d) (per : Periodic Q d) (new : Periodic Z d)
    (sub : ∀ i,Q i → Z i) (extra : Z x₀) (noQ : ¬Q x₀) :
    width d Q+1 ≤ width d Z := by
  let k := (x₀%(d:Int)).toNat
  have a := Int.emod_nonneg x₀ (show (d:Int)≠0 by omega)
  have b := Int.emod_lt_of_pos x₀ (show (0:Int)<d by omega)
  have same : (k:Int)%(d:Int)=x₀%(d:Int) := by
    have val : (k:Int)=x₀%(d:Int) := by exact Int.toNat_of_nonneg a
    rw [val,Int.emod_emod]
  have mem : k ∈ List.range d := List.mem_range.mpr (by unfold k;omega)
  have chosen := (new _ _ same).mpr extra
  have gone : ¬Q (k:Int) := mt (per _ _ same).mp noQ
  have count := totalOne (List.nodup_range (n:=d)) k (fun _=>1)
  simp only [Nat.mul_one,yes mem] at count
  unfold width mass
  refine Nat.le_trans (Nat.le_of_eq (congrArg (_+·) count.symm)) ?_
  rw [←addTotal]
  apply lessTotal
  intro i _
  by_cases ik : i=k
  · subst i;simp [chosen,gone]
  by_cases q : Q (i:Int)
  · simp [ik,q,sub _ q]
  · simp [ik,q]

end
end Robust
