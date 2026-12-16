import Robust.Residues

/-! Combine the interval of multiples and the set of residues. Every
admissible change in a sufficiently wide interval can be corrected. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {d : Nat} {l t u v : Int}

def leftEnd (d j : Nat) (t : Int) := t-(j:Int)*d
def rightEnd (d k : Nat) (l : Int) := l+(k:Int)*d

theorem countSmall (dp : 0<d) (dr : d≤r) (jk : j+k=r) :
    (j:Int)*d + (k:Int)*d = ((d-1:Nat):Int)*r+r ∧
    ((d-1:Nat):Int)*r ≤ (r:Int)*r ∧
    (j:Int)*d ≤ (r:Int)*r ∧ (k:Int)*d ≤ (r:Int)*r := by
  have jle := Nat.mul_le_mul (show j≤r by omega) dr
  have kle := Nat.mul_le_mul (show k≤r by omega) dr
  have dle := Nat.mul_le_mul_right r (show d-1≤r by omega)
  refine ⟨?_,by omega,by omega,by omega⟩
  rw [←Int.add_mul,←Int.natCast_add,jk,show ((d-1:Nat):Int)=(d:Int)-1 by omega,
    Int.sub_mul,Int.one_mul,Int.mul_comm (d:Int)]
  omega

theorem windowWidth (dp : 0<d) (dr : d≤r) (jk : j+k=r)
    (sat : Saturated G D c b r d W l t) :
    -(r:Int)*r ≤ leftEnd d j t ∧ leftEnd d j t+(r:Int) ≤ rightEnd d k l ∧
      rightEnd d k l ≤ (r:Int)*r := by
  obtain ⟨sum,_,f,g⟩ := countSmall dp dr jk
  have h := sat.hi
  have lo := sat.lo
  have cap := sat.cap
  unfold leftEnd rightEnd;rw [Int.neg_mul]
  omega

theorem payWindow (hb : PM G b) (dp : 0<d)
    (first : Reserve G c b P d j k)
    (dis : ∀ i, P i → ¬W i)
    (low : leftEnd d j t ≤ u) (high : u ≤ rightEnd d k l)
    (res : residues G c b W d l t u) :
    Realizes G c b (eitherPart P W) u := by
  obtain ⟨z,get,lb,ub,eq⟩ := res
  have rem : (d:Int) ∣ u-z :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm)
  obtain ⟨f,h⟩ := rem
  unfold leftEnd at low
  unfold rightEnd at high
  have de : (0:Int)<d := by omega
  rw [Int.mul_comm] at h
  have lq : -(j:Int) ≤ f := by
    apply Int.le_of_mul_le_mul_right _ de
    rw [Int.neg_mul];omega
  have hq : f ≤ (k:Int) := Int.le_of_mul_le_mul_right (by omega) de
  have pay := Realizes.add hb (first f lq hq) get dis
  rwa [show f*(d:Int)+z=u by omega] at pay

theorem payChange [DecidableEq V] (hb : PM G b) (dp : 0<d)
    (first : Reserve G c b P d j k) (sat : Saturated G D c b (2*R+1) d W l t)
    (dis : ∀ i, P i → ¬W i)
    (sd : Stable D b) (fast : Fast G (rest D W) o R (4*R+4))
    (hf : PM G f) (fo : Outside b f (rest D W))
    (low : leftEnd d j t ≤ -change G c b f) (high : -change G c b f ≤ rightEnd d k l) :
    Realizes G c b (eitherPart P W) (-change G c b f) := by
  have per := residuePeriod G c b W d l t
  have group := shiftGroup dp per
  have h : Shift (residues G c b W d l t) (change G c b f) :=
    localGeneration hb (restStable sd sat.stable) fast group sat.endState hf fo
  have z := minusShift dp per h 0 (zeroResidue hb c W d sat.lo sat.hi)
  rw [Int.zero_add] at z
  exact payWindow hb dp first dis low high z

end
end Robust
