import Robust.Gains

/-! Disjoint changes of the same magnitude give an interval of multiples,
even when the signs are mixed. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {d l : Nat}

def Reserve (G : Graph V) (c : Color V) (b : V → V) (W : V → Prop)
    (d j k : Nat) :=
  ∀ t : Int, -(j : Int) ≤ t → t ≤ (k : Int) → Realizes G c b W (t*(d:Int))

theorem startReserve (hb : PM G b) (c : Color V) (d : Nat) :
    Reserve G c b (fun _=>False) d 0 0 := by
  intro t lo hi
  have h : t=0 := by omega
  rw [h,Int.zero_mul]
  exact zeroChange hb c _

theorem moreReserve (hb : PM G b) (res : Reserve G c b W d j k)
    (hp : PM G p) (out : Outside b p (rest D W)) (eq : (change G c b p).natAbs=d) :
    ∃ u v, u+v=j+k+1 ∧ Reserve G c b (eitherPart W (diff b p)) d u v := by
  have get : Realizes G c b (diff b p) (change G c b p) := ⟨p,hp,atDiff _ _,rfl⟩
  have trivial (t : Int) (lo : -(j:Int) ≤ t) (hi : t ≤ (k:Int)) :
      Realizes G c b (eitherPart W (diff b p)) (t*(d:Int)) :=
    (res t lo hi).enlarge (fun _ w=>.inl w)
  by_cases pos : 0 ≤ change G c b p
  · refine ⟨j,k+1,by omega,?_⟩
    intro t lo hi
    by_cases h : t ≤ (k:Int)
    · exact trivial t lo h
    have u := Realizes.add hb (res (t-1) (by omega) (by omega)) get (shortStep out).2
    have same : change G c b p=(d:Int) := by omega
    rw [same,Int.sub_mul,Int.one_mul,Int.sub_add_cancel] at u
    exact u
  · refine ⟨j+1,k,by omega,?_⟩
    intro t lo hi
    by_cases h : -(j:Int) ≤ t
    · exact trivial t h hi
    have u := Realizes.add hb (res (t+1) (by omega) (by omega)) get (shortStep out).2
    have same : change G c b p= -(d:Int) := by omega
    rw [same,Int.add_mul,Int.one_mul,Int.add_neg_cancel_right] at u
    exact u

def Collected (G : Graph V) (c : Color V) (b : V → V) (D : V → Prop)
    (r d : Nat) :=
  ∃ W j k, Inside W D ∧ Stable W b ∧ size G W ≤ 2*r*r ∧
    j+k=r ∧ Reserve G c b W d j k

def Omit (G : Graph V) (c : Color V) (b : V → V) (D : V → Prop)
    (r d : Nat) :=
  ∀ p, PM G p → Outside b p D → Short G b p r → (change G c b p).natAbs≠d

theorem gather (hb : PM G b) (D : V → Prop) (r d : Nat) (W : V → Prop)
    (j k : Nat) (inc : Inside W D) (st : Stable W b)
    (bound : size G W ≤ 2*r*(j+k)) (res : Reserve G c b W d j k) (room : j+k ≤ r) :
    Collected G c b D r d ∨
    ∃ P, Inside P D ∧ Stable P b ∧ size G P ≤ 2*r*(r-1) ∧
      Omit G c b (rest D P) r d := by
  by_cases full : j+k=r
  · exact .inl ⟨W,j,k,inc,st,by rwa [full] at bound,full,res⟩
  by_cases go : ∃ p, PM G p ∧ Outside b p (rest D W) ∧ Short G b p r ∧ (change G c b p).natAbs=d
  case neg =>
    refine .inr ⟨W,inc,st,Nat.le_trans bound (Nat.mul_le_mul_left _ (by omega)),?_⟩
    exact fun p hp out small eq=>go ⟨p,hp,out,small,eq⟩
  obtain ⟨p,hp,out,small,eq⟩ := go
  obtain ⟨i,y,n,step⟩ := moreReserve hb res hp out eq
  refine gather hb D r d (eitherPart W (diff b p)) i y
    (fun v h=>h.elim (inc v) ((shortStep out).1 v)) (stableExtend st hb hp)
    ?_ step (by omega)
  rw [n,Nat.mul_succ]
  exact Nat.le_trans (eitherCount G _ _) (Nat.add_le_add bound small)
termination_by r-(j+k)


def NoSmall (G : Graph V) (c : Color V) (b : V → V) (D : V → Prop)
    (r l : Nat) :=
  ∀ p, PM G p → Outside b p D → Short G b p r →
    (change G c b p).natAbs=0 ∨ l < (change G c b p).natAbs

theorem magnitudes (hb : PM G b) (c : Color V) (r l : Nat) (D : V → Prop) :
    (∃ d, 0<d ∧ d≤l ∧ Collected G c b D r d) ∨
    ∃ W, Inside W D ∧ Stable W b ∧ size G W ≤ 2*r*(r-1)*l ∧
      NoSmall G c b (rest D W) r l := by
  induction l with
  | zero =>
    refine .inr ⟨fun _=>False,by intro; simp,by intro; rfl,by simp [size,mass],?_⟩
    intro p _ _ _; omega
  | succ l ih =>
    rcases ih with ⟨d,dp,dl,col⟩|⟨W,inc,st,pay,avoidEarlier⟩
    · exact .inl ⟨d,dp,by omega,col⟩
    rcases gather hb (rest D W) r (l+1) (fun _=>False) 0 0 (by intro; simp)
      (by intro; rfl) (by simp [size,mass]) (startReserve hb c _) (by omega)
      with ⟨P,i,j,sub,sp,sz,num,hold⟩|⟨P,sub,sp,sz,forbid⟩
    · exact .inl ⟨l+1,by omega,by omega,P,i,j,sub.thenIn (remainIn D W),
        sp,sz,num,hold⟩
    refine .inr ⟨eitherPart W P,fun v h=>h.elim (inc v) (fun e=>(sub v e).1),
      eitherStable st sp,?_,?_⟩
    · rw [Nat.mul_succ]
      exact Nat.le_trans (eitherCount _ _ _) (Nat.add_le_add pay sz)
    · rw [removeBoth]
      intro p hp out small
      have a := avoidEarlier _ hp (restrictOutside (remainIn _ _) out) small
      have o := forbid _ hp out small
      omega

/-- Either the first reserve exists, or a bounded deletion leaves no
change in integer cost under a short switch. -/
theorem firstReserve (hb : PM G b) (c : Color V) (r : Nat) (D : V → Prop) :
    (∃ d, 0<d ∧ d≤r ∧ Collected G c b D r d) ∨
    ∃ W, Inside W D ∧ Stable W b ∧ size G W ≤ 2*r*r*(r-1) ∧
      NoChange G (rest D W) b c (fun v=>v=0) r := by
  rcases magnitudes hb c r r D with yes|⟨W,sub,st,cost,bad⟩
  · exact .inl yes
  refine .inr ⟨W,sub,st,by rw [Nat.mul_right_comm];exact cost,?_⟩
  intro p hp po small
  have := changedAbove hb hp c small
  have := bad _ hp po small
  change change G c b p=0
  omega


end
end Robust
