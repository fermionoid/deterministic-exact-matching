import Robust.Mesh

/-! The vertex budget for a robust component. The witness is used only
to prove that some trial recovers its count. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V} {d : Nat} {l t : Int}

def chargeCap (r : Nat) := max (2*r*r*(r-1)) (2*(4*r*r-r))
def budget (R : Nat) := chargeCap (2*R+1)
def tolerance (R : Nat) := budget R+4*R+4

theorem roomFor {d : Nat} (dp : 0<d) (dr : d≤r) :
    2*r*r + 2*r*(d-1) + 4*(r*r) ≤ chargeCap r := by
  have h := Nat.mul_le_mul_left (2*r) (show d-1+1 ≤ r by omega)
  rw [Nat.mul_succ] at h
  have eq : (4*r)*r=4*(r*r) := Nat.mul_assoc _ _ _
  rw [Nat.mul_assoc 2 r r] at h ⊢
  unfold chargeCap; rw [eq]; omega

theorem afterRemoval (sub : Inside W D) (size : size G W ≤ budget R)
    (fast : Fast G D o R (tolerance R)) : Fast G (rest D W) o R (4*R+4) := by
  apply fast.shrink (remainIn D W)
  have := remainingCost (G:=G) sub
  unfold tolerance;omega

theorem hitNear (hb : PM G b) (sd : Stable D b) (sub : Inside W D)
    (st : Stable W b) (cost : size G W+4*(r*r) ≤ h) (test : Menus G D b c L)
    (sig : Signed c s)
    (close : ∀ f, PM G f → Outside b f (rest D W) →
      change G s b f ≥ -((r:Int)*r)) : Hit G D b c L h := by
  obtain ⟨v,lo,f,hf,fo,e⟩ := optimumExists hb (rest D W) s
  obtain ⟨P,inc,stable,price,opt⟩ := twoPerUnit hb s _ v (restStable sd st) lo
  have z := close f hf fo
  have := twice s hb.1
  have := twice s hf.1
  have bound : size G P ≤ 4*(r*r) := by unfold change at z; omega
  have union : Inside (eitherPart W P) D := fun i x=>x.elim (sub i) (fun a=>(inc i a).1)
  have total : size G (eitherPart W P) ≤ h := Nat.le_trans (eitherCount G W P) (by omega)
  rw [←removeBoth] at opt
  exact hitMinimum hb sd union (eitherStable st stable) total test sig opt

theorem chooseMiddle (hb : PM G b) (sd : Stable E b) (l t : Int) (r : Nat)
    (lo : -((r:Int)*r) ≤ l) (hi : t ≤ (r:Int)*r) (wide : l+r≤t)
    (mesh : Mesh G E c (L E)) (dense : CoversInterval G E c r (L E))
    (down : ∃ f, PM G f ∧ Outside b f E ∧ change G c b f < -((r:Int)*r))
    (up : ∃ p, PM G p ∧ Outside b p E ∧ change G (opposite c) b p < -((r:Int)*r)) :
    ∃ q, PM G q ∧ Outside b q E ∧ L E (amount G E c q) ∧
      l ≤ -change G c b q ∧ -change G c b q ≤ t := by
  obtain ⟨f,hf,fo,low⟩ := down
  obtain ⟨p,hp,po,high⟩ := up
  have lower := amountChange hb sd hf fo c
  have upper := amountChange hb sd hp po c
  have dual : change G c b p= -change G (opposite c) b p := by
    have := oppositeScore G c hb.2
    have := oppositeScore G c hp.2
    have := twice c hb.1
    have := twice c hp.1
    have := twice (opposite c) hb.1
    have := twice (opposite c) hp.1
    unfold change;omega
  obtain ⟨u,chosen,mn,mx⟩ := dense f p (onRestriction hf (preserves hf sd fo))
    (onRestriction hp (preserves hp sd po)) (amount G E c b-t) (amount G E c b-l)
    (by omega) (by omega) (by omega)
  obtain ⟨g,hg,eq⟩ := mesh.sound u chosen
  obtain ⟨q,out⟩ := splice hb sd hg
  have val := amountAgree G c (D:=E) (p:=pick E b g) (q:=g) (fun _ h=>pick_yes h _ _)
  have := amountChange hb sd q out c
  exact ⟨_,q,out,by rwa [val,eq],by omega,by omega⟩

theorem middleOrEnd (hb : PM G b) (sd : Stable D b) (test : Menus G D b c L)
    (sub : Inside W D) (st : Stable W b) (cost : size G W+4*(r*r) ≤ h)
    (lo : -((r:Int)*r) ≤ l) (hi : t ≤ (r:Int)*r) (wide : l+r≤t)
    (dense : CoversInterval G (rest D W) c r (L (rest D W)))
    (pay : ∀ f, PM G f → Outside b f (rest D W) →
      l ≤ -change G c b f → -change G c b f ≤ t →
      Realizes G c b W (-change G c b f)) :
    Hit G D b c L h := by
  by_cases down : ∃ f, PM G f ∧ Outside b f (rest D W) ∧ change G c b f < -((r:Int)*r)
  case neg =>
    exact hitNear hb sd sub st cost test (s:=c) ⟨.inl rfl⟩
      (fun f hf fo=>Int.le_of_not_gt (fun bad=>down ⟨f,hf,fo,bad⟩))
  by_cases up : ∃ f, PM G f ∧ Outside b f (rest D W) ∧
      change G (opposite c) b f < -((r:Int)*r)
  case neg =>
    exact hitNear hb sd sub st cost test (s:=opposite c) ⟨.inr rfl⟩
      (fun f hf fo=>Int.le_of_not_gt (fun bad=>up ⟨f,hf,fo,bad⟩))
  have se := restStable sd st
  obtain ⟨p,hp,out,hit,lower,upper⟩ := chooseMiddle hb se l t r lo hi wide
    (test _ (remainIn D W) se) dense down up
  have eq := amountChange hb se hp out c
  exact hitBoth hb sd sub st (by omega) (pay p hp out lower upper)
    (by rwa [show amount G (rest D W) c b- -change G c b p = amount G (rest D W) c p by omega])


theorem fromReserve [DecidableEq V] (hb : PM G b) (sd : Stable D b)
    (test : Menus G D b c L) (fast : Fast G D o R (tolerance R))
    (dp : 0<d) (dr : d≤2*R+1) (col : Collected G c b D (2*R+1) d) :
    Hit G D b c L (budget R) := by
  let r := 2*R+1
  obtain ⟨P,j,k,inc,st,price,jk,primary⟩ := col
  obtain ⟨A,l,t,sat⟩ := secondReserve hb dp c (rest D P) (2*R+1)
  let W := eitherPart P A
  have wb : Stable W b := eitherStable st sat.stable
  have sub : Inside W D := fun i e=>e.elim (inc i) (fun x=>(sat.inside i x).1)
  have room : size G W + 4*(r*r) ≤ budget R :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (eitherCount G P A)
        (Nat.add_le_add price sat.cost)) _) (roomFor dp dr)
  obtain ⟨lower,width,upper⟩ := windowWidth dp dr jk sat
  have after := afterRemoval sub (R:=R) (by omega) fast
  have net := (test _ (remainIn D W) (restStable sd wb)).close o R
    (after.shrink (fun _ x=>x) (by omega))
  apply middleOrEnd hb sd test sub wb room lower upper width net
  intro f hf fo low high
  have dis (i : V) (hi : P i) : ¬A i := fun h=>(sat.inside i h).2 hi
  unfold W at after fo
  rw [removeBoth] at after fo
  exact payChange hb dp primary sat dis (restStable sd st) after hf fo low high

/-- Every target has a trial setting aside at most budget(R) vertices.
The menus contain exact extrema and interpolate on the remaining domain. -/
theorem robustRecovery [DecidableEq V] (hb : PM G b) (sd : Stable D b)
    (test : Menus G D b c L) (fast : Fast G D o R (tolerance R)) :
    Hit G D b c L (budget R) := by
  rcases firstReserve hb c (2*R+1) D with ⟨d,dp,dr,hold⟩|⟨W,sub,st,pay,zero⟩
  · exact fromReserve hb sd test fast dp dr hold
  have cost : size G W ≤ budget R := Nat.le_trans pay (Nat.le_max_left _ _)
  have quick := afterRemoval sub cost fast
  have ao : Optimal G (rest D W) c b := by
    intro f hf out
    have eq : weight G c f-weight G c b=0 :=
      localGeneration (T:=fun x=>x=0) hb (restStable sd st) quick ⟨rfl,by intro x y ex ey;omega⟩ zero hf out
    have := twice c hf.1
    have := twice c hb.1
    omega
  exact hitMinimum hb sd sub st cost test ⟨.inl rfl⟩ ao

theorem threeBudget : budget 3=588 ∧ tolerance 3=604 := by decide
theorem twoBudget : budget 2=200 ∧ tolerance 2=212 := by decide


end
end Robust


#print axioms Robust.robustRecovery
