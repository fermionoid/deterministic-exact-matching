import Recovery.Contract

/-! A side of a tight cut contributes its minimum internal cost for each
possible departure vertex. Truncate all those prices at the tested bound. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

def exceptOne (A : V → Prop) (i : V) := fun j => A j ∧ j≠i

theorem without {i : V} (ai : A i) : Divide A (exceptOne A i) (fun j=>j=i) :=
  ⟨by intro j; unfold exceptOne; grind,fun _ h=>h.2⟩

def Partial (A : V → Prop) (x : V → V → Nat) (i : V) (p : V → V) :=
  Covers (exceptOne A i) x p ∧ Stable (exceptOne A i) p

structure Prices (G : Graph V) (A : V → Prop) (x c : V → V → Nat)
    (k : Nat) (m : V → Nat) : Prop where
  bound : ∀ i, m i ≤ k
  lower : ∀ i p, Partial A x i p → m i ≤ bill G (exceptOne A i) p c
  take : ∀ i, m i < k → ∃ p, Partial A x i p ∧ bill G (exceptOne A i) p c = m i

theorem priceList (G : Graph V) (A : V → Prop) (x c : V → V → Nat) (k : Nat) :
    ∃ m, Prices G A x c k m := by
  let R := fun i v => v=k ∨ ∃ p, Partial A x i p ∧ bill G (exceptOne A i) p c=v
  have each : ∀ i, ∃ v, R i v ∧ ∀ j, R i j → v ≤ j :=
    fun i=>leastNat (R i) (n:=k) (.inl rfl)
  let m := fun i=>(each i).choose
  have h (i : V) : R i (m i) ∧ ∀ j, R i j → m i ≤ j := (each i).choose_spec
  exact ⟨m,fun i=>(h i).2 _ (.inl rfl),fun i p hp=>(h i).2 _ (.inr ⟨p,hp,rfl⟩),
      fun i t=>(h i).1.resolve_left (Nat.ne_of_lt t)⟩

variable {v : V} {m : V → Nat}

def portCost (A : V → Prop) (c : V → V → Nat) (k : Nat) (m : V → Nat) (i j : V) :=
  if A i then if A j then c i j else k-m i else 0

def portBill (G : Graph V) (A B : V → Prop) (x : V → V → Nat) (m : V → Nat) :=
  selected G A (fun i=>port G x B i*m i)

theorem chargeShore (fr : Frame G D r x) (h : Divide D A B)
    (nv : ¬A v) (tight : across G x A=r)
    (pm : Prices G A x c k m) (hp : Covers (augmentSet A v) (squash G x A B v) p) :
    k ≤ bill G (augmentSet A v) p (portCost A c k m) := by
  have fr' := squashFrame fr h nv tight
  have st := fr'.stable hp
  have atv := hp.2 v (.inr rfl)
  have dist := Ne.symm (fr'.other atv)
  have out := ((st v).mpr (.inr rfl)).resolve_right dist
  have inv := hp.1
  unfold CliqueCompletion.Inv at inv
  have step (j : V) (e : exceptOne A (p v) j) : exceptOne A (p v) (p j) := by
    have := (st j).mpr (.inl e.1)
    unfold augmentSet at this
    unfold exceptOne at *
    grind
  have part : Partial A x (p v) p := by
    refine ⟨⟨hp.1,?_⟩,fun j=>⟨fun e=>by simpa only [inv j] using step (p j) e,step j⟩⟩
    intro j hj
    rw [←coreEdge (B:=B) (v:=v) G x hj.1 (step j hj).1]
    exact hp.2 j (.inl hj.1)
  have agree : selected G (exceptOne A (p v)) (fun i=>portCost A c k m i (p i)) =
      bill G (exceptOne A (p v)) p c := by
    apply selectedEq
    intro i hi
    simp [portCost,hi.1,(step i hi).1]
  change k ≤ selected G _ (fun i=>portCost A c k m i (p i))
  rw [augmentSum G nv,(without out).sum,selectedAt,agree,inv]
  have := pm.lower _ _ part
  simp [portCost,out,nv]
  omega

theorem portLedger (fr : Frame G D r x) (h : Divide D A B)
    (nv : ¬A v) (tight : across G x A=r) (pm : Prices G A x c k m) :
    dotOn G (augmentSet A v) (augmentSet A v) (squash G x A B v) (portCost A c k m) +
      portBill G A B x m = dotOn G A A x c + r*k := by
  let R := fun i => selected G (augmentSet A v)
      (fun j=>squash G x A B v i j*portCost A c k m i j)
  have zero : R v = 0 := by
    have z : R v = selected G (augmentSet A v) (fun _=>0) :=
      selectedEq G (by intro j _; simp [portCost,nv])
    rw [z,selectedConst,Nat.mul_zero]
  have eq : selected G A (port G x B) = r := (h.cut fr).symm.trans tight
  change selected G (augmentSet A v) R + _ = _
  rw [augmentSum G nv,zero,Nat.add_zero,←eq,←selRight]
  unfold portBill dotOn
  rw [←selectedAdd,←selectedAdd]
  apply selectedEq
  intro i hi
  have agree : selected G A (fun j=>squash G x A B v i j*portCost A c k m i j) =
      selected G A (fun j=>x i j*c i j) := by
    apply selectedEq
    intro j hj; simp [coreEdge G x hi hj,portCost,hi,hj]
  unfold R
  rw [augmentSum G nv,agree,portOut G x hi nv]
  have z : portCost A c k m i v=k-m i := by simp [portCost,hi,nv]
  rw [z,Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel (pm.bound i)]

theorem portEstimate (fr : Frame G D r x) (h : Divide D A B) (nv : ¬A v)
    (tight : across G x A=r) (pm : Prices G A x c k m)
    (ih : Lower G (augmentSet A v) r (squash G x A B v)) :
    portBill G A B x m ≤ dotOn G A A x c := by
  have lo := ih _ k (fun _ hp=>chargeShore fr h nv tight pm hp)
  have eq := portLedger fr h nv tight pm
  omega

end
end Recovery
