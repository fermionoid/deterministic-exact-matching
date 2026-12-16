import Robust.Large

/-! The degree-sum reduction. A failed short repair leaves an empty
rectangle. A small intersection gives two pieces. A large one gives an
independent set whose size is within a bounded amount of half the order. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V}

theorem missSides (anti : Anti G A B) (inc : Inside U A)
    (ex : ∀ i,U i → ¬B i) (ui : U x) :
    miss G U x+size G B ≤ miss G whole x := by
  let Y := fun j=>U j ∧ ¬adj G x j
  have eq := addSize (G:=G) (A:=Y) (B:=B) (C:=eitherPart Y B) (fun _=>Iff.rfl)
    (fun i e=>ex i e.1)
  rw [←show size G (eitherPart Y B)=miss G U x+size G B from eq]
  exact subSize (fun _ v=>⟨trivial,v.elim (fun e=>e.2) (anti _ _ (inc _ ui))⟩)

theorem sideClose (ore : Ore G h) (le : h+1208≤k)
    (near : Two G D p x y) (fail : Stuck G D p 3)
    (loss : G.vs.length ≤ size G D+604)
    (sub : Inside U (outer G D p x)) (dis : ∀ i,U i → ¬outer G D p y i) :
    ∀ i,U i → miss G U i ≤4*k := by
  let A := outer G D p x
  let B := outer G D p y
  have guard : Anti G A B := near.noCross fail
  have degX : deg G x ≤ size G A+604 := near.boundary loss
  have degY : deg G y ≤ size G B+604 := near.rev.boundary loss
  have lower := ore x y near.distinct (near.close fail (by decide))
  intro i ui
  have counter := missSides guard sub dis ui
  have vi := missBase G i
  by_cases non : ∃ j,B j
  · obtain ⟨j,bj⟩ := non
    have sep : i≠j := fun e=>dis i ui (e.symm ▸ bj)
    have u := ore i j sep (fun e=>guard _ _ (sub i ui) bj ⟨sep,e⟩)
    have v := guard.upper bj
    omega
  · have iy := (near.outerInfo (R:=2) fail (sub i ui)).2.1
    have none := near.rev.emptyOuter non i (sub i ui).1
    have u := ore i y iy (fun e=>none (adjSym ⟨iy,e⟩))
    omega

theorem separatedSides (test : Samples G c L) (hb : PM G b) (ore : Ore G h)
    (le : h+1208≤k) (big : 1280≤k) (near : Two G D p x y)
    (fail : Stuck G D p 3) (loss : G.vs.length ≤ size G D+604)
    (tiny : size G (fun i=>outer G D p x i ∧ outer G D p y i) ≤ 1) :
    Hit G whole b c L (160*k) := by
  let A := outer G D p x
  let B := outer G D p y
  let I := fun i=>A i ∧ B i
  let Z := remaining (eitherPart A B)
  let W := pairedSet (eitherPart I Z) b
  let U := rest whole W
  let X := rest A W
  let Y := rest B W
  have sw : Stable W b := pairClosedSet hb _
  have inside : Inside W whole := fun _ _=>trivial
  have sd : Stable U b := restStable (by intro; rfl : Stable whole b) sw
  have cnt : size G W ≤ 2*(k+2) := by
    have one : size G I ≤ 1 := tiny
    have dx : deg G x ≤ size G A+604 := near.boundary loss
    have dy : deg G y ≤ size G B+604 := near.rev.boundary loss
    have ok := ore x y near.distinct (near.close fail (by decide))
    have comb : size G A+size G B=size G (eitherPart A B)+size G I := interCount G A B
    have restZ : size G (eitherPart A B)+size G Z=G.vs.length := complSize G _
    have price := Nat.le_trans (pairedSize hb (eitherPart I Z))
      (Nat.mul_le_mul_left 2 (eitherCount G I Z))
    exact Nat.le_trans price (by omega)
  have dom (i : V) (ui : U i) : A i ∨ B i :=
    Classical.byContradiction (fun n=>ui.2 (.inl (.inr n)))
  have ax (i : V) (xi : X i) : ¬B i :=
    fun b=>xi.2 (.inl (.inl ⟨xi.1,b⟩))
  have by' (i : V) (yi : Y i) : ¬A i :=
    fun a=>yi.2 (.inl (.inl ⟨a,yi.1⟩))
  have cut : Divide U X Y := by
    refine ⟨?_,fun i h k=>ax i h k.1⟩
    intro i
    exact ⟨fun hi=>(dom _ hi).imp (fun a=>⟨a,hi.2⟩) (fun b=>⟨b,hi.2⟩),
      fun e=>⟨trivial,e.elim (fun x=>x.2) (fun y=>y.2)⟩⟩
  have dis : Anti G X Y := fun i j hi hj=>near.noCross fail i j hi.1 hj.1
  have sep := dis.separate cut
  have sx := sep b (onRestriction hb sd)
  have sy := (dis.flip.separate cut.rev) b (onRestriction hb sd)
  have left := nearClique test hb sx big
    (sideClose ore le near fail loss (remainIn A W) ax)
  have right := nearClique test hb sy big
    (sideClose ore le near.rev fail loss (remainIn B W) by')
  have reached := productHit test hb sd cut sep left right
  exact (putAside hb (by intro; rfl : Stable whole b) inside sw reached).weaken (by omega)

theorem sizeIntersection {n d i j x y a b u v : Nat}
    (di : i+u≤n) (dj : j+u≤n) (edge : n≤i+j+d)
    (dx : x≤a+604) (dy : y≤b+604) (missing : n≤x+y+d)
    (cnt : a+b=u+v) : n≤2*v+3*(d+1280) := by
  have t : n≤u+v+d+1208 := by omega
  have z : 2*u≤n+d := by omega
  clear di dj edge dx dy missing cnt
  grind

theorem oreHit (test : Samples G c L) (hb : PM G b) (ore : Ore G h) :
    Hit G whole b c L (160*(h+1280)) := by
  let k := h+1280
  by_cases quick : Fast G whole (unrestricted G) 3 (tolerance 3)
  · exact (test.direct hb (by intro; rfl : Stable whole b) quick).weaken
      (by rw [threeBudget.1];omega)
  obtain ⟨D,p,x,y,_,loss,near,_,fail⟩ := notFast quick
  rw [wholeCount,threeBudget.2] at loss
  let A := outer G D p x
  let B := outer G D p y
  let I := fun i=>A i ∧ B i
  by_cases few : size G I ≤ 1
  · exact separatedSides test hb ore (by omega) (by omega) near fail loss few
  have ind : Independent G I := fun i j ai aj=>near.noCross fail i j ai.1 aj.2
  have total : G.vs.length ≤ 2*size G I+3*k := by
    obtain ⟨i,j,ai,aj,ne⟩ := pairGap G (show 1<size G I by omega)
    have ah : Anti G (eitherPart A B) I := by
      intro u v hu hv
      rcases hu with a|b
      · exact near.noCross fail _ _ a hv.2
      · exact fun e=>near.noCross fail _ _ hv.1 b (adjSym e)
    have di := ah.upper ai
    have dj := ah.upper aj
    have hi := ore i j ne (fun e=>ind i j ai aj ⟨ne,e⟩)
    have dx : deg G x ≤ size G A+604 := near.boundary loss
    have dy : deg G y ≤ size G B+604 := near.rev.boundary loss
    have ok := ore x y near.distinct (near.close fail (by decide))
    have cnt : size G A+size G B=size G (eitherPart A B)+size G I := interCount G A B
    exact sizeIntersection di dj hi dx dy ok cnt
  exact largeIndependent hb test ore ind total (by omega) (by omega) (by omega)

/-- For fixed degree-sum defect h, the bound on the size of the set
enumerated by Search is independent of graph order. -/
theorem oreSearch (test : Samples G c L) (ore : Ore G h) (v : Int) :
    Search G c L (160*(h+1280)) v ↔ ∃ p, PM G p ∧ weight G c p=v := by
  refine ⟨fun h=>h.sound test,?_⟩
  rintro ⟨p,hp,rfl⟩
  exact (oreHit test hp ore).givesSearch

end
end Robust

#print axioms Robust.oreSearch
