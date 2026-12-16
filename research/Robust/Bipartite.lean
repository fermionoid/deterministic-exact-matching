import Robust.Ore

/-! Opposite nonneighbors obey the bipartite degree-sum bound. A failed
repair leaves one dense shore in each of two independent pieces. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V} {X Y : V → Prop} {m : Nat}

structure Balanced (G : Graph V) (X Y : V → Prop) (m h : Nat) : Prop where
  side : Divide whole X Y
  left : size G X=m
  right : size G Y=m
  cross : ∀ i j,G.edge i j → (X i ↔ ¬X j)
  ore : ∀ i j, X i → Y j → ¬G.edge i j → m ≤ deg G i+deg G j+h

theorem Balanced.other (t : Balanced G X Y m h) (i : V) : Y i ↔ ¬X i := by
  have := (t.side.eqv i).mp trivial
  have := t.side.sep i
  grind

theorem Balanced.turn (t : Balanced G X Y m h) : Balanced G Y X m h := by
  refine ⟨t.side.rev,t.right,t.left,?_,?_⟩
  · intro i j e;rw [t.other,t.other];exact not_congr (t.cross i j e)
  · intro i j yi xj no
    have u := t.ore j i xj yi (mt G.sym no)
    omega

theorem Balanced.noInternal (t : Balanced G X Y m h) (sub : Inside A X) :
    Independent G A := fun i j ai aj he=>(t.cross i j he.2).mp (sub _ ai) (sub _ aj)

theorem Balanced.sum (t : Balanced G X Y m h) (i : V) (xi : X i) :
    deg G i + miss G Y i = m := by
  have eq : (fun j=>Y j ∧ adj G i j)=adj G i := by
    funext j;apply propext
    exact ⟨fun e=>e.2,fun e=>⟨(t.other j).mpr ((t.cross i j e.2).mp xi),e⟩⟩
  have e := missCount G Y i
  rw [eq,t.right] at e;exact e.symm

theorem Balanced.sameShore (t : Balanced G X Y m h) (xi : X x)
    (a : Two G D p x y) (fail : Stuck G D p 3) :
    Inside (outer G D p x) X := by
  intro i hi
  have n := (a.outerInfo (R:=2) fail hi).2.2.1
  have e := (a.legal.2 i).resolve_left n
  exact (t.cross i (p i) e).mpr ((t.cross x (p i) hi.2.2).mp xi)

theorem Balanced.dense (t : Balanced G X Y m h) (xi : X x) (yj : Y y)
    (a : Two G D p x y) (fail : Stuck G D p 3)
    (loss : G.vs.length ≤ size G D+604) (hb : PM G b) :
    let A := outer G D p x
    ∀ i,A i → miss G (rest (pairedSet A b) A) i ≤ 4*(h+1280) := by
  intro A i ai
  let B := outer G D p y
  have ax : Inside A X := t.sameShore xi a fail
  have by' : Inside B Y := t.turn.sameShore yj a.rev fail
  have anti : Anti G A B := a.noCross fail
  let C := rest (pairedSet A b) A
  have right : Inside C Y := by
    intro j cj
    have z := ax _ (cj.1.resolve_left cj.2)
    exact (t.other j).mpr ((t.cross _ _ (G.sym (fullEdge hb j))).mp z)
  have dis (j : V) (cj : C j) : ¬B j := by
    have r := cj.1.resolve_left cj.2
    exact fun bj=>anti _ _ r bj ⟨hb.2 j,G.sym (fullEdge hb _)⟩
  have sep : miss G C i + size G B ≤ miss G Y i := by
    let T := fun j=>C j ∧ ¬adj G i j
    have u : size G (eitherPart T B)=miss G C i + size G B :=
      addSize (fun _=>Iff.rfl) (fun j tj=>dis j tj.1)
    rw [←u]
    exact subSize (by
      rintro j (v|v)
      · exact ⟨right _ v.1,v.2⟩
      · exact ⟨by' _ v,anti _ _ ai v⟩)
  have d0 := t.sum i (ax i ai)
  have dx : deg G x ≤ size G A+604 := a.boundary loss
  have dy : deg G y ≤ size G B+604 := a.rev.boundary loss
  have ok := t.ore x y xi yj (a.close fail (by decide))
  change miss G C i ≤ _
  by_cases seen : ∃ j,B j
  · obtain ⟨j,bj⟩ := seen
    have u := t.ore i j (ax i ai) (by' j bj) (fun e=>anti _ _ ai bj
      ⟨fun eq=>t.side.sep _ (ax i ai) (eq.symm ▸ by' _ bj),e⟩)
    have n := t.turn.sum j (by' j bj)
    have w : size G A ≤ miss G X j := subSize (fun k ak=>⟨ax _ ak,anti.flip _ _ bj ak⟩)
    omega
  · have iy := (a.outerInfo (R:=2) fail ai).2.1
    have u := t.ore i y (ax i ai) yj (fun e=>a.rev.emptyOuter seen i ai.1
      (adjSym ⟨iy,e⟩))
    omega

theorem crossingDisjoint (hb : PM G b)
    (part : ∀ i, A i → ¬B i) (anti : Anti G A B) :
    ∀ i, pairedSet A b i → ¬pairedSet B b i := by
  rintro i (hi|hi) (vi|vi)
  · exact part _ hi vi
  · exact anti _ _ hi vi ⟨Ne.symm (hb.2 i),fullEdge hb i⟩
  · exact anti _ _ hi vi ⟨hb.2 i,G.sym (fullEdge hb i)⟩
  · exact part _ hi vi

theorem closedImage (hb : PM G b) (ind : Independent G A)
    (hp : OnSet G D p)
    (go : ∀ i, A i → rest (pairedSet A b) A (p i)) :
    Stable (pairedSet A b) p := by
  let C := rest (pairedSet A b) A
  have sur (i : V) (hi : C i) : A (p i) := by
    have use : Inside (fun v=>A (p v)) C := fun v h=>by
      have := go _ h; rwa [hp.1.1] at this
    apply Classical.byContradiction
    intro no
    have e := shrinkSize (G:=G) use hi no
    rw [invSize G hp.1.1] at e
    have : size G A=size G C := forcedPair hb ind
    omega
  have h (i : V) (hi : pairedSet A b i) : pairedSet A b (p i) := by
    by_cases ai : A i
    · exact (go i ai).1
    · exact .inl (sur i ⟨hi,ai⟩)
  exact fun i=>⟨fun e=>by simpa only [hp.1.1 i] using h (p i) e,h i⟩

theorem Balanced.blocks (t : Balanced G X Y m h) (hb : PM G b)
    (ax : Inside A X) (by' : Inside B Y) (anti : Anti G A B) :
    Separate G (eitherPart (pairedSet A b) (pairedSet B b)) (pairedSet A b) := by
  intro p hp
  apply closedImage hb (t.noInternal ax) hp
  intro i ai
  have e := hp.2 i (.inl (.inl ai))
  have edge : adj G i (p i) := ⟨Ne.symm e.1,(hp.1.2 i).resolve_left e.1⟩
  have z := (t.cross i _ edge.2).mp (ax i ai)
  refine ⟨?_,fun r=>z (ax _ r)⟩
  rcases e.2 with hit|(w|w)
  · exact hit
  · exact False.elim (anti _ _ ai w edge)
  · have bz := (t.cross (p i) _ (fullEdge hb _)).mpr ((t.other _).mp (by' _ w))
    exact False.elim (z bz)


theorem pairedCount (hb : PM G b) (ind : Independent G A) :
    size G (pairedSet A b)=2*size G A := by
  have sub : Inside A (pairedSet A b) := fun _ h=>.inl h
  have eq : size G A=size G (rest (pairedSet A b) A) := forcedPair hb ind
  have := remainingCost (G:=G) sub
  omega

theorem Balanced.failure (t : Balanced G X Y m h) (test : Samples G c L) (hb : PM G b)
    (xi : X x) (yj : Y y) (a : Two G D p x y) (fail : Stuck G D p 3)
    (loss : G.vs.length ≤ size G D+604) :
    Hit G whole b c L (160*(h+1280)) := by
  let A := outer G D p x
  let B := outer G D p y
  let H := pairedSet A b
  let U := pairedSet B b
  let E := eitherPart H U
  let W := remaining E
  have ax : Inside A X := t.sameShore xi a fail
  have by' : Inside B Y := t.turn.sameShore yj a.rev fail
  have anti : Anti G A B := a.noCross fail
  have ind := t.noInternal ax
  have ib := t.turn.noInternal by'
  have sep : ∀ i,A i → ¬B i := fun i e h=>t.side.sep _ (ax i e) (by' i h)
  have cut : Divide E H U := ⟨fun _=>Iff.rfl,crossingDisjoint hb sep anti⟩
  have cnt : size G W ≤ 2*(h+1280) := by
    have dx : deg G x ≤ size G A+604 := a.boundary loss
    have dy : deg G y ≤ size G B+604 := a.rev.boundary loss
    have eq := t.ore x y xi yj (a.close fail (by decide))
    have countN := t.side.count G
    rw [wholeCount,t.left,t.right] at countN
    have countA : size G H=2*size G A := pairedCount hb ind
    have countB : size G U=2*size G B := pairedCount hb ib
    have full : size G E+size G W=G.vs.length := complSize G E
    have := cut.count G
    omega
  have sh : Stable H b := pairClosedSet hb A
  have su : Stable U b := pairClosedSet hb B
  have se : Stable E b := eitherStable sh su
  have sw : Stable W b := fun i=>not_congr (se i)
  have high : 1280≤h+1280 := by omega
  have left := thickShore test hb sh high (divideRest (show Inside A H from fun _ e=>.inl e))
    ind (forcedPair hb ind) (t.dense xi yj a fail loss hb)
  have right := thickShore test hb su high (divideRest (show Inside B U from fun _ e=>.inl e))
    ib (forcedPair hb ib) (t.turn.dense yj xi a.rev fail loss hb)
  have all := productHit test hb se cut (t.blocks hb ax by' anti) left right
  have back : rest whole W=E := by
    funext i;apply propext; unfold W remaining rest whole;grind
  rw [←back] at all
  exact (putAside hb (by intro; rfl : Stable whole b) (fun _ _=>trivial) sw all).weaken
    (by have z:=cnt;grind)

theorem bipartiteHit (test : Samples G c L) (hb : PM G b)
    (t : Balanced G X Y m h) : Hit G whole b c L (160*(h+1280)) := by
  by_cases quick : Fast G whole (shores G X t.cross) 3 (tolerance 3)
  · exact (test.direct hb (by intro; rfl : Stable whole b) quick).weaken
      (by rw [threeBudget.1];omega)
  obtain ⟨D,p,x,y,_,loss,near,ok,fail⟩ := notFast quick
  rw [wholeCount,threeBudget.2] at loss
  change X x ↔ ¬X y at ok
  by_cases xi : X x
  · exact t.failure test hb xi ((t.other _).mpr (ok.mp xi)) near fail loss
  exact t.failure test hb (Classical.byContradiction (fun ny=>xi (ok.mpr ny)))
       ((t.other _).mpr xi) near.rev fail loss

/-- Bipartite Ore bound. The parameter m counts one shore. -/
theorem bipartiteSearch (test : Samples G c L) (t : Balanced G X Y m h) (v : Int) :
    Search G c L (160*(h+1280)) v ↔ ∃ p, PM G p ∧ weight G c p=v := by
  refine ⟨fun h=>h.sound test,?_⟩
  rintro ⟨p,hp,rfl⟩
  exact (bipartiteHit test hp t).givesSearch


end
end Robust


#print axioms Robust.bipartiteSearch
