import Robust.Dense

/-! A shore which must match across a partition, and deletion of a
whole set of matched pairs to restore density on both shores. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def crossOnly (G : Graph V) (D A : V → Prop) : Graph V where
  vs := G.vs
  unique := G.unique
  full := G.full
  edge i j := G.edge i j ∧ ((¬D i ∧ ¬D j) ∨ (D i ∧ D j ∧ (A i ↔ ¬A j)))
  sym := by
    intro i j e
    exact ⟨G.sym e.1,by have := e.2; grind⟩

def twoShores (G : Graph V) (D A : V → Prop) : Mode (crossOnly G D A) where
  ok x y := (¬D x ∧ ¬D y) ∨ (D x ∧ D y ∧ (A x ↔ ¬A y))
  sym := by grind
  edge := fun _ _ h=>h.2
  pair := by intro x y u v h g w;have := g.2;have := w.2;grind
  step := by intro x y z v h g w;have := g.2;have := w.2;grind

theorem crossMode (G : Graph V) (part : Divide D A B) :
    ∀ i j, D i → D j → ((twoShores G D A).ok i j ↔ ((A i ∧ B j) ∨ (A j ∧ B i))) := by
  intro i j di dj
  have := part.eqv i;have := part.eqv j
  have := part.sep i;have := part.sep j
  simp only [twoShores];grind

theorem crossMissL (G : Graph V) (part : Divide D A B) (ax : A x) :
    miss (crossOnly G D A) B x=miss G B x := by
  change size G _=size G _
  apply sameSize
  intro j
  have := part.sep x ax
  have := part.left x ax
  by_cases bj : B j
  · have := part.right j bj
    have := part.rev.sep j bj
    unfold adj; simp only [crossOnly]; grind
  · simp [bj]

theorem crossMissR (G : Graph V) (part : Divide D A B) (bx : B x) :
    miss (crossOnly G D A) A x=miss G A x := by
  change size G _=size G _
  apply sameSize
  intro j
  have := part.rev.sep x bx
  have := part.right x bx
  by_cases aj : A j
  · have := part.left j aj
    have := part.sep j aj
    unfold adj; simp only [crossOnly]; grind
  · simp [aj]

def Independent (G : Graph V) (A : V → Prop) :=
  ∀ i j, A i → A j → ¬adj G i j

theorem acrossMatch (part : Divide D A B) (ind : Independent G A)
    (hf : OnSet G D f) : ∀ i,A i → B (f i) := by
  intro i hi
  have di := part.left i hi
  have := (hf.stable i).mpr di
  have e : adj G i (f i) := ⟨Ne.symm (hf.2 i di).1,(hf.1.2 i).resolve_left (hf.2 i di).1⟩
  exact ((part.eqv _).mp this).resolve_left (fun p=>ind _ _ hi p e)

theorem exhausted (part : Divide D A B) (ind : Independent G A)
    (eq : size G A=size G B) (hf : OnSet G D f) :
    ∀ i,B i → A (f i) := by
  have use := acrossMatch part ind hf
  have sub : Inside (fun i=>A (f i)) B := by
    intro i hi
    have := use (f i) hi
    rwa [hf.1.1] at this
  intro i hi
  apply Classical.byContradiction
  intro absent
  have small := shrinkSize (G:=G) sub hi absent
  rw [invSize G hf.1.1] at small; omega

theorem crossOnlyOK (part : Divide D A B) (ind : Independent G A)
    (eq : size G A=size G B) : EquivalentOn G (crossOnly G D A) D := by
  refine ⟨rfl,fun _ _ h=>h.1,?_⟩
  intro p hp i di
  have z := acrossMatch part ind hp i
  have w := exhausted part ind eq hp i
  have d := (hp.stable i).mpr di
  have := part.eqv i;have := part.sep i;have := part.sep (p i)
  exact ⟨(hp.1.2 i).resolve_left (hp.2 i di).1,.inr ⟨di,d,by grind⟩⟩

theorem crossBase (part : Divide D A B) (ind : Independent G A)
    (eq : size G A=size G B) (hb : PM G b) (sd : Stable D b) :
    PM (crossOnly G D A) b := by
  refine ⟨⟨hb.1.1,?_⟩,hb.2⟩
  intro i
  by_cases di : D i
  · exact .inr ((crossOnlyOK part ind eq).all b (onRestriction hb sd) i di)
  · exact .inr ⟨fullEdge hb i,.inl ⟨di,mt (sd i).mp di⟩⟩

def pairedSet (S : V → Prop) (b : V → V) (i : V) := S i ∨ S (b i)

theorem pairClosedSet (hb : PM G b) (S : V → Prop) : Stable (pairedSet S b) b := by
  intro i; unfold pairedSet;rw [hb.1.1];exact or_comm

theorem pairedSize (hb : PM G b) (S : V → Prop) :
    size G (pairedSet S b) ≤ 2*size G S := by
  have h := unionBound (G:=G) (A:=S) (B:=fun i=>S (b i)) (C:=pairedSet S b) (fun _ e=>e)
  rw [invSize G hb.1.1] at h;omega

theorem unpinDivide (d : Divide D A B) (W : V → Prop) :
    Divide (rest D W) (rest A W) (rest B W) := by
  have := d.eqv;have := d.sep
  constructor <;> unfold rest <;> grind

theorem countsAfter (part : Divide D A B) (ind : Independent G A)
    (eq : size G A=size G B) (hb : PM G b) (sd : Stable D b) (st : Stable W b) :
    size G (rest A W) = size G (rest B W) := by
  have hf := onRestriction hb sd
  apply Nat.le_antisymm
  · exact imageSize hb.1.1 (fun i h=>
      ⟨acrossMatch part ind hf i h.1,mt (st i).mp h.2⟩)
  · exact imageSize hb.1.1 (fun i h=>
      ⟨exhausted part ind eq hf i h.1,mt (st i).mp h.2⟩)

theorem missingSum (G : Graph V) (A B : V → Prop) :
    selected G A (miss G B) = selected G B (miss G A) := by
  have val (A : V → Prop) (i : V) :
      miss G A i=selected G A (fun j=>one (¬adj G i j)) := by
    apply changeTotal
    intro j _
    by_cases hi : A j <;> simp [hi]
  change selected G A (fun i=>miss G B i) = selected G B (fun i=>miss G A i)
  simp only [val]
  rw [selectSwap G A B (fun i j=>one (¬adj G i j))]
  apply selectedEq
  intro i _
  apply selectedEq
  intro j _
  exact congrArg one (propext (not_congr ⟨adjSym,adjSym⟩))


def poor (G : Graph V) (A B : V → Prop) (i : V) :=
  B i ∧ size G B < 4*miss G A i

theorem poorCount (eq : size G A=size G B) (pos : 0<size G B)
    (many : ∀ i,A i → miss G B i ≤ 4*k) : size G (poor G A B) ≤16*k := by
  have lo : selected G (poor G A B) (fun _=>size G B) ≤
      selected G B (fun i=>4*miss G A i) :=
    selectedMono G (fun _ h=>h.1) (fun _ h=>Nat.le_of_lt h.2)
  have hi : selected G A (miss G B) ≤ selected G A (fun _=>4*k) := selectedLe G many
  rw [selectedConst,selMul,missingSum G B A] at lo
  rw [selectedConst,eq] at hi
  apply Nat.le_of_mul_le_mul_right _ pos
  exact Nat.le_trans lo (Nat.le_trans (Nat.mul_le_mul_left _ hi) (by grind))

variable {L : Table V}

theorem thickShore (test : Samples G c L) (hb : PM G b) (sd : Stable D b)
    (big : 1280≤k) (part : Divide D A B) (ind : Independent G A)
    (eq : size G A=size G B) (many : ∀ i,A i → miss G B i ≤ 4*k) :
    Hit G D b c L (64*k) := by
  by_cases small : size G B≤32*k
  · exact (allAside test hb sd).weaken (by have := part.count G;omega)
  let Y := poor G A B
  let W := pairedSet Y b
  have count : size G Y ≤16*k := poorCount eq (by omega) many
  have cost : size G W ≤ 32*k := Nat.le_trans (pairedSize hb Y) (by omega)
  have inside : Inside W D := by
    intro i wi
    rcases wi with hi|hi
    · exact part.right i hi.1
    · exact (sd i).mp (part.right _ hi.1)
  have st := pairClosedSet hb Y
  let U := rest D W
  let X := rest A W
  let Z := rest B W
  have su : Stable U b := restStable sd st
  have layout : Divide U X Z := unpinDivide part W
  have independent : Independent G X := fun i j hi hj=>ind _ _ hi.1 hj.1
  have counts : size G X=size G Z := countsAfter part ind eq hb sd st
  have z : size G B ≤ size G Z+size G Y := by
    apply unionBound
    intro i bi
    by_cases yi : Y i
    · exact .inr yi
    have ai := exhausted part ind eq (onRestriction hb sd) i bi
    exact .inl ⟨bi,fun w=>w.elim yi (fun o=>part.sep _ ai o.1)⟩
  let J := crossOnly G U X
  have works : Fast J U (twoShores G U X) 2 212 := by
    apply fastCross layout (crossMode G layout)
    intro i j xi zj
    have li := Nat.le_trans (missMono (show Inside Z B from fun _ h=>h.1) G i)
      (many i xi.1)
    have right : 4*miss G A j ≤ size G B :=
      Nat.le_of_not_gt (fun lt=>zj.2 (.inl ⟨zj.1,lt⟩))
    have ri := missMono (show Inside X A from fun _ h=>h.1) G j
    rw [crossMissL G layout xi,crossMissR G layout zj]
    change _ < size G Z
    omega
  have price := test.filtered hb su (crossOnlyOK layout independent counts)
    (crossBase layout independent counts hb su) (R:=2) works
  have base := putAside hb sd inside st price
  exact base.weaken (by rw [twoBudget.1];omega)


end
end Robust
