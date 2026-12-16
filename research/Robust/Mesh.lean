import Robust.Window

/-! Give a specification for the ordinary interpolation lists. They must
report both extrema and meet every long enough interval on a fast graph. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def amount (G : Graph V) (D : V → Prop) (c : Color V) (p : V → V) : Int :=
  (value G D c p : Int)/2

theorem partScore (G : Graph V) (c : Color V) (hp : OnSet G D p) :
    value G D c p=score G c (part p D) := by
  apply changeTotal
  intro i _
  by_cases di : D i
  · simp [atVertex,part,di,(hp.2 i di).2]
  · simp [atVertex,part,di,c.zero]

theorem amountTwice (c : Color V) (hp : OnSet G D p) :
    2*amount G D c p = value G D c p := by
  have z := twice c (partLegal hp.1 D)
  unfold weight at z
  unfold amount;rw [partScore G c hp]; exact z

theorem amountPart (c : Color V) (hp : OnSet G D p) (sp : Stable A p) (split : Divide D A B) :
    amount G D c p=amount G A c p + amount G B c p := by
  have ra := hp.restrict split.left sp
  have ts : Stable B p := by rw [←split.complement];exact restStable hp.stable sp
  have rb := hp.restrict split.right ts
  have eq := split.valueEq G c p
  have := amountTwice c hp
  have := amountTwice c ra
  have := amountTwice c rb
  omega

theorem amountAgree (G : Graph V) (c : Color V) (same : ∀ i,D i → p i=q i) :
    amount G D c p=amount G D c q := by unfold amount;rw [valueEq G D c same]

theorem allAmount (G : Graph V) (c : Color V) (p : V → V) :
    amount G whole c p=weight G c p := by unfold amount;rw [onWhole]; rfl

theorem amountChange (hb : PM G b) (sd : Stable D b) (hp : PM G p)
    (fo : Outside b p D) (c : Color V) :
    amount G D c p = amount G D c b + change G c b p := by
  have a := amountPart c (onRestriction hb (D:=whole) (by intro; rfl)) sd (wholeSplit D)
  have d := amountPart c (onRestriction hp (D:=whole) (by intro; rfl))
    (preserves hp sd fo) (wholeSplit D)
  have e := amountAgree (D:=remaining D) G c fo
  rw [allAmount] at a d
  unfold change
  omega

def Attains (G : Graph V) (D : V → Prop) (c : Color V) (v : Int) :=
  ∃ p, OnSet G D p ∧ amount G D c p=v

def CoversInterval (G : Graph V) (D : V → Prop) (c : Color V) (r : Nat)
    (L : Int → Prop) :=
  ∀ f p, OnSet G D f → OnSet G D p → ∀ lo hi : Int,
    amount G D c f ≤ lo → hi ≤ amount G D c p → lo+(r:Int) ≤ hi →
    ∃ w, L w ∧ lo ≤ w ∧ w ≤ hi

structure Mesh (G : Graph V) (D : V → Prop) (c : Color V) (L : Int → Prop) : Prop where
  sound : ∀ v, L v → Attains G D c v
  best : ∀ p s, OnSet G D p → Signed c s →
    (∀ q, OnSet G D q → amount G D s p ≤ amount G D s q) → L (amount G D c p)
  close : ∀ o R, Fast G D o R 0 → CoversInterval G D c (2*R+1) L

abbrev Table (V : Type) := (V → Prop) → Int → Prop

def Menus (G : Graph V) (D : V → Prop) (b : V → V) (c : Color V) (L : Table V) :=
  ∀ A, Inside A D → Stable A b → Mesh G A c (L A)

variable {L : Table V}

theorem Mesh.first (m : Mesh G D c (L D)) (hb : PM G b)
    (sd : Stable D b) (sig : Signed c s) (opt : Optimal G D s b) :
    L D (amount G D c b) := by
  have localB := onRestriction hb sd
  apply m.best _ s localB sig
  intro f hf
  obtain ⟨p,out⟩ := splice hb sd hf
  have start := opt _ p out
  have eq := priceSwap G D b f s
  have := amountTwice s localB
  have := amountTwice s hf
  omega

def Hit (G : Graph V) (D : V → Prop) (b : V → V) (c : Color V) (L : Table V)
    (h : Nat) :=
  ∃ W t, Inside W D ∧ Stable W b ∧ size G W ≤ h ∧
    Attains G W c t ∧ L (rest D W) (amount G D c b-t)

theorem hitBoth {u : Int} (hb : PM G b) (sd : Stable D b) (sub : Inside W D)
    (st : Stable W b) (pay : size G W ≤ h) (real : Realizes G c b W u)
    (hit : L (rest D W) (amount G (rest D W) c b-u)) :
    Hit G D b c L h := by
  obtain ⟨p,hp,out,eq⟩ := real
  have sum := amountPart c (onRestriction hb sd) st (divideRest sub)
  have price := amountChange hb st hp out c
  exact ⟨W,amount G W c p,sub,st,pay,⟨p,onRestriction hp (preserves hp st out),rfl⟩,
    by rwa [show amount G D c b-amount G W c p=amount G (rest D W) c b-u by omega]⟩

theorem hitMinimum (hb : PM G b) (sd : Stable D b) (sub : Inside W D)
    (st : Stable W b) (pay : size G W ≤ h) (test : Menus G D b c L)
    (sig : Signed c s) (opt : Optimal G (rest D W) s b) : Hit G D b c L h := by
  have sy := restStable sd st
  apply hitBoth hb sd sub st pay (zeroChange hb c W)
  rw [Int.sub_zero]
  exact (test _ (remainIn D W) sy).first hb sy sig opt

end
end Robust
