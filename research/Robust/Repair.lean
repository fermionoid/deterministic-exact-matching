import Recovery.Theorem

/-! A short repair condition for general graphs and balanced bipartite
graphs. Scores count two incidences per red edge. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}

/-- In the unrestricted case take every pair as admissible. For a
bipartition use the pairs on opposite shores. -/
structure Mode (G : Graph V) where
  ok : V → V → Prop
  sym : ∀ x y, ok x y → ok y x
  edge : ∀ x y, G.edge x y → ok x y
  pair : ∀ x y u v, ok x y → G.edge x u → G.edge y v → ok u v
  step : ∀ x y z v, ok x y → G.edge x z → G.edge z v → ok v y

def unrestricted (G : Graph V) : Mode G :=
  ⟨fun _ _=>True,by simp,by simp,by simp,by simp⟩

def shores (G : Graph V) (L : V → Prop) (cross : ∀ i j,G.edge i j → (L i ↔ ¬L j)) :
    Mode G where
  ok x y := L x ↔ ¬L y
  sym := by grind
  edge := cross
  pair := by
    intro x y u v h e f
    have := cross x u e
    have := cross y v f
    grind
  step := by
    intro x y z v h e f
    have := cross x z e
    have := cross z v f
    grind

def localChanges (G : Graph V) (D : V → Prop) (p q : V → V) :=
  size G (fun i=>D i ∧ q i ≠ p i)

structure Two (G : Graph V) (D : V → Prop) (p : V → V) (x y : V) : Prop where
  legal : Legal G p
  stable : Stable D p
  first : D x
  second : D y
  distinct : x≠y
  holes : ∀ i, D i → (p i=i ↔ i=x ∨ i=y)

variable {o : Mode G}

def Fast (G : Graph V) (D : V → Prop) (o : Mode G) (R h : Nat) :=
  ∀ E, Inside E D → size G D ≤ size G E+h →
    ∀ p x y, Two G E p x y → o.ok x y →
      ∃ q, OnSet G E q ∧ localChanges G E p q ≤ 2*R

theorem Fast.shrink (fast : Fast G D o R h) (sub : Inside A D)
    (room : size G D+k ≤ size G A+h) : Fast G A o R k := by
  intro E inc cap
  exact fast E (inc.thenIn sub) (by omega)

theorem fullEdge (hb : PM G b) (x : V) : G.edge x (b x) :=
  (hb.1.2 x).resolve_left (hb.2 x)

def Universal (H : Int → Prop) :=
  H 0 ∧ ∀ x y, H x → H y → H (x-y)

def weight (G : Graph V) (c : Color V) (p : V → V) : Int :=
  (score G c p : Int) / 2

theorem twice {G : Graph V} (c : Color V) (hp : Legal G p) :
    2 * weight G c p = (score G c p : Int) := by
  obtain ⟨v,e⟩ := scoreEven c hp
  unfold weight
  omega

theorem cutPrice {G : Graph V} (c : Color V) (hp : Legal G p)
    (hx : p x≠x) :
    weight G c (cut p x)+(atVertex c p x : Int) = weight G c p := by
  have := deleteScore G c hp.1 hx
  have := twice c hp
  have := twice c (cutLegal hp x)
  omega

theorem joinPrice {G : Graph V} (c : Color V) (hp : Legal G p)
    (ne : x≠y) (px : p x=x) (py : p y=y) (e : G.edge x y) :
    weight G c (join p x y) = weight G c p+(c.w x y : Int) := by
  have := addScore G c ne px py
  have := twice c hp
  have := twice c (joinLegal hp ne px py e)
  omega

def Congruent (G : Graph V) (c : Color V) (T : Int → Prop) (p q : V → V) :=
  T (weight G c p-weight G c q)

variable {T : Int → Prop}

theorem Congruent.refl (good : Universal T) (G : Graph V) (c : Color V) (p : V → V) :
    Congruent G c T p p := by simp [Congruent,good.1]

theorem Congruent.symm (good : Universal T) (rel : Congruent G c T p q) :
    Congruent G c T q p := by
  unfold Congruent at *
  have := good.2 0 _ good.1 rel
  rwa [show weight G c q - weight G c p = 0-(weight G c p-weight G c q) by omega]

theorem Congruent.trans (good : Universal T) (left : Congruent G c T p q)
    (right : Congruent G c T q f) : Congruent G c T p f := by
  have h := good.2 _ _ left (Congruent.symm good right)
  unfold Congruent
  rwa [show weight G c p-weight G c f=weight G c p-weight G c q-
    (weight G c f-weight G c q) by omega]

end
end Robust
