import Robust.Common

/-! Follow the target matching through full matchings and states with two
holes. All operations move a hole across a pair still using its base edge. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def pivot (p : V → V) (x z : V) := join (cut p z) x z

theorem pivotStep (e : Opened G D b p x y) (sd : Stable D b)
    (dz : D z) (edge : G.edge x z)
    (xz : x≠z) (zy : z≠y) (fresh : p z=b z) (hb : PM G b) :
    Opened G D b (pivot p x z) (b z) y := by
  have px := e.left
  have py := e.right
  have inv := e.legal.1
  have xy := e.ends.1
  have n := hb.2 z
  have dz' := (sd z).mpr dz
  have hx := e.first
  have hy := e.second
  unfold CliqueCompletion.Inv at inv
  have fx : cut p z x=x := by unfold cut; grind
  have fz : cut p z z=z := by simp [cut]
  refine ⟨joinLegal (cutLegal e.legal z) xz fx fz edge,⟨by grind,?_⟩,?_,dz',hy⟩
  · intro i
    have := e.ends.2 i
    unfold pivot join cut; grind
  · intro i nd
    have := e.outside i nd
    unfold pivot join cut; grind

theorem pivotChange (e : Opened G D b p x y)
    (edge : G.edge x z) (xz : x≠z) (fresh : p z=b z) (hb : PM G b) (c : Color V) :
    weight G c (pivot p x z) + (atVertex c b z : Int) =
      weight G c p + (c.w x z : Int) := by
  have d : p z≠z := by rw [fresh];exact hb.2 _
  have h := cutPrice c e.legal d
  have eq : atVertex c p z=atVertex c b z := by unfold atVertex; rw [fresh]
  have f : cut p z x=x := by have := e.left; unfold cut; grind
  have g := joinPrice c (cutLegal e.legal z) xz f (by simp [cut]) edge
  unfold pivot
  omega

theorem closeStep (e : Opened G D b p x y) (edge : G.edge x y) :
    PM G (join p x y) ∧ Outside b (join p x y) D := by
  have dx := e.first
  have dy := e.second
  have ne := e.ends.1
  refine ⟨⟨joinLegal e.legal ne e.left e.right edge,?_⟩,?_⟩
  · intro i
    have := e.ends.2 i
    unfold join; grind
  · intro i hi
    have := e.outside i hi
    unfold join; grind

def Choices (b f p : V → V) := ∀ i, p i=i ∨ p i=b i ∨ p i=f i

structure Rules (G : Graph V) (D : V → Prop) (o : Mode G) (b : V → V)
    (done : (V → V) → Prop) (moving : (V → V) → V → V → Prop) : Prop where
  start : ∀ p x, PM G p → Outside b p D → D x → p x=b x → done p →
    moving (cut p x) x (b x)
  step : ∀ p x y z, Opened G D b p x y → o.ok x y → D z → G.edge x z →
    x≠z → z≠y → p z=b z → moving p x y → moving (pivot p x z) (b z) y
  finish : ∀ p x y, Opened G D b p x y → o.ok x y → G.edge x y →
    moving p x y → done (join p x y)

theorem finishFrom (hb : PM G b) (sd : Stable D b) (hf : PM G f) (fo : Outside b f D)
    {done : (V → V) → Prop} {moving : (V → V) → V → V → Prop}
    (r : Rules G D o b done moving) (p : V → V) (choice : Choices b f p)
    (state : (PM G p ∧ Outside b p D ∧ done p) ∨
      ∃ x y, Opened G D b p x y ∧ o.ok x y ∧ moving p x y) :
    done f := by
  have inv := hf.1.1
  unfold CliqueCompletion.Inv at inv
  rcases state with ⟨hp,po,ready⟩|⟨x,y,e,ok,mv⟩
  · by_cases diff0 : ∃ x,p x≠f x
    case neg =>
      have eq : p=f := funext (fun i=>Classical.byContradiction (fun h=>diff0 ⟨i,h⟩))
      rwa [←eq]
    obtain ⟨x,dx⟩ := diff0
    have inside : D x := Classical.byContradiction fun n=>dx ((po x n).trans (fo x n).symm)
    have px : p x=b x := ((choice x).resolve_left (hp.2 x)).resolve_right dx
    have st := preserves hp sd po
    have part : Opened G D b (cut p x) x (b x) := by
      have openP := openBase hp st inside
      rw [←px]
      exact ⟨openP.legal,openP.ends,fun i nd=>(openP.outside i nd).trans (po i nd),
        openP.first,openP.second⟩
    have mark : Choices b f (cut p x) := by intro i; specialize choice i;unfold cut; grind
    have cnt : size G (diff f (cut p x)) ≤ size G (diff f p) := by
      apply subSize
      intro i ch
      have := hp.1.1 x
      unfold diff cut at *;grind
    have nfull : ¬Full (cut p x) := fun h=>h x part.left
    exact finishFrom hb sd hf fo r _ mark
      (.inr ⟨_,_,part,o.edge _ _ (fullEdge hb x),r.start p x hp po inside px ready⟩)
  · have px := e.left
    have py := e.right
    have dx := e.first
    have dy := e.second
    have edge := fullEdge hf x
    have ne := hf.2 x
    have invp := e.legal.1
    unfold CliqueCompletion.Inv at invp
    by_cases cy : f x=y
    · have xy : G.edge x y := cy ▸ edge
      have full := closeStep e xy
      have mark : Choices b f (join p x y) := by
        intro i; specialize choice i; unfold join; grind
      have lt : size G (diff f (join p x y)) < size G (diff f p) := by
        apply shrinkSize (i:=x)
        · intro i; unfold diff join; grind
        · unfold diff; grind
        · unfold diff join; grind
      exact finishFrom hb sd hf fo r _ mark
        (.inl ⟨full.1,full.2,r.finish _ _ _ e ok xy mv⟩)
    have fresh : p (f x)=b (f x) := by
      have := e.ends.2 (f x)
      have := choice (f x)
      grind
    have dz := (preserves hf sd fo x).mpr dx
    have upd := pivotStep e sd dz edge (Ne.symm ne) cy fresh hb
    have mark : Choices b f (pivot p x (f x)) := by
      intro i; specialize choice i; unfold pivot join cut; grind
    have lt : size G (diff f (pivot p x (f x))) < size G (diff f p) := by
      apply shrinkSize (i:=x)
      · intro i
        unfold diff pivot join cut; grind
      · unfold diff; grind
      · unfold diff pivot join; grind
    exact finishFrom hb sd hf fo r _ mark
      (.inr ⟨_,_,upd,o.step _ _ _ _ ok edge (fullEdge hb _),
        r.step _ _ _ _ e ok dz edge (Ne.symm ne) cy fresh mv⟩)
termination_by 2*size G (diff f p) + one (Full p)
decreasing_by
  all_goals
    have pbit := bit (Full p)
    first
    | rw [no nfull,yes hp.2];omega
    | have := bit (Full (join p x y));omega
    | have := bit (Full (pivot p x (f x)));omega

theorem Rules.run {done : (V → V) → Prop} {moving : (V → V) → V → V → Prop}
    (r : Rules G D o b done moving)
    (hb : PM G b) (sd : Stable D b) (hf : PM G f) (fo : Outside b f D)
    (initial : done b) : done f :=
  finishFrom hb sd hf fo r b (fun _=>.inr (.inl rfl)) (.inl ⟨hb,fun _ _=>rfl,initial⟩)

end
end Robust
