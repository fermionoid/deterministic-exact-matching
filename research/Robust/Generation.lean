import Robust.Motion

/-! Local generation of matching weight differences in integer subgroups.
This includes the zero subgroup and arbitrary congruences. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable [DecidableEq V]

def Recorded (G : Graph V) (D : V → Prop) (b : V → V)
    (c : Color V) (T : Int → Prop) (R : Nat) (p : V → V) (x y : V) :=
  ∃ q, Opened G D b q x y ∧ cost G b q ≤ 2*R+2 ∧ Congruent G c T p q

theorem changeRecord (hb : PM G b) (sd : Stable D b)
    (fast : Fast G D o R (4*R+4)) (good : Universal T)
    (none : NoChange G D b c T (2*R+1))
    (rec0 : Recorded G D b c T R p x y) (ok : o.ok x y)
    (e : Opened G D b q x y) (cheap : cost G b q ≤ 2*R+2) :
    Congruent G c T p q := by
  obtain ⟨z,hz,kz,old⟩ := rec0
  exact Congruent.trans good old (sameHoles hb sd fast ok good none hz e kz cheap)

theorem nearOrDone (hb : PM G b) (sd : Stable D b)
    (fast : Fast G D o R (4*R+4)) (good : Universal T)
    (none : NoChange G D b c T (2*R+1)) :
    Rules G D o b (fun p=>Congruent G c T p b) (Recorded G D b c T R) := by
  constructor
  · intro p x hp _ dx eq ready
    refine ⟨cut b x,openBase hb sd dx,by rw [cutFree];omega,?_⟩
    have := cutPrice c hp.1 (hp.2 x)
    have := cutPrice c hb.1 (hb.2 x)
    have val : atVertex c p x = atVertex c b x := by unfold atVertex;rw [eq]
    unfold Congruent
    rw [show weight G c (cut p x)-weight G c (cut b x)=weight G c p-weight G c b by omega]
    exact ready
  · intro p x y z e ok dz edge xz zy fresh rec0
    have px := e.left
    have py := e.right
    have inv := e.legal.1
    unfold CliqueCompletion.Inv at inv
    have nx : ¬pairOf b z x := by unfold pairOf;grind
    have ny : ¬pairOf b z y := by unfold pairOf;grind
    have cnt : size G (pairOf b z) ≤ 2 := Nat.le_of_eq (countTwo (Ne.symm (hb.2 z)))
    obtain ⟨q,eq,small,keep⟩ := cheapExpose hb sd fast e.first e.second ok
      (pairStable hb z) cnt nx ny e.ends.1
    have freshq := keep z (.inl rfl)
    have h := changeRecord hb sd fast good none rec0 ok eq (by omega)
    refine ⟨pivot q x z,pivotStep eq sd dz edge xz zy freshq hb,?_,?_⟩
    · have del := deleteCost G hb.1.1 eq.legal.1 (show q z≠z by rw [freshq];exact hb.2 _)
      have fx : cut q z x=x := by have := eq.left;unfold cut; grind
      have add := addCost G hb.1.1 xz fx (by simp [cut])
      unfold pivot
      omega
    · have := pivotChange e edge xz fresh hb c
      have := pivotChange eq edge xz freshq hb c
      unfold Congruent
      rw [show weight G c (pivot p x z)-weight G c (pivot q x z) =
          weight G c p-weight G c q by omega]
      exact h
  · intro p x y e ok edge rec0
    obtain ⟨q,hq,small,_⟩ := cheapExpose hb sd fast e.first e.second ok
      (S:=fun _=>False) (by intro; rfl) (by simp [size,mass]) (by simp) (by simp) e.ends.1
    have rel := changeRecord hb sd fast good none rec0 ok hq (by omega)
    have c1 := joinPrice c e.legal e.ends.1 e.left e.right edge
    have c2 := joinPrice c hq.legal hq.ends.1 hq.left hq.right edge
    have eq1 : Congruent G c T (join p x y) (join q x y) := by
      unfold Congruent
      rw [show weight G c (join p x y)-weight G c (join q x y)=
        weight G c p-weight G c q by omega]
      exact rel
    obtain ⟨g,out⟩ := closeStep hq edge
    have cost := addCost G hb.1.1 hq.ends.1 hq.left hq.right
    rw [costIsDiff _ _ g.2] at cost
    exact Congruent.trans good eq1 (none _ g out (by unfold Short;omega))

/-- If every short replacement preserves a subgroup, so does every
replacement. Fast repairs allow the use of arbitrary undirected graphs. -/
theorem localGeneration (hb : PM G b) (sd : Stable D b)
    (fast : Fast G D o R (4*R+4)) (good : Universal T)
    (none : NoChange G D b c T (2*R+1))
    (hf : PM G f) (fo : Outside b f D) :
    T (weight G c f-weight G c b) :=
  (nearOrDone hb sd fast good none).run hb sd hf fo (Congruent.refl good _ _ _)

end
end Robust

#print axioms Robust.localGeneration
